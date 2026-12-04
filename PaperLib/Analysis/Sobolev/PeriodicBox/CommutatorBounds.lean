module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Commutator

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Quantitative Fractional-Gradient and Littlewood–Paley Commutator Bounds on 2D Periodic Boxes

This module proves quantitative bilinear and dyadic commutator bounds on 2D periodic box Sobolev
spaces `PeriodicBoxSobolev L s` under standard Lean axioms, building on `PeriodicBox.Commutator`:

1. **Fractional-gradient commutator estimates**: `norm_fracPartialCommMult_le` (`0 < s < 1`,
   `0 ≤ ρ ≤ s`), `norm_fracPartialCommInner_le`, and `norm_fracPartialCommInner_le_of_sobolev`.
2. **2D dyadic-shell lattice sum**: `tsum_freqSq_inv_rpow_le` for `0 ≤ s < 1`.
3. **Littlewood–Paley dyadic commutator estimates**: `exists_norm_lpBlockCommInner_le` and
   `exists_norm_lpBlockCommInner_le_const_box` via an `ℓ²(ℤ)`-normalized sequence independent of
   `(i, j, f₃)`.

## Main declarations

* Fractional-gradient commutator bounds: `PeriodicBox.norm_fracPartialCommMult_le`,
  `PeriodicBox.norm_fracPartialCommInner_le`,
  `PeriodicBox.norm_fracPartialCommInner_le_of_sobolev`.
* 2D lattice sum: `PeriodicBox.tsum_freqSq_inv_rpow_le`.
* Littlewood–Paley commutator bounds: `PeriodicBox.exists_norm_lpBlockCommInner_le`,
  `PeriodicBox.exists_norm_lpBlockCommInner_le_const_box`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PaperLib.PeriodicBox
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace DiscreteConvolution

namespace PeriodicBox

/-! ### Private Foundation Helpers -/

private theorem enorm_conj_eq (z : ℂ) : ‖starRingEnd ℂ z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]

private theorem enorm_ofReal_eq (x : ℝ) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal |x| := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

private theorem freqVec_sub_comm {d : ℕ} (L : Fin d → ℝ) (k m : Fin d → ℤ) :
    freqVec L (k - m) = freqVec L k - freqVec L m := by
  rw [sub_eq_add_neg, freqVec_add, freqVec_neg, sub_eq_add_neg]

private theorem abs_freq_le_norm_freqVec {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℤ) (ℓ : Fin d) :
    |freq L k ℓ| ≤ ‖freqVec L k‖ := by
  simpa only [freqVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (freqVec L k) ℓ

private theorem fracLaplacianWeight_eq_norm_rpow {d : ℕ} (L : Fin d → ℝ) (σ : ℝ)
    {k : Fin d → ℤ} (hk : k ≠ 0) : fracLaplacianWeight L σ k = ‖freqVec L k‖ ^ σ := by
  rw [fracLaplacianWeight_of_ne_zero L σ hk, ← norm_freqVec_sq L k,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

private theorem abs_fracPartial_term_le {d : ℕ} {s : ℝ} (L : Fin d → ℝ) (ℓ : Fin d)
    (k : Fin d → ℤ) :
    |fracLaplacianWeight L (-s) k * freq L k ℓ| ≤ ‖freqVec L k‖ ^ (1 - s) := by
  by_cases hk : k = 0
  · subst hk; simp [Real.rpow_nonneg]
  · have hpos : 0 < ‖freqVec L k‖ := norm_pos_iff.2 (freqVec_ne_zero hk)
    rw [fracLaplacianWeight_eq_norm_rpow L (-s) hk, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    refine (mul_le_mul_of_nonneg_left (abs_freq_le_norm_freqVec L k ℓ)
      (Real.rpow_nonneg hpos.le _)).trans_eq ?_
    conv_lhs => rhs; rw [← Real.rpow_one ‖freqVec L k‖]
    rw [← Real.rpow_add hpos, show -s + 1 = 1 - s by ring]

private theorem abs_littlewoodPaley_le_one_bd {d : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (i : ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) : |φ.littlewoodPaley i ξ| ≤ 1 := by
  rw [ContDiffBump.littlewoodPaley_apply]
  have h1 := φ.nonneg (x := ((2 : ℝ) ^ i)⁻¹ • ξ); have h2 := φ.le_one (x := ((2 : ℝ) ^ i)⁻¹ • ξ)
  have h3 := φ.nonneg (x := ((2 : ℝ) ^ (i - 1))⁻¹ • ξ)
  have h4 := φ.le_one (x := ((2 : ℝ) ^ (i - 1))⁻¹ • ξ)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

private theorem ofReal_mul4 {x₁ x₂ x₃ x₄ : ℝ} (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (h3 : 0 ≤ x₃) :
    ENNReal.ofReal x₁ * ENNReal.ofReal x₂ * ENNReal.ofReal x₃ * ENNReal.ofReal x₄ =
      ENNReal.ofReal (x₁ * x₂ * x₃ * x₄) := by
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h1 h2) h3)]

private theorem ofReal_boxVol_split {d : ℕ} (L : Fin d → ℝ) :
    ENNReal.ofReal (boxVol L) =
      ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) * ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) := by
  rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 (boxVol_pos L)).ne' ENNReal.ofReal_ne_top]
  norm_num

private theorem ofReal_boxVol_split3 {d : ℕ} (L : Fin d → ℝ) :
    ENNReal.ofReal (boxVol L) = ENNReal.ofReal (Real.sqrt (boxVol L))⁻¹ *
      (ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) * ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ)) := by
  have hsq : ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (boxVol L)) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (boxVol_pos L).le (by positivity)]
  rw [hsq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _)), _root_.mul_assoc,
    Real.mul_self_sqrt (boxVol_pos L).le,
    inv_mul_cancel_left₀ (Real.sqrt_pos.2 (boxVol_pos L)).ne']

private theorem boxVol_mul_tsum_sq_enorm_eq_sq {d : ℕ} {L : Fin d → ℝ}
    (u : PeriodicBoxSobolev L 0) :
    ENNReal.ofReal (boxVol L) * ∑' k : Fin d → ℤ, ‖u.coeff k‖ₑ ^ 2 =
      ENNReal.ofReal (‖u‖ ^ 2) := by
  have hsum : HasSum (fun k ↦ boxVol L * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with k; rw [Real.rpow_zero, mul_one]
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (boxVol_pos L).le (sq_nonneg _)) hsum.summable, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [ENNReal.ofReal_mul (boxVol_pos L).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem boxVol_mul_tsum_sq_enorm_eq {d : ℕ} {L : Fin d → ℝ} (u : PeriodicBoxSobolev L 0) :
    ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) *
        (∑' k : Fin d → ℤ, ‖u.coeff k‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖u‖ := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), boxVol_mul_tsum_sq_enorm_eq_sq u,
    ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

private theorem tsum_enorm_conv_mul_le_l1_l2 {d : ℕ} (A B C : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ), A p.1 * B (p.2 - p.1) * C p.2 ≤
      (∑' u, A u) * (∑' w, B w ^ 2) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) := by
  calc ∑' p : (Fin d → ℤ) × (Fin d → ℤ), A p.1 * B (p.2 - p.1) * C p.2
      = ∑' v : Fin d → ℤ, ∑' u : Fin d → ℤ, A u * B (v - u) * C v := by
        rw [CompleteLattice.summable.tsum_prod' (fun _ ↦ CompleteLattice.summable),
          _root_.tsum_comm]
    _ = ∑' v, (B ⋆ᵣ₊ A) v * C v := tsum_congr fun v ↦ by
        rw [ENNReal.tsum_mul_right, DiscreteConvolution.addRingConvolution_eq_tsum_sub]
        congr 1; exact tsum_congr fun u ↦ _root_.mul_comm _ _
    _ ≤ (∑' v, (B ⋆ᵣ₊ A) v ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑' v, C v ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.inner_le_Lp_mul_Lq_tsum _ _ Real.HolderConjugate.two_two
    _ ≤ ((∑' u, A u) ^ 2 * ∑' w, B w ^ 2) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) := by
        simp_rw [ENNReal.rpow_two]; gcongr
        exact DiscreteConvolution.tsum_addRingConvolution_sq_le B A
    _ = (∑' u, A u) * (∑' w, B w ^ 2) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast _ 2,
          ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

private theorem tsum_enorm_conv_mul_le_l2_l1 {d : ℕ} (A B C : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ), A p.1 * B (p.2 - p.1) * C p.2 ≤
      (∑' w, B w) * (∑' u, A u ^ 2) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) := by
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun p ↦ (p.2 - p.1, p.2), invFun := fun p ↦ (p.2 - p.1, p.2)
      left_inv := fun ⟨u, v⟩ ↦ by ext <;> simp, right_inv := fun ⟨w, v⟩ ↦ by ext <;> simp }
  refine (le_of_eq ?_).trans (tsum_enorm_conv_mul_le_l1_l2 B A C)
  rw [← e.tsum_eq]
  exact tsum_congr fun ⟨w, v⟩ ↦ by simp only [e, Equiv.coe_fn_mk, sub_sub_cancel]; ring

private theorem enorm_conv_l1_l2_vol_bound {d : ℕ} (L : Fin d → ℝ)
    (A B C : (Fin d → ℤ) → ℝ≥0∞) {c₀ a b c : ℝ} (hc₀ : 0 ≤ c₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∑' u, A u = ENNReal.ofReal a)
    (hB : ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) * (∑' w, B w ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal b)
    (hC : ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal c) :
    ENNReal.ofReal (boxVol L) *
        ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ENNReal.ofReal c₀ * (A p.1 * B (p.2 - p.1) * C p.2) ≤
      ENNReal.ofReal (c₀ * a * b * c) := by
  rw [ENNReal.tsum_mul_left, _root_.mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (tsum_enorm_conv_mul_le_l1_l2 A B C) zero_le) zero_le).trans_eq ?_
  rw [← ofReal_mul4 hc₀ ha hb, ← hA, ← hB, ← hC]; (conv_lhs => rw [ofReal_boxVol_split L]); ring

private theorem enorm_conv_l2_l1_vol_bound {d : ℕ} (L : Fin d → ℝ)
    (A B B₀ C : (Fin d → ℤ) → ℝ≥0∞) {k₀ m₀ a b c : ℝ} (hk₀ : 0 ≤ k₀) (hm₀ : 0 ≤ m₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB_sum : ∑' w, B w ≤ ENNReal.ofReal m₀ * (∑' w, B₀ w ^ 2) ^ (1 / 2 : ℝ))
    (hA : ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) * (∑' u, A u ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal a)
    (hB : ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) * (∑' w, B₀ w ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal b)
    (hC : ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) * (∑' v, C v ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal c) :
    ENNReal.ofReal (boxVol L) *
        ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ENNReal.ofReal k₀ * (A p.1 * B (p.2 - p.1) * C p.2) ≤
      ENNReal.ofReal (k₀ * m₀ * (Real.sqrt (boxVol L))⁻¹ * a * b * c) := by
  rw [ENNReal.tsum_mul_left, _root_.mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((tsum_enorm_conv_mul_le_l2_l1 A B C).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB_sum zero_le) zero_le)) zero_le) zero_le).trans_eq ?_
  rw [← ofReal_mul4 (by positivity) ha hb, ENNReal.ofReal_mul (mul_nonneg hk₀ hm₀),
    ENNReal.ofReal_mul hk₀, ← hA, ← hB, ← hC]; (conv_lhs => rw [ofReal_boxVol_split3 L]); ring

/-! ### 1. Fractional-Gradient Commutator Estimates -/

section FracPartialBounds

private theorem ortho_split_norm_sq {d : ℕ} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)} (hξ₁ : ξ₁ ≠ 0) :
    let τ₀ := -(⟪ξ₂, ξ₁⟫_ℝ / ‖ξ₁‖ ^ 2)
    let w := ξ₂ + τ₀ • ξ₁
    ∀ τ : ℝ, ‖ξ₂ + τ • ξ₁‖ ^ 2 = ‖w‖ ^ 2 + (τ - τ₀) ^ 2 * ‖ξ₁‖ ^ 2 := by
  intro τ₀ w τ
  have hnorm : ‖ξ₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ₁)
  have horth : ⟪w, ξ₁⟫_ℝ = 0 := by
    simp only [w, τ₀, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]; field_simp [hnorm]; ring
  have hdec : ξ₂ + τ • ξ₁ = w + (τ - τ₀) • ξ₁ := by simp only [w, sub_smul, add_assoc]; abel
  rw [hdec, @norm_add_sq ℝ, inner_smul_right, horth, MulZeroClass.mul_zero, map_zero,
    MulZeroClass.mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem hasDerivAt_path_rpow_coord {d : ℕ} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)}
    (ℓ : Fin d) {s : ℝ} (hs0 : 0 < s) {τ : ℝ} (hγ : ξ₂ + τ • ξ₁ ≠ 0) :
    let F : ℝ → ℝ := fun t ↦ (‖ξ₂ + t • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + t • ξ₁) ℓ
    let F' : ℝ :=
      (-s) * (‖ξ₂ + τ • ξ₁‖ ^ 2) ^ (-s / 2 - 1) * ⟪ξ₂ + τ • ξ₁, ξ₁⟫_ℝ * (ξ₂ + τ • ξ₁) ℓ +
        (‖ξ₂ + τ • ξ₁‖ ^ 2) ^ (-s / 2) * ξ₁ ℓ
    HasDerivAt F F' τ ∧ ‖F'‖ ≤ (s + 1) * ‖ξ₁‖ * ‖ξ₂ + τ • ξ₁‖ ^ (-s) := by
  intro F F'
  have hpos : 0 < ‖ξ₂ + τ • ξ₁‖ := norm_pos_iff.2 hγ
  have hsq_pos : 0 < ‖ξ₂ + τ • ξ₁‖ ^ 2 := pow_pos hpos 2
  have hrpow_d := ((by simpa using (((hasDerivAt_id τ).smul_const ξ₁).const_add ξ₂) :
    HasDerivAt (fun t : ℝ ↦ ξ₂ + t • ξ₁) ξ₁ τ).norm_sq).rpow_const
    (p := -s / 2) (Or.inl hsq_pos.ne')
  have hcoord_d : HasDerivAt (fun t : ℝ ↦ (ξ₂ + t • ξ₁) ℓ) (ξ₁ ℓ) τ := by
    rw [show (fun t : ℝ ↦ (ξ₂ + t • ξ₁) ℓ) = fun t ↦ ξ₂ ℓ + t * ξ₁ ℓ from
      funext fun t ↦ by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]]
    simpa using ((hasDerivAt_id τ).mul_const (ξ₁ ℓ)).const_add (ξ₂ ℓ)
  refine ⟨by convert hrpow_d.mul hcoord_d using 1; dsimp only [F']; ring, ?_⟩
  have hrpow_eq : (‖ξ₂ + τ • ξ₁‖ ^ 2) ^ (-s / 2) = ‖ξ₂ + τ • ξ₁‖ ^ (-s) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
  have hrpow_sub : (‖ξ₂ + τ • ξ₁‖ ^ 2) ^ (-s / 2 - 1) =
      ‖ξ₂ + τ • ξ₁‖ ^ (-s) * (‖ξ₂ + τ • ξ₁‖ ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hsq_pos, hrpow_eq, Real.rpow_neg_one]
  have hcs := abs_real_inner_le_norm (ξ₂ + τ • ξ₁) ξ₁
  have hc1 : |(ξ₂ + τ • ξ₁) ℓ| ≤ ‖ξ₂ + τ • ξ₁‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ₂ + τ • ξ₁) ℓ
  have hc2 : |ξ₁ ℓ| ≤ ‖ξ₁‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ₁ ℓ
  rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_neg, abs_of_pos hs0, abs_of_nonneg (Real.rpow_nonneg hsq_pos.le _),
    abs_of_nonneg (Real.rpow_nonneg hpos.le _), hrpow_eq]
  calc s * (‖ξ₂ + τ • ξ₁‖ ^ 2) ^ (-s / 2 - 1) * |⟪ξ₂ + τ • ξ₁, ξ₁⟫_ℝ| * |(ξ₂ + τ • ξ₁) ℓ| +
        ‖ξ₂ + τ • ξ₁‖ ^ (-s) * |ξ₁ ℓ|
      ≤ s * (‖ξ₂ + τ • ξ₁‖ ^ (-s) * (‖ξ₂ + τ • ξ₁‖ ^ 2)⁻¹) * (‖ξ₂ + τ • ξ₁‖ * ‖ξ₁‖) *
          ‖ξ₂ + τ • ξ₁‖ + ‖ξ₂ + τ • ξ₁‖ ^ (-s) * ‖ξ₁‖ := by rw [hrpow_sub]; gcongr
    _ = (s + 1) * ‖ξ₁‖ * ‖ξ₂ + τ • ξ₁‖ ^ (-s) := by field_simp [hpos.ne']

private theorem path_rpow_coord_integral_le {d : ℕ} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)} (ℓ : Fin d)
    {s : ℝ} (hs0 : 0 < s) (hγ_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ξ₂ + τ • ξ₁ ≠ 0) {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 1)
    (hg_ae : (fun τ ↦ (s + 1) * ‖ξ₁‖ * ‖ξ₂ + τ • ξ₁‖ ^ (-s)) ≤ᵐ[volume.restrict (Set.Icc 0 1)]
      g) :
    |(‖ξ₂ + (1 : ℝ) • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + (1 : ℝ) • ξ₁) ℓ -
        (‖ξ₂ + (0 : ℝ) • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + (0 : ℝ) • ξ₁) ℓ| ≤
      ∫ τ in (0 : ℝ)..1, g τ := by
  let F : ℝ → ℝ := fun t ↦ (‖ξ₂ + t • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + t • ξ₁) ℓ
  let F' : ℝ → ℝ := fun t ↦
    (-s) * (‖ξ₂ + t • ξ₁‖ ^ 2) ^ (-s / 2 - 1) * ⟪ξ₂ + t • ξ₁, ξ₁⟫_ℝ * (ξ₂ + t • ξ₁) ℓ +
      (‖ξ₂ + t • ξ₁‖ ^ 2) ^ (-s / 2) * ξ₁ ℓ
  have hγc : Continuous (fun t : ℝ ↦ ξ₂ + t • ξ₁) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsqp : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, ‖ξ₂ + τ • ξ₁‖ ^ 2 ≠ 0 := fun τ hτ ↦ pow_ne_zero 2
    (norm_ne_zero_iff.2 (hγ_ne τ ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hτ)))
  have hsqc (p : ℝ) : ContinuousOn (fun t : ℝ ↦ (‖ξ₂ + t • ξ₁‖ ^ 2) ^ p) (Set.uIcc 0 1) :=
    ((continuous_norm.comp hγc).pow 2).continuousOn.rpow_const fun τ hτ ↦ Or.inl (hsqp τ hτ)
  have hcont : ContinuousOn F' (Set.uIcc 0 1) :=
    (((continuousOn_const.mul (hsqc _)).mul (hγc.inner continuous_const).continuousOn).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) ℓ).comp hγc).continuousOn).add
    ((hsqc _).mul continuousOn_const)
  have hftc : F 1 - F 0 = ∫ τ in (0 : ℝ)..1, F' τ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ (hasDerivAt_path_rpow_coord ℓ hs0
      (hγ_ne τ ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hτ))).1)
      hcont.intervalIntegrable).symm
  exact (by rw [hftc, Real.norm_eq_abs] : |F 1 - F 0| = ‖∫ τ in (0 : ℝ)..1, F' τ‖).trans_le
    ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      (intervalIntegral.integral_mono_ae_restrict zero_le_one hcont.intervalIntegrable.norm hg_int
        (EventuallyLE.trans ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall
          fun τ hτ ↦ (hasDerivAt_path_rpow_coord ℓ hs0 (hγ_ne τ hτ)).2)) hg_ae)))

private theorem integral_sub_rpow_le {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hba : b - a ≤ 1) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-s)) volume a b ∧
      ∫ u in a..b, u ^ (-s) ≤ 1 / (1 - s) := by
  have h1ms : 0 < 1 - s := sub_pos.2 hs1
  refine ⟨intervalIntegral.intervalIntegrable_rpow' (by linarith), ?_⟩
  rw [integral_rpow (Or.inl (by linarith)), show -s + 1 = 1 - s by ring]
  have hadd := Real.rpow_add_le_add_rpow ha (sub_nonneg.2 hab) h1ms.le (by linarith)
  rw [add_sub_cancel] at hadd
  exact div_le_div_of_nonneg_right (by
    linarith [Real.rpow_le_one (sub_nonneg.2 hab) hba h1ms.le]) h1ms.le

private theorem abs_sub_rpow_integral_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (τ₀ : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ |τ - τ₀| ^ (-s)) volume 0 1 ∧
      ∫ τ in (0 : ℝ)..1, |τ - τ₀| ^ (-s) ≤ 2 / (1 - s) := by
  have hleft (t : ℝ) :
      IntervalIntegrable (fun τ : ℝ ↦ |τ - t| ^ (-s)) volume 0 (max 0 (min 1 t)) ∧
        ∫ τ in (0 : ℝ)..(max 0 (min 1 t)), |τ - t| ^ (-s) ≤ 1 / (1 - s) := by
    rcases eq_or_lt_of_le (le_max_left (0 : ℝ) (min 1 t)) with hc_eq | hc_pos
    · rw [← hc_eq]
      exact ⟨IntervalIntegrable.refl, by rw [intervalIntegral.integral_same]; positivity⟩
    have hc0 : 0 ≤ max 0 (min 1 t) := hc_pos.le
    have hcτ : max 0 (min 1 t) ≤ t := (lt_max_iff.1 hc_pos).elim (fun h ↦ absurd h (lt_irrefl _))
      fun h ↦ (max_eq_right h.le).symm ▸ min_le_right _ _
    have hcongr : Set.EqOn (fun τ : ℝ ↦ |τ - t| ^ (-s)) (fun τ ↦ (t - τ) ^ (-s))
        (Set.uIcc 0 (max 0 (min 1 t))) := fun τ hτ ↦ by
      rw [Set.uIcc_of_le hc0] at hτ; dsimp; rw [abs_of_nonpos (by linarith [hτ.2]), neg_sub]
    obtain ⟨hii, hint⟩ := integral_sub_rpow_le hs0 hs1 (sub_nonneg.2 hcτ) (sub_le_self t hc0)
      (by linarith [max_le zero_le_one (min_le_left (1 : ℝ) t)])
    have hii0 : IntervalIntegrable (fun τ ↦ (t - τ) ^ (-s)) volume 0 (max 0 (min 1 t)) := by
      simpa only [sub_self, sub_sub_cancel] using (hii.comp_sub_left t).symm
    refine ⟨hii0.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦
      (hcongr ((Set.uIcc_of_le hc0).symm ▸ Set.Ioc_subset_Icc_self
        (by rwa [Set.uIoc_of_le hc0] at hτ))).symm), ?_⟩
    rwa [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-s)) t, sub_zero]
  let c : ℝ := max 0 (min 1 τ₀)
  have hc_sym : 1 - c = max 0 (min 1 (1 - τ₀)) := by
    simp only [c, max_def, min_def]; split_ifs <;> linarith
  obtain ⟨hli, hlb⟩ := hleft τ₀; obtain ⟨hri0, hrb0⟩ := hleft (1 - τ₀)
  rw [← hc_sym] at hri0 hrb0
  have heq : (fun τ : ℝ ↦ |(1 - τ) - (1 - τ₀)| ^ (-s)) = fun τ : ℝ ↦ |τ - τ₀| ^ (-s) :=
    funext fun τ ↦ by rw [show (1 - τ) - (1 - τ₀) = -(τ - τ₀) by ring, abs_neg]
  have hri : IntervalIntegrable (fun τ : ℝ ↦ |τ - τ₀| ^ (-s)) volume c 1 := by
    simpa only [sub_sub_cancel, sub_zero, heq] using (hri0.comp_sub_left 1).symm
  have hrb : ∫ τ in c..1, |τ - τ₀| ^ (-s) ≤ 1 / (1 - s) := by
    rwa [← heq, intervalIntegral.integral_comp_sub_left (fun u ↦ |u - (1 - τ₀)| ^ (-s)) 1,
      sub_self]
  exact ⟨hli.trans hri, (intervalIntegral.integral_add_adjacent_intervals hli hri).symm.trans_le
    ((add_le_add hlb hrb).trans_eq (by ring))⟩

/-- Pointwise multiplier estimate for the fractional-gradient commutator
`‖fracPartialCommMult L s ℓ u v‖ ≤ (4 * (s + 1) / (1 - s)) * |ξ_u|^(1 - s + ρ) * |ξ_{v-u}|^(-ρ)`
for `0 < s < 1` and `0 ≤ ρ ≤ s`, whenever `u ≠ 0` and `v - u ≠ 0`. -/
theorem norm_fracPartialCommMult_le {s ρ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hρ0 : 0 ≤ ρ)
    (hρs : ρ ≤ s) (L : Fin 2 → ℝ) (ℓ : Fin 2) {u v : Fin 2 → ℤ} (hu : u ≠ 0) (hvu : v - u ≠ 0) :
    ‖fracPartialCommMult L s ℓ u v‖ ≤
      (4 * (s + 1) / (1 - s)) * fracLaplacianWeight L (1 - s + ρ) u *
        fracLaplacianWeight L (-ρ) (v - u) := by
  let ξ₁ := freqVec L u; let ξ₂ := freqVec L (v - u)
  have hξ₁_pos : 0 < ‖ξ₁‖ := norm_pos_iff.2 (freqVec_ne_zero hu)
  have hξ₂_pos : 0 < ‖ξ₂‖ := norm_pos_iff.2 (freqVec_ne_zero hvu)
  have h1ms : 0 < 1 - s := sub_pos.2 hs1
  have hγ1 : ξ₂ + (1 : ℝ) • ξ₁ = freqVec L v := by
    rw [one_smul, show ξ₂ + ξ₁ = freqVec L (v - u) + freqVec L u from rfl,
      ← freqVec_add, sub_add_cancel]
  have hdiv2 (t : ℝ) : (‖ξ₂‖ / 2) ^ (-t) = (2 : ℝ) ^ t * ‖ξ₂‖ ^ (-t) := by
    rw [div_eq_mul_inv, Real.mul_rpow hξ₂_pos.le (by positivity), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, neg_neg, _root_.mul_comm]
  have h2le2 {t : ℝ} (ht : t ≤ 1) : (2 : ℝ) ^ t ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two ht
  have hF0 : fracLaplacianWeight L (-s) (v - u) * freq L (v - u) ℓ =
      (‖ξ₂ + (0 : ℝ) • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + (0 : ℝ) • ξ₁) ℓ := by
    simp only [zero_smul, add_zero]
    rw [fracLaplacianWeight_of_ne_zero L (-s) hvu, norm_freqVec_sq, freqVec_apply]
  have hF1_of (hv : v ≠ 0) : fracLaplacianWeight L (-s) v * freq L v ℓ =
      (‖ξ₂ + (1 : ℝ) • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + (1 : ℝ) • ξ₁) ℓ := by
    rw [hγ1, fracLaplacianWeight_of_ne_zero L (-s) hv, norm_freqVec_sq, freqVec_apply]
  rw [fracPartialCommMult_def, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, fracLaplacianWeight_eq_norm_rpow L (1 - s + ρ) hu,
    fracLaplacianWeight_eq_norm_rpow L (-ρ) hvu]
  rcases le_or_gt ‖ξ₁‖ (‖ξ₂‖ / 2) with hsmall | hlarge
  · have hγ_low : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖ξ₂‖ / 2 ≤ ‖ξ₂ + τ • ξ₁‖ := fun τ hτ ↦ by
      have h1 := norm_sub_norm_le ξ₂ (-(τ • ξ₁))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hτ.1] at h1
      nlinarith [mul_le_mul_of_nonneg_right hsmall hτ.1, mul_le_of_le_one_left hξ₁_pos.le hτ.2]
    have hγ_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ξ₂ + τ • ξ₁ ≠ 0 := fun τ hτ h0 ↦ by
      have := hγ_low τ hτ; rw [h0, norm_zero] at this; linarith
    have hint := path_rpow_coord_integral_le ℓ hs0 hγ_ne
      (g := fun _ ↦ (s + 1) * ‖ξ₁‖ * (‖ξ₂‖ / 2) ^ (-s)) intervalIntegrable_const
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun τ hτ ↦
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hξ₂_pos) (hγ_low τ hτ)
          (by linarith)) (by positivity)))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hint
    rw [hF1_of (fun hv0 ↦ hγ_ne 1 ⟨zero_le_one, le_rfl⟩ (by rw [hγ1, hv0, freqVec_zero])), hF0]
    have hpow_cmp : ‖ξ₁‖ ^ (s - ρ) ≤ ‖ξ₂‖ ^ (s - ρ) :=
      Real.rpow_le_rpow hξ₁_pos.le (by linarith) (sub_nonneg.2 hρs)
    have h2_le : (2 : ℝ) ^ s ≤ 4 / (1 - s) :=
      (h2le2 hs1.le).trans (by rw [le_div_iff₀ h1ms]; nlinarith)
    calc |((‖ξ₂ + (1 : ℝ) • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + (1 : ℝ) • ξ₁) ℓ) -
            ((‖ξ₂ + (0 : ℝ) • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + (0 : ℝ) • ξ₁) ℓ)|
        ≤ (s + 1) * (2 : ℝ) ^ s * (‖ξ₁‖ ^ (1 - s + ρ) * (‖ξ₁‖ ^ (s - ρ) * ‖ξ₂‖ ^ (-s))) := by
          refine hint.trans_eq ?_
          rw [hdiv2 s, ← _root_.mul_assoc (‖ξ₁‖ ^ (1 - s + ρ)), ← Real.rpow_add hξ₁_pos,
            show (1 - s + ρ) + (s - ρ) = (1 : ℝ) by ring, Real.rpow_one]; ring
      _ ≤ (4 * (s + 1) / (1 - s)) * (‖ξ₁‖ ^ (1 - s + ρ) * (‖ξ₂‖ ^ (s - ρ) * ‖ξ₂‖ ^ (-s))) := by
          gcongr; exact (mul_le_mul_of_nonneg_left h2_le (by linarith)).trans_eq (by ring)
      _ = (4 * (s + 1) / (1 - s)) * ‖ξ₁‖ ^ (1 - s + ρ) * ‖ξ₂‖ ^ (-ρ) := by
          rw [← Real.rpow_add hξ₂_pos, show (s - ρ) + (-s) = -ρ by ring]; ring
  have hpow_ξ₁ : ‖ξ₁‖ ^ (1 - s) ≤ 2 * ‖ξ₁‖ ^ (1 - s + ρ) * ‖ξ₂‖ ^ (-ρ) := by
    have hρ_cmp : ‖ξ₁‖ ^ (-ρ) ≤ 2 * ‖ξ₂‖ ^ (-ρ) :=
      (Real.rpow_le_rpow_of_nonpos (half_pos hξ₂_pos) (by linarith) (neg_nonpos.2 hρ0)).trans
        ((hdiv2 ρ).symm ▸ mul_le_mul_of_nonneg_right (h2le2 (hρs.trans hs1.le))
          (Real.rpow_nonneg hξ₂_pos.le _))
    calc ‖ξ₁‖ ^ (1 - s) = ‖ξ₁‖ ^ (1 - s + ρ) * ‖ξ₁‖ ^ (-ρ) := by
          rw [← Real.rpow_add hξ₁_pos]; congr 1; ring
      _ ≤ ‖ξ₁‖ ^ (1 - s + ρ) * (2 * ‖ξ₂‖ ^ (-ρ)) := by gcongr
      _ = 2 * ‖ξ₁‖ ^ (1 - s + ρ) * ‖ξ₂‖ ^ (-ρ) := by ring
  let τ₀ := -(⟪ξ₂, ξ₁⟫_ℝ / ‖ξ₁‖ ^ 2); let w := ξ₂ + τ₀ • ξ₁
  have hsplit := ortho_split_norm_sq (ξ₂ := ξ₂) (freqVec_ne_zero (L := L) hu)
  by_cases hzero : w = 0 ∧ τ₀ ∈ Set.Icc (0 : ℝ) 1
  · rcases hzero with ⟨hw0, hτ₀_mem⟩
    have hξ₂_eq : ξ₂ = (-τ₀) • ξ₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hw0
    have hτ_abs : |-τ₀| ≤ 1 := abs_le.2 ⟨by linarith [hτ₀_mem.2], by linarith [hτ₀_mem.1]⟩
    have h1τ_abs : |-τ₀ + 1| ≤ 1 := abs_le.2 ⟨by linarith [hτ₀_mem.2], by linarith [hτ₀_mem.1]⟩
    have hnorm_v : ‖freqVec L v‖ ≤ ‖ξ₁‖ := by
      rw [← hγ1, hξ₂_eq, ← add_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left hξ₁_pos.le h1τ_abs
    have hnorm_vu : ‖freqVec L (v - u)‖ ≤ ‖ξ₁‖ := by
      change ‖ξ₂‖ ≤ ‖ξ₁‖; rw [hξ₂_eq, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left hξ₁_pos.le hτ_abs
    have hv_pow := Real.rpow_le_rpow (norm_nonneg _) hnorm_v h1ms.le
    have hvu_pow := Real.rpow_le_rpow (norm_nonneg _) hnorm_vu h1ms.le
    have hc_le : (4 : ℝ) ≤ 4 * (s + 1) / (1 - s) := by rw [le_div_iff₀ h1ms]; nlinarith
    calc |fracLaplacianWeight L (-s) v * freq L v ℓ -
            fracLaplacianWeight L (-s) (v - u) * freq L (v - u) ℓ|
        ≤ ‖freqVec L v‖ ^ (1 - s) + ‖freqVec L (v - u)‖ ^ (1 - s) := (abs_sub _ _).trans
          (add_le_add (abs_fracPartial_term_le L ℓ v) (abs_fracPartial_term_le L ℓ (v - u)))
      _ ≤ 2 * ‖ξ₁‖ ^ (1 - s) := by linarith
      _ ≤ 4 * ‖ξ₁‖ ^ (1 - s + ρ) * ‖ξ₂‖ ^ (-ρ) := by linarith
      _ ≤ (4 * (s + 1) / (1 - s)) * ‖ξ₁‖ ^ (1 - s + ρ) * ‖ξ₂‖ ^ (-ρ) := by gcongr
  have hγ_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ξ₂ + τ • ξ₁ ≠ 0 := fun τ hτ h0 ↦ by
    have hsq0 : ‖w‖ ^ 2 + (τ - τ₀) ^ 2 * ‖ξ₁‖ ^ 2 = 0 := by
      rw [← hsplit τ, h0, norm_zero, zero_pow two_ne_zero]
    have hw0 : w = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
      (by nlinarith [sq_nonneg ‖w‖, sq_nonneg (τ - τ₀), sq_nonneg ‖ξ₁‖]))
    rw [hw0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq0
    exact hzero ⟨hw0, (sub_eq_zero.1 (sq_eq_zero_iff.1
      ((mul_eq_zero.1 hsq0).resolve_right (pow_ne_zero 2 hξ₁_pos.ne')))) ▸ hτ⟩
  obtain ⟨habs_int, habs_bd⟩ := abs_sub_rpow_integral_le hs0 hs1 τ₀
  have hF'_ae : (fun τ ↦ (s + 1) * ‖ξ₁‖ * ‖ξ₂ + τ • ξ₁‖ ^ (-s)) ≤ᵐ[volume.restrict (Set.Icc 0 1)]
      fun τ ↦ (s + 1) * ‖ξ₁‖ ^ (1 - s) * |τ - τ₀| ^ (-s) := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [ae_iff.2 (by simp [measure_singleton] : volume {τ : ℝ | ¬τ ≠ τ₀} = 0)] with
      τ hτ_ne _
    have hpos_d : 0 < |τ - τ₀| * ‖ξ₁‖ := mul_pos (abs_pos.2 (sub_ne_zero.2 hτ_ne)) hξ₁_pos
    have hlow : |τ - τ₀| * ‖ξ₁‖ ≤ ‖ξ₂ + τ • ξ₁‖ :=
      (pow_le_pow_iff_left₀ hpos_d.le (norm_nonneg _) two_ne_zero).1
        (by rw [hsplit τ, mul_pow, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos_d hlow
      (neg_nonpos.2 hs0.le)) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (abs_nonneg _) hξ₁_pos.le,
      show (s + 1) * ‖ξ₁‖ * (|τ - τ₀| ^ (-s) * ‖ξ₁‖ ^ (-s)) =
        (s + 1) * (‖ξ₁‖ ^ (-s) * ‖ξ₁‖) * |τ - τ₀| ^ (-s) by ring,
      ← Real.rpow_add_one hξ₁_pos.ne', show -s + 1 = 1 - s by ring]
  have hint := path_rpow_coord_integral_le ℓ hs0 hγ_ne (habs_int.const_mul _) hF'_ae
  rw [intervalIntegral.integral_const_mul] at hint
  rw [hF1_of (fun hv0 ↦ hγ_ne 1 ⟨zero_le_one, le_rfl⟩ (by rw [hγ1, hv0, freqVec_zero])), hF0]
  calc |((‖ξ₂ + (1 : ℝ) • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + (1 : ℝ) • ξ₁) ℓ) -
          ((‖ξ₂ + (0 : ℝ) • ξ₁‖ ^ 2) ^ (-s / 2) * (ξ₂ + (0 : ℝ) • ξ₁) ℓ)|
      ≤ (s + 1) * ‖ξ₁‖ ^ (1 - s) * (2 / (1 - s)) :=
        hint.trans (mul_le_mul_of_nonneg_left habs_bd (by positivity))
    _ = (2 * (s + 1) / (1 - s)) * ‖ξ₁‖ ^ (1 - s) := by ring
    _ ≤ (2 * (s + 1) / (1 - s)) * (2 * ‖ξ₁‖ ^ (1 - s + ρ) * ‖ξ₂‖ ^ (-ρ)) := by gcongr
    _ = (4 * (s + 1) / (1 - s)) * ‖freqVec L u‖ ^ (1 - s + ρ) *
          ‖freqVec L (v - u)‖ ^ (-ρ) := by dsimp only [ξ₁, ξ₂]; ring

/-- Bilinear `ℓ¹`–`H^{-ρ}`–`H⁰` estimate for the fractional-gradient commutator pairing
`fracPartialCommInner L s ℓ f₁ (inclusion hr₂0 f₂) f₃` for `0 < s < 1`, `0 ≤ ρ ≤ s`,
and zero-mean `f₂`. -/
theorem norm_fracPartialCommInner_le (L : Fin 2 → ℝ) {s ρ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hρ0 : 0 ≤ ρ) (hρs : ρ ≤ s) (ℓ : Fin 2) (f₁ : PeriodicBoxSobolev L 0)
    (h1 : Summable fun u : Fin 2 → ℤ ↦ fracLaplacianWeight L (1 - s + ρ) u * ‖f₁.coeff u‖)
    {r₂ : ℝ} (hr₂0 : 0 ≤ r₂) (hr₂ : -ρ ≤ r₂) {f₂ : PeriodicBoxSobolev L r₂}
    (hf₂ : IsZeroMean f₂) (f₃ : PeriodicBoxSobolev L 0) :
    ‖fracPartialCommInner L s ℓ f₁ (inclusion hr₂0 f₂) f₃‖ ≤
      (4 * (s + 1) / (1 - s)) *
        (∑' u : Fin 2 → ℤ, fracLaplacianWeight L (1 - s + ρ) u * ‖f₁.coeff u‖) *
        ‖fracLaplacianL2 L (-ρ) hr₂ f₂‖ * ‖f₃‖ := by
  let C : ℝ := 4 * (s + 1) / (1 - s); have hC : 0 ≤ C := by positivity
  let A : (Fin 2 → ℤ) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (fracLaplacianWeight L (1 - s + ρ) u * ‖f₁.coeff u‖)
  let B : (Fin 2 → ℤ) → ℝ≥0∞ := fun w ↦ ‖(fracLaplacianL2 L (-ρ) hr₂ f₂).coeff w‖ₑ
  let C₃ : (Fin 2 → ℤ) → ℝ≥0∞ := fun v ↦ ‖f₃.coeff v‖ₑ
  have hpt (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
      ‖starRingEnd ℂ (fracPartialCommMult L s ℓ p.1 p.2 * f₁.coeff p.1 *
          (inclusion hr₂0 f₂).coeff (p.2 - p.1)) * f₃.coeff p.2‖ₑ ≤
        ENNReal.ofReal C * (A p.1 * B (p.2 - p.1) * C₃ p.2) := by
    by_cases hp1 : p.1 = 0
    · simp [hp1]
    by_cases hp2 : p.2 - p.1 = 0
    · simp [hp2, (isZeroMean_iff f₂).1 hf₂]
    have hmult : ‖fracPartialCommMult L s ℓ p.1 p.2‖ₑ ≤ ENNReal.ofReal C *
        ENNReal.ofReal (fracLaplacianWeight L (1 - s + ρ) p.1) *
        ENNReal.ofReal (fracLaplacianWeight L (-ρ) (p.2 - p.1)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_mul (mul_nonneg hC (fracLaplacianWeight_nonneg L _ _))]
      exact ENNReal.ofReal_le_ofReal (norm_fracPartialCommMult_le hs0 hs1 hρ0 hρs L ℓ hp1 hp2)
    rw [eNorm_mul, enorm_conj_eq, eNorm_mul, eNorm_mul, inclusion_coeff]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hmult zero_le) zero_le) zero_le).trans_eq ?_
    dsimp only [A, B, C₃]
    rw [ENNReal.ofReal_mul (fracLaplacianWeight_nonneg L _ p.1), ofReal_norm,
      fracLaplacianL2_coeff, eNorm_mul, enorm_ofReal_eq,
      abs_of_nonneg (fracLaplacianWeight_nonneg L (-ρ) (p.2 - p.1))]; ring
  have h1_nn : 0 ≤ ∑' u : Fin 2 → ℤ, fracLaplacianWeight L (1 - s + ρ) u * ‖f₁.coeff u‖ :=
    tsum_nonneg fun u ↦ mul_nonneg (fracLaplacianWeight_nonneg L _ u) (norm_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, fracPartialCommInner_def,
    eNorm_mul, enorm_ofReal_eq, abs_of_nonneg (boxVol_pos L).le]
  exact (mul_le_mul_of_nonneg_left (eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum hpt))
    zero_le).trans (enorm_conv_l1_l2_vol_bound L A B C₃ hC h1_nn (norm_nonneg _)
      (ENNReal.ofReal_tsum_of_nonneg (fun u ↦ mul_nonneg (fracLaplacianWeight_nonneg L _ u)
        (norm_nonneg _)) h1).symm (boxVol_mul_tsum_sq_enorm_eq _) (boxVol_mul_tsum_sq_enorm_eq _))

/-- Sobolev-regularity specialization of `norm_fracPartialCommInner_le` for
`f₁ : PeriodicBoxSobolev L r₁` (`0 ≤ r₁`, `1 - s + ρ ≤ r₁`). -/
theorem norm_fracPartialCommInner_le_of_sobolev (L : Fin 2 → ℝ) {s ρ : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hρ0 : 0 ≤ ρ) (hρs : ρ ≤ s) (ℓ : Fin 2) {r₁ : ℝ} (hr₁0 : 0 ≤ r₁)
    (hr₁ : 1 - s + ρ ≤ r₁) (f₁ : PeriodicBoxSobolev L r₁)
    (h1 : Summable fun u : Fin 2 → ℤ ↦ fracLaplacianWeight L (1 - s + ρ) u * ‖f₁.coeff u‖)
    {r₂ : ℝ} (hr₂0 : 0 ≤ r₂) (hr₂ : -ρ ≤ r₂) {f₂ : PeriodicBoxSobolev L r₂}
    (hf₂ : IsZeroMean f₂) (f₃ : PeriodicBoxSobolev L 0) :
    ‖fracPartialCommInner L s ℓ (inclusion hr₁0 f₁) (inclusion hr₂0 f₂) f₃‖ ≤
      (4 * (s + 1) / (1 - s)) *
        (∑' u : Fin 2 → ℤ, ‖(fracLaplacianL2 L (1 - s + ρ) hr₁ f₁).coeff u‖) *
        ‖fracLaplacianL2 L (-ρ) hr₂ f₂‖ * ‖f₃‖ := by
  refine (norm_fracPartialCommInner_le L hs0 hs1 hρ0 hρs ℓ (inclusion hr₁0 f₁)
    (by simpa only [inclusion_coeff] using h1) hr₂0 hr₂ hf₂ f₃).trans_eq ?_
  congr 3; exact tsum_congr fun u ↦ by
    rw [inclusion_coeff, fracLaplacianL2_coeff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (fracLaplacianWeight_nonneg L (1 - s + ρ) u)]

end FracPartialBounds

/-! ### 2. 2D Dyadic-Shell Lattice Sum -/

section LatticeSum

private theorem mem_modeBox_of_norm_freqVec_le {d : ℕ} (L : Fin d → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {w : Fin d → ℤ} (hw : ‖freqVec L w‖ ≤ R) :
    w ∈ modeBox d (2 * Nat.floor (maxLen L * R / (2 * Real.pi))) := by
  rw [mem_modeBox]; intro j
  have hj_pos := safeLen_pos (L j); have hfj := (abs_freq_le_norm_freqVec L w j).trans hw
  rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
    abs_of_pos hj_pos] at hfj
  have hkj : |(w j : ℝ)| ≤ maxLen L * R / (2 * Real.pi) := (le_div_iff₀' (by positivity)).2 <|
    ((div_le_iff₀ hj_pos).1 hfj).trans
      (by rw [_root_.mul_comm R]; exact mul_le_mul_of_nonneg_right (le_maxLen L j) hR)
  have hnat : (w j).natAbs ≤ Nat.floor (maxLen L * R / (2 * Real.pi)) :=
    Nat.le_floor (by rwa [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs])
  rw [Nat.mul_div_cancel_left _ two_pos, ← Int.natCast_natAbs]; exact_mod_cast hnat

private theorem sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq α] (s : Finset β)
    (t : β → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ b ∈ s, ∑ a ∈ t b, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb _ =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    have := Finset.sum_union_inter (s₁ := t b) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg (s := t b ∩ s.biUnion t) fun a _ ↦ hf a]

/-- Quantitative 2D dyadic-shell lattice sum bound for negative fractional powers of frequency:
for `0 ≤ s < 1`, there exists `C > 0` depending only on `s` such that for all `L : Fin 2 → ℝ`
and `R ≥ 0`, `∑'_{w ≠ 0, ‖ξ_w‖ ≤ R} |ξ_w|^{-2s} ≤ C * maxLen L ^ 2 * R ^ (2 - 2 * s)`. -/
theorem tsum_freqSq_inv_rpow_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Fin 2 → ℝ) {R : ℝ}, 0 ≤ R →
      Summable (fun w : Fin 2 → ℤ ↦
        if w ≠ 0 ∧ ‖freqVec L w‖ ≤ R then (fracLaplacianWeight L (-s) w) ^ 2 else 0) ∧
      (∑' w : Fin 2 → ℤ,
        if w ≠ 0 ∧ ‖freqVec L w‖ ≤ R then (fracLaplacianWeight L (-s) w) ^ 2 else 0) ≤
        C * maxLen L ^ 2 * R ^ (2 - 2 * s) := by
  let r : ℝ := (2 : ℝ) ^ (2 * s - 2)
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C : ℝ := (9 / Real.pi ^ 2) * (1 - r)⁻¹
  have hC : 0 < C := by have := Real.pi_pos; positivity
  refine ⟨C, hC, fun L {R} hR ↦ ?_⟩
  let f : (Fin 2 → ℤ) → ℝ := fun w ↦
    if w ≠ 0 ∧ ‖freqVec L w‖ ≤ R then (fracLaplacianWeight L (-s) w) ^ 2 else 0
  have hf_nn (w : Fin 2 → ℤ) : 0 ≤ f w := by dsimp only [f]; split_ifs <;> positivity
  let S₀ : Finset (Fin 2 → ℤ) := modeBox 2 (2 * Nat.floor (maxLen L * R / (2 * Real.pi)))
  have hsupp : ∀ w ∉ S₀, f w = 0 := fun w hw ↦
    ite_eq_right fun h ↦ hw (mem_modeBox_of_norm_freqVec_le L hR h.2)
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩; rw [tsum_eq_sum hsupp]
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun h ↦ by
      linarith [(minFreq_pos L Nat.zero_lt_two).trans_le (minFreq_le_norm_freqVec h.1), h.2]]
    exact mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) (Real.rpow_nonneg le_rfl _)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (R / minFreq L) (one_lt_two (α := ℝ))
  let Rm : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-(m : ℤ)) * R
  let Nm : ℕ → ℕ := fun m ↦ Nat.floor (maxLen L * Rm m / (2 * Real.pi))
  let Sm : ℕ → Finset (Fin 2 → ℤ) := fun m ↦ (modeBox 2 (2 * Nm m)).filter fun w ↦
    w ≠ 0 ∧ Rm m / 2 < ‖freqVec L w‖ ∧ ‖freqVec L w‖ ≤ Rm m
  have hcov : ∀ w ∈ S₀, f w ≠ 0 → w ∈ (Finset.range M).biUnion Sm := fun w _ hfw ↦ by
    obtain ⟨hw0, hwR⟩ : w ≠ 0 ∧ ‖freqVec L w‖ ≤ R := by by_contra h; simp [f, h] at hfw
    have hw_pos : 0 < ‖freqVec L w‖ := norm_pos_iff.2 (freqVec_ne_zero hw0)
    have hratio_lt : R / ‖freqVec L w‖ < (2 : ℝ) ^ M := (div_le_div_of_nonneg_left hR_pos.le
      (minFreq_pos L Nat.zero_lt_two) (minFreq_le_norm_freqVec hw0)).trans_lt hM
    have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; simp only [pow_zero] at hratio_lt; linarith [(one_le_div hw_pos).2 hwR]
    let Tm := (Finset.range M).filter fun m ↦ (2 : ℝ) ^ m ≤ R / ‖freqVec L w‖
    have h0_mem : 0 ∈ Tm := Finset.mem_filter.2
      ⟨Finset.mem_range.2 hM_pos, by simpa using (one_le_div hw_pos).2 hwR⟩
    let m := Tm.max' ⟨0, h0_mem⟩; have hm_mem := Finset.mem_filter.1 (Tm.max'_mem ⟨0, h0_mem⟩)
    have hm_gt : R / ‖freqVec L w‖ < (2 : ℝ) ^ (m + 1) := by
      by_cases htop : m + 1 = M
      · rwa [htop]
      · have hnotin : m + 1 ∉ Tm := fun hm ↦ Nat.not_succ_le_self m (Tm.le_max' (m + 1) hm)
        rw [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnotin
        exact hnotin (by have := Finset.mem_range.1 hm_mem.1; omega)
    have hw_hi : ‖freqVec L w‖ ≤ Rm m := by
      dsimp only [Rm]; rw [zpow_neg, zpow_natCast, inv_mul_eq_div,
        le_div_iff₀ (pow_pos two_pos m), _root_.mul_comm, ← le_div_iff₀ hw_pos]; exact hm_mem.2
    have hw_lo : Rm m / 2 < ‖freqVec L w‖ := by
      dsimp only [Rm]; rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_div, ← pow_succ,
        div_lt_iff₀ (pow_pos two_pos (m + 1)), _root_.mul_comm, ← div_lt_iff₀ hw_pos]; exact hm_gt
    exact Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 (Finset.mem_range.1 hm_mem.1),
      Finset.mem_filter.2 ⟨mem_modeBox_of_norm_freqVec_le L (by positivity) hw_hi,
        hw0, hw_lo, hw_hi⟩⟩
  have hshell (m : ℕ) :
      ∑ w ∈ Sm m, f w ≤ (9 / Real.pi ^ 2) * maxLen L ^ 2 * r ^ m * R ^ (2 - 2 * s) := by
    by_cases hN : Nm m = 0
    · have hem : Sm m = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦ by
        obtain ⟨hm, hw0, _⟩ := Finset.mem_filter.1 hw
        exact hw0 (funext fun j ↦ abs_nonpos_iff.1 <| by
          have hj := (mem_modeBox.1 hm) j; rw [hN, Nat.mul_zero, Nat.zero_div] at hj
          exact_mod_cast hj)
      rw [hem, Finset.sum_empty]; positivity
    have hN1 : (1 : ℝ) ≤ Nm m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    have hRm_pos : 0 < Rm m := mul_pos (zpow_pos two_pos _) hR_pos
    have hcard : ((Sm m).card : ℝ) ≤ 9 * (maxLen L * Rm m / (2 * Real.pi)) ^ 2 :=
      ((Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))).trans (by
        rw [card_modeBox, Nat.mul_div_cancel_left _ two_pos]; push_cast; nlinarith)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.floor_le (div_nonneg (mul_nonneg (maxLen_nonneg L) hRm_pos.le) (by positivity)))
          2) (by norm_num))
    have hterm : ∀ w ∈ Sm m, f w ≤ 4 * Rm m ^ (-2 * s) := fun w hw ↦ by
      obtain ⟨_, hw0, hw_lo, hw_hi⟩ := Finset.mem_filter.1 hw
      have hwR : ‖freqVec L w‖ ≤ R := hw_hi.trans
        (mul_le_of_le_one_left hR_pos.le (zpow_le_one_of_nonpos₀ one_le_two (by omega)))
      have hfw : f w = ‖freqVec L w‖ ^ (-2 * s) := by
        simp only [f, hw0, hwR, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [fracLaplacianWeight_eq_norm_rpow L (-s) hw0, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
      have h2s : (Rm m / 2) ^ (-2 * s) ≤ 4 * Rm m ^ (-2 * s) := by
        rw [div_eq_mul_inv, Real.mul_rpow hRm_pos.le (by positivity), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, show -(-2 * s) = 2 * s by ring, _root_.mul_comm]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith)).trans_eq (by norm_num : (2 : ℝ) ^ (2 : ℝ) = 4)) (by positivity)
      exact hfw.symm ▸ (Real.rpow_le_rpow_of_nonpos (half_pos hRm_pos) hw_lo.le
        (by linarith)).trans h2s
    have hsum_le : ∑ w ∈ Sm m, f w ≤ ((Sm m).card : ℝ) * (4 * Rm m ^ (-2 * s)) :=
      (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    refine (hsum_le.trans (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_eq ?_
    have hRm_rpow : Rm m ^ 2 * Rm m ^ (-2 * s) = r ^ m * R ^ (2 - 2 * s) := by
      rw [← Real.rpow_natCast (Rm m) 2, ← Real.rpow_add hRm_pos,
        show ((2 : ℕ) : ℝ) + -2 * s = 2 - 2 * s by ring]
      dsimp only [Rm, r]; rw [Real.mul_rpow (zpow_nonneg zero_le_two _) hR_pos.le,
        ← Real.rpow_intCast (2 : ℝ) (-(m : ℤ)), ← Real.rpow_mul zero_le_two,
        show ((-(m : ℤ) : ℤ) : ℝ) * (2 - 2 * s) = (2 * s - 2) * (m : ℕ) by push_cast; ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    have hpi := Real.pi_pos.ne'
    rw [show 9 * (maxLen L * Rm m / (2 * Real.pi)) ^ 2 * (4 * Rm m ^ (-2 * s)) =
        (9 / Real.pi ^ 2) * maxLen L ^ 2 * (Rm m ^ 2 * Rm m ^ (-2 * s)) by
        field_simp [hpi]; ring, hRm_rpow]; ring
  calc ∑ w ∈ S₀, f w
      ≤ ∑ w ∈ (Finset.range M).biUnion Sm, f w := by
        rw [← Finset.sum_filter_ne_zero S₀]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun w hw ↦ hcov w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2)
          fun _ _ _ ↦ hf_nn _
    _ ≤ ∑ m ∈ Finset.range M, ∑ w ∈ Sm m, f w := sum_biUnion_le_sum_sum _ Sm hf_nn
    _ ≤ ∑ m ∈ Finset.range M, (9 / Real.pi ^ 2) * maxLen L ^ 2 * R ^ (2 - 2 * s) * r ^ m :=
        Finset.sum_le_sum fun m _ ↦ (hshell m).trans_eq (by ring)
    _ ≤ C * maxLen L ^ 2 * R ^ (2 - 2 * s) := by
        have hgeom : ∑ m ∈ Finset.range M, r ^ m ≤ (1 - r)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ ↦ by positivity
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by dsimp only [C]; ring)

end LatticeSum

/-! ### 3. Littlewood–Paley Dyadic Commutator Estimates -/

section LPCommBounds

private def lpSymbol0 (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (σ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) : ℝ := (‖η‖ ^ 2) ^ (σ / 2) * φ.littlewoodPaley 0 η

private theorem hasCompactSupport_lpSymbol0 (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (σ : ℝ) : HasCompactSupport (lpSymbol0 φ σ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) φ.rOut)
    fun _ hx ↦ by
      have hge : φ.rOut ≤ ‖_‖ := (not_le.1 (by simpa [Metric.mem_closedBall] using hx)).le
      rw [lpSymbol0, φ.littlewoodPaley_eq_zero_of_le_norm (by simpa using hge),
        MulZeroClass.mul_zero]

private theorem contDiff_lpSymbol0 (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (σ : ℝ) :
    ContDiff ℝ ∞ (lpSymbol0 φ σ) := by
  rw [contDiff_iff_contDiffAt]; intro η
  rcases lt_or_ge ‖η‖ (φ.rIn / 2) with hη | hη
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hη] with y hy
    have hle : ‖y‖ ≤ (2 : ℝ) ^ ((0 : ℤ) - 1) * φ.rIn := by
      norm_num; linarith [show ‖y‖ < _ from hy]
    rw [lpSymbol0, φ.littlewoodPaley_eq_zero_of_norm_le hle, MulZeroClass.mul_zero]
  · exact (((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne
      (pow_pos ((half_pos φ.rIn_pos).trans_le hη) 2).ne')).mul
      (φ.contDiff_littlewoodPaley 0).contDiffAt

private theorem littlewoodPaley_scale_eq (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (i : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    φ.littlewoodPaley i ξ = φ.littlewoodPaley 0 (((2 : ℝ) ^ i)⁻¹ • ξ) := by
  rw [ContDiffBump.littlewoodPaley_apply, ContDiffBump.littlewoodPaley_apply, zpow_zero, inv_one,
    one_smul, show (0 : ℤ) - 1 = -1 by ring, zpow_neg_one, inv_inv, smul_smul,
    zpow_sub_one₀ two_ne_zero]; congr 1; congr 2; field_simp

private theorem fracLaplacianWeight_mul_lp_eq_lpSymbol0 (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (σ : ℝ) (i : ℤ) (w : Fin 2 → ℤ) :
    fracLaplacianWeight L σ w * φ.littlewoodPaley i (freqVec L w) =
      ((2 : ℝ) ^ i) ^ σ * lpSymbol0 φ σ (((2 : ℝ) ^ i)⁻¹ • freqVec L w) := by
  by_cases hw : w = 0
  · subst hw; simp [lpSymbol0, ContDiffBump.littlewoodPaley_apply]
  · have h2i : (0 : ℝ) < (2 : ℝ) ^ i := zpow_pos two_pos i
    rw [fracLaplacianWeight_eq_norm_rpow L σ hw, littlewoodPaley_scale_eq, lpSymbol0, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 h2i.le), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (σ / 2) = σ by push_cast; ring,
      Real.mul_rpow (inv_nonneg.2 h2i.le) (norm_nonneg _), Real.inv_rpow h2i.le,
      ← _root_.mul_assoc, ← _root_.mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos h2i σ).ne',
      one_mul]

private theorem exists_lipschitz_lpBlockCommMult (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (s ρ : ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ (L : Fin 2 → ℝ) (i : ℤ) (u v : Fin 2 → ℤ),
      |lpBlockCommMult L φ (s + ρ + 1) i u v| ≤ M * ((2 : ℝ) ^ i) ^ (s + ρ) * ‖freqVec L u‖ := by
  obtain ⟨M₀, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_lpSymbol0 φ (s + ρ + 1)) (contDiff_lpSymbol0 φ (s + ρ + 1)) (by simp)
  let M : ℝ := max (M₀ : ℝ) 1
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun L i u v ↦ ?_⟩
  have h2i : (0 : ℝ) < (2 : ℝ) ^ i := zpow_pos two_pos i
  rw [lpBlockCommMult_def, fracLaplacianWeight_mul_lp_eq_lpSymbol0,
    fracLaplacianWeight_mul_lp_eq_lpSymbol0, ← _root_.mul_sub, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg h2i.le _)]
  have h1 := hLip.dist_le_mul (((2 : ℝ) ^ i)⁻¹ • freqVec L v)
    (((2 : ℝ) ^ i)⁻¹ • freqVec L (v - u))
  rw [Real.dist_eq, dist_eq_norm, ← smul_sub, ← freqVec_sub_comm, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 h2i.le)] at h1
  refine (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_right (le_max_left (M₀ : ℝ) 1) (by positivity)))
    (Real.rpow_nonneg h2i.le _)).trans_eq ?_
  rw [show ((2 : ℝ) ^ i) ^ (s + ρ + 1) * (M * (((2 : ℝ) ^ i)⁻¹ * ‖freqVec L u‖)) =
      M * (((2 : ℝ) ^ i) ^ (s + ρ + 1) * ((2 : ℝ) ^ i) ^ (-1 : ℝ)) * ‖freqVec L u‖ by
      rw [Real.rpow_neg_one]; ring, ← Real.rpow_add h2i, show s + ρ + 1 + -1 = s + ρ by ring]

private abbrev wideAnnulus (L : Fin 2 → ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (i : ℤ) (w : Fin 2 → ℤ) : Prop :=
  (2 : ℝ) ^ (i - 2) * φ.rIn < ‖freqVec L w‖ ∧ ‖freqVec L w‖ < (2 : ℝ) ^ (i + 1) * φ.rOut

private def annulusNorm (L : Fin 2 → ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (u : PeriodicBoxSobolev L 0) (i : ℤ) : ℝ :=
  Real.sqrt (boxVol L * ∑' w : Fin 2 → ℤ, if wideAnnulus L φ i w then ‖u.coeff w‖ ^ 2 else 0)

private theorem annulusNorm_nonneg (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (u : PeriodicBoxSobolev L 0) (i : ℤ) :
    0 ≤ annulusNorm L φ u i := Real.sqrt_nonneg _

private theorem annulusNorm_sq_enorm (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (u : PeriodicBoxSobolev L 0) (i : ℤ) :
    ENNReal.ofReal (annulusNorm L φ u i ^ 2) = ENNReal.ofReal (boxVol L) *
      ∑' w : Fin 2 → ℤ, if wideAnnulus L φ i w then ‖u.coeff w‖ₑ ^ 2 else 0 := by
  have hsum_sq : Summable fun w : Fin 2 → ℤ ↦ boxVol L * ‖u.coeff w‖ ^ 2 := by
    convert (hasSum_norm_sq u).summable using 2 with k; rw [Real.rpow_zero, mul_one]
  have hsum_w : Summable fun w : Fin 2 → ℤ ↦ if wideAnnulus L φ i w then ‖u.coeff w‖ ^ 2 else 0 :=
    ((hsum_sq.mul_left (boxVol L)⁻¹).congr fun w ↦ by
      rw [inv_mul_cancel_left₀ (boxVol_pos L).ne']).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> simp)
  rw [annulusNorm, Real.sq_sqrt (mul_nonneg (boxVol_pos L).le
      (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)), ENNReal.ofReal_mul (boxVol_pos L).le,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity) hsum_w]
  exact congr_arg _ <| tsum_congr fun w ↦ by
    split_ifs <;> [rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; simp]

private theorem boxVol_mul_tsum_wideAnnulus_enorm_eq (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (u : PeriodicBoxSobolev L 0) (i : ℤ) :
    ENNReal.ofReal (boxVol L) ^ (1 / 2 : ℝ) *
        (∑' w : Fin 2 → ℤ, (if wideAnnulus L φ i w then ‖u.coeff w‖ₑ else 0) ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (annulusNorm L φ u i) := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    show ∑' w : Fin 2 → ℤ, (if wideAnnulus L φ i w then ‖u.coeff w‖ₑ else 0) ^ 2 =
      ∑' w : Fin 2 → ℤ, if wideAnnulus L φ i w then ‖u.coeff w‖ₑ ^ 2 else 0 from
      tsum_congr fun w ↦ by split_ifs <;> simp,
    ← annulusNorm_sq_enorm, ENNReal.ofReal_pow (annulusNorm_nonneg L φ u i),
    ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

private theorem wideAnnulus_card_le (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ L_ov) (F : Finset ℤ) (w : Fin 2 → ℤ) :
    (F.filter fun i ↦ wideAnnulus L φ i w).card ≤ L_ov + 3 := by
  set t := F.filter fun i ↦ wideAnnulus L φ i w
  rcases t.eq_empty_or_nonempty with ht | ht
  · rw [ht, Finset.card_empty]; exact Nat.zero_le _
  · refine (Finset.card_le_card (fun i hi ↦ Finset.mem_Ico.2 ⟨t.min'_le i hi, ?_⟩ :
        t ⊆ Finset.Ico (t.min' ht) (t.min' ht + (L_ov + 3 : ℕ)))).trans
      (by rw [Int.card_Ico]; omega)
    have hlt : (2 : ℝ) ^ (i - 2) * φ.rIn <
        (2 : ℝ) ^ (t.min' ht + 1) * ((2 : ℝ) ^ L_ov * φ.rIn) :=
      (Finset.mem_filter.1 hi).2.1.trans ((Finset.mem_filter.1 (t.min'_mem ht)).2.2.trans_le
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ φ.rIn_pos).1 hL) (zpow_nonneg zero_le_two _)))
    rw [← zpow_natCast (2 : ℝ) L_ov, ← _root_.mul_assoc, ← zpow_add₀ two_ne_zero] at hlt
    have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 (lt_of_mul_lt_mul_right hlt φ.rIn_pos.le)
    omega

private theorem tsum_annulusNorm_sq_le (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) {L_ov : ℕ}
    (hL : φ.rOut / φ.rIn ≤ (2 : ℝ) ^ L_ov) (u : PeriodicBoxSobolev L 0) :
    Summable (fun i : ℤ ↦ annulusNorm L φ u i ^ 2) ∧
      (∑' i : ℤ, annulusNorm L φ u i ^ 2) ≤ ((L_ov + 3 : ℕ) : ℝ) * ‖u‖ ^ 2 := by
  have hfin (F : Finset ℤ) :
      ∑ i ∈ F, annulusNorm L φ u i ^ 2 ≤ ((L_ov + 3 : ℕ) : ℝ) * ‖u‖ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    calc ∑ i ∈ F, ENNReal.ofReal (annulusNorm L φ u i ^ 2)
        = ENNReal.ofReal (boxVol L) * ∑' w : Fin 2 → ℤ,
            ∑ i ∈ F, (if wideAnnulus L φ i w then ‖u.coeff w‖ₑ ^ 2 else 0) := by
          simp_rw [annulusNorm_sq_enorm, ← Finset.mul_sum,
            ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      _ ≤ ENNReal.ofReal (boxVol L) *
            ∑' w : Fin 2 → ℤ, ((L_ov + 3 : ℕ) : ℝ≥0∞) * ‖u.coeff w‖ₑ ^ 2 := by
          gcongr with w; have := wideAnnulus_card_le L φ hL F w
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; gcongr
      _ = ENNReal.ofReal (((L_ov + 3 : ℕ) : ℝ) * ‖u‖ ^ 2) := by
          rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_natCast,
            _root_.mul_left_comm (ENNReal.ofReal (boxVol L)),
            boxVol_mul_tsum_sq_enorm_eq_sq u, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

private def qSeq (L : Fin 2 → ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (c₁ : (Fin 2 → ℤ) → ℂ) (i : ℤ) : ℝ :=
  ∑' u : Fin 2 → ℤ,
    if (2 : ℝ) ^ (i - 2) * φ.rIn < ‖freqVec L u‖ then (2 : ℝ) ^ (i - 2) * φ.rIn * ‖c₁ u‖ else 0

private theorem qSeq_nonneg (L : Fin 2 → ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (c₁ : (Fin 2 → ℤ) → ℂ) (i : ℤ) : 0 ≤ qSeq L φ c₁ i :=
  have := φ.rIn_pos; tsum_nonneg fun _ ↦ by split_ifs <;> positivity

private theorem tsum_qSeq_sq_le (L : Fin 2 → ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    {c₁ : (Fin 2 → ℤ) → ℂ} (hc₁ : Summable fun u : Fin 2 → ℤ ↦ ‖freqVec L u‖ * ‖c₁ u‖) :
    Summable (fun i : ℤ ↦ qSeq L φ c₁ i ^ 2) ∧
      (∑' i : ℤ, qSeq L φ c₁ i ^ 2) ≤ 4 * (∑' u : Fin 2 → ℤ, ‖freqVec L u‖ * ‖c₁ u‖) ^ 2 := by
  have hrIn := φ.rIn_pos; let g : (Fin 2 → ℤ) → ℝ := fun u ↦ ‖freqVec L u‖ * ‖c₁ u‖
  let G₁ : ℝ := ∑' u : Fin 2 → ℤ, g u; have hG₁_nn : 0 ≤ G₁ := tsum_nonneg fun _ ↦ by positivity
  let h : ℤ → (Fin 2 → ℤ) → ℝ := fun i u ↦
    if (2 : ℝ) ^ (i - 2) * φ.rIn < ‖freqVec L u‖ then (2 : ℝ) ^ (i - 2) * φ.rIn * ‖c₁ u‖ else 0
  have hh_nn (i : ℤ) (u : Fin 2 → ℤ) : 0 ≤ h i u := by dsimp only [h]; split_ifs <;> positivity
  have hq_eq (i : ℤ) :
      ENNReal.ofReal (qSeq L φ c₁ i) = ∑' u : Fin 2 → ℤ, ENNReal.ofReal (h i u) :=
    ENNReal.ofReal_tsum_of_nonneg (hh_nn i) (hc₁.of_nonneg_of_le (hh_nn i) fun u ↦ by
      by_cases hlt : (2 : ℝ) ^ (i - 2) * φ.rIn < ‖freqVec L u‖
      · simp only [hlt, ↓reduceIte]; exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
      · simp only [hlt, ↓reduceIte]; positivity)
  have htsum_enorm : ∑' i : ℤ, ENNReal.ofReal (qSeq L φ c₁ i) ≤ ENNReal.ofReal (2 * G₁) := by
    simp_rw [hq_eq]; rw [_root_.tsum_comm]
    have hu_bd (u : Fin 2 → ℤ) :
        (∑' i : ℤ, ENNReal.ofReal (h i u)) ≤ ENNReal.ofReal (2 * g u) := by
      by_cases hu : u = 0
      · subst hu; simp [show ∀ i : ℤ, ENNReal.ofReal (h i 0) = 0 from fun i ↦ by
          have : ¬((2 : ℝ) ^ (i - 2) * φ.rIn < 0) := not_lt.2 (by positivity); simp [h, this]]
      have hξ : 0 < ‖freqVec L u‖ := norm_pos_iff.2 (freqVec_ne_zero hu)
      obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow (div_pos hξ hrIn) (one_lt_two (α := ℝ))
      let i₀ : ℤ := m + 2; let e : ℤ ≃ ℤ := Equiv.subLeft i₀
      have hi₀_hi : ‖freqVec L u‖ ≤ (2 : ℝ) ^ (i₀ - 1) * φ.rIn := by
        simpa only [i₀, show m + 2 - 1 = m + 1 by ring] using (div_le_iff₀ hrIn).1 hm2
      rw [← e.tsum_eq,
        tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
      have hneg : ∑' n : ℕ, ENNReal.ofReal (h (e (-(n + 1 : ℤ))) u) = 0 :=
        tsum_eq_zero_iff.2 fun n ↦ by
          have hge : i₀ - 1 ≤ e (-1 + -(n : ℤ)) - 2 := by
            simp only [e, Equiv.subLeft_apply]; omega
          simp [h, not_lt.2 (hi₀_hi.trans (mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right₀ one_le_two hge) hrIn.le))]
      rw [hneg, add_zero]
      have hnat (n : ℕ) :
          ENNReal.ofReal (h (e n) u) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n * g u) := by
        refine ENNReal.ofReal_le_ofReal ?_; dsimp only [h]; split_ifs with hlt
        · have hpow : (2 : ℝ) ^ (e n - 2) = (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (i₀ - 2) := by
            rw [show e n - 2 = (-(n : ℤ)) + (i₀ - 2) by simp [e]; ring,
              zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, one_div, inv_pow]
          have hi₀_lo : (2 : ℝ) ^ (i₀ - 2) * φ.rIn < ‖freqVec L u‖ := by
            simpa only [i₀, add_sub_cancel_right] using (lt_div_iff₀ hrIn).1 hm1
          calc (2 : ℝ) ^ (e n - 2) * φ.rIn * ‖c₁ u‖
              = (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ (i₀ - 2) * φ.rIn * ‖c₁ u‖) := by
                rw [hpow]; ring
            _ ≤ (1 / 2 : ℝ) ^ n * g u := by dsimp only [g]; gcongr
        · positivity
      exact (_root_.tsum_le_tsum hnat).trans_eq ((ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ by positivity) ((summable_geometric_of_lt_one (by positivity)
          (by norm_num)).mul_right _)).symm.trans (by
            rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
            norm_num))
    refine (_root_.tsum_le_tsum hu_bd).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hc₁.mul_left 2), tsum_mul_left]
  have hfin (F : Finset ℤ) : ∑ i ∈ F, qSeq L φ c₁ i ≤ 2 * G₁ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ qSeq_nonneg L φ c₁ i]
    exact (CompleteLattice.summable.sum_le_tsum F fun _ _ ↦ zero_le).trans htsum_enorm
  have hsum_q := summable_of_sum_le (qSeq_nonneg L φ c₁) hfin
  have htsum_q := hsum_q.tsum_le_of_sum_le hfin
  have hsq_le (i : ℤ) : qSeq L φ c₁ i ^ 2 ≤ (2 * G₁) * qSeq L φ c₁ i := by
    rw [sq]; exact mul_le_mul_of_nonneg_right
      ((hsum_q.le_tsum i fun j _ ↦ qSeq_nonneg L φ c₁ j).trans htsum_q) (qSeq_nonneg L φ c₁ i)
  have hsum_sq := (hsum_q.mul_left (2 * G₁)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hsq_le
  refine ⟨hsum_sq, (hsum_sq.tsum_le_tsum hsq_le (hsum_q.mul_left (2 * G₁))).trans ?_⟩
  rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left htsum_q (by positivity)).trans_eq (by ring)

private def normalizeSeq (f : ℤ → ℝ) (M X : ℝ) (i : ℤ) : ℝ :=
  if X = 0 then 0 else f i / (Real.sqrt M * X)

private theorem normalizeSeq_sq_le {f : ℤ → ℝ} (hf_sum : Summable fun i ↦ f i ^ 2)
    (hf0 : ∀ i, 0 ≤ f i) {M X : ℝ} (hM : 0 < M) (hX : 0 ≤ X)
    (hf_tsum : ∑' i : ℤ, f i ^ 2 ≤ M * X ^ 2) :
    (∀ i, 0 ≤ normalizeSeq f M X i) ∧ Summable (fun i ↦ normalizeSeq f M X i ^ 2) ∧
      (∑' i, normalizeSeq f M X i ^ 2 ≤ 1) ∧
      ∀ i, f i = Real.sqrt M * X * normalizeSeq f M X i := by
  have hg0 (i : ℤ) : 0 ≤ normalizeSeq f M X i := by
    have := hf0 i; dsimp only [normalizeSeq]; split_ifs <;> positivity
  have hsum :
      Summable (fun i ↦ normalizeSeq f M X i ^ 2) ∧ ∑' i, normalizeSeq f M X i ^ 2 ≤ 1 := by
    by_cases h0 : X = 0
    · exact ⟨summable_zero.congr fun i ↦ by simp [normalizeSeq, h0], by simp [normalizeSeq, h0]⟩
    · have heq : (fun i ↦ normalizeSeq f M X i ^ 2) = fun i ↦ f i ^ 2 / (M * X ^ 2) := funext
        fun i ↦ by simp only [normalizeSeq, h0, ↓reduceIte, div_pow, mul_pow, Real.sq_sqrt hM.le]
      rw [heq, tsum_div_const]
      exact ⟨hf_sum.div_const _, (div_le_one (mul_pos hM (sq_pos_iff.2 h0))).2 hf_tsum⟩
  refine ⟨hg0, hsum.1, hsum.2, fun i ↦ ?_⟩; dsimp only [normalizeSeq]; split_ifs with h0
  · have hsq : f i ^ 2 = 0 := le_antisymm
      ((hf_sum.le_tsum i fun _ _ ↦ sq_nonneg _).trans (by simpa [h0] using hf_tsum)) (sq_nonneg _)
    rw [sq_eq_zero_iff.1 hsq, h0, MulZeroClass.mul_zero]
  · field_simp [mul_ne_zero (Real.sqrt_pos.2 hM).ne' h0]

private theorem enorm_fracLaplacianL2_coeff {L : Fin 2 → ℝ} {t r : ℝ} (htr : t ≤ r)
    (f : PeriodicBoxSobolev L r) (w : Fin 2 → ℤ) :
    ‖(fracLaplacianL2 L t htr f).coeff w‖ₑ =
      ENNReal.ofReal (fracLaplacianWeight L t w) * ‖f.coeff w‖ₑ := by
  rw [fracLaplacianL2_coeff, eNorm_mul, enorm_ofReal_eq,
    abs_of_nonneg (fracLaplacianWeight_nonneg L t w)]

private theorem zpow_rpow_le_of_annulus_band
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) (k : ℕ) {L : Fin 2 → ℝ}
    {i j : ℤ} (hij : |i - j| ≤ (k : ℤ)) {v : Fin 2 → ℤ}
    (hv_lo : (2 : ℝ) ^ (j - 1) * φ.rIn < ‖freqVec L v‖)
    (hv_hi : ‖freqVec L v‖ < (2 : ℝ) ^ j * φ.rOut) :
    ((2 : ℝ) ^ i) ^ ρ ≤
      max (((2 : ℝ) ^ (k + 1) / φ.rIn) ^ ρ) (((2 : ℝ) ^ k * φ.rOut) ^ (-ρ)) *
        fracLaplacianWeight L ρ v := by
  have hrIn := φ.rIn_pos; have hrOut := φ.rOut_pos; have habs := abs_le.1 hij
  have hv0 : v ≠ 0 := fun h0 ↦ by
    rw [h0, freqVec_zero, norm_zero] at hv_lo
    linarith [mul_pos (zpow_pos (two_pos (α := ℝ)) (j - 1)) hrIn]
  rw [fracLaplacianWeight_eq_norm_rpow L ρ hv0]
  have h2i : (0 : ℝ) < (2 : ℝ) ^ i := zpow_pos two_pos i
  have hv_pos : 0 < ‖freqVec L v‖ := norm_pos_iff.2 (freqVec_ne_zero hv0)
  rcases le_or_gt 0 ρ with hρ | hρ
  · have hle : (2 : ℝ) ^ i ≤ ((2 : ℝ) ^ (k + 1) / φ.rIn) * ‖freqVec L v‖ := by
      have hpow : (2 : ℝ) ^ (i - ((k + 1 : ℕ) : ℤ)) * φ.rIn ≤ ‖freqVec L v‖ :=
        (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) hrIn.le).trans
          hv_lo.le
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast] at hpow
      rw [div_mul_eq_mul_div, le_div_iff₀ hrIn]
      calc (2 : ℝ) ^ i * φ.rIn
          = (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ i * ((2 : ℝ) ^ (k + 1))⁻¹ * φ.rIn) := by field_simp
        _ ≤ (2 : ℝ) ^ (k + 1) * ‖freqVec L v‖ := by gcongr
    refine (Real.rpow_le_rpow h2i.le hle hρ).trans ?_
    rw [Real.mul_rpow (by positivity) hv_pos.le]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hv_pos.le _)
  · have hhi : ‖freqVec L v‖ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ k * φ.rOut) := by
      rw [← zpow_natCast (2 : ℝ) k, ← _root_.mul_assoc, ← zpow_add₀ two_ne_zero]
      exact hv_hi.le.trans (mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ one_le_two (by omega)) hrOut.le)
    have hbase := Real.rpow_le_rpow_of_nonpos hv_pos hhi hρ.le
    rw [Real.mul_rpow h2i.le (by positivity)] at hbase
    refine ((mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq' ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hv_pos.le _))
    rw [← _root_.mul_assoc, _root_.mul_comm (((2 : ℝ) ^ k * φ.rOut) ^ (-ρ)), _root_.mul_assoc,
      ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]

private theorem wideAnnulus_of_lpBlockCommMult_ne_zero {L : Fin 2 → ℝ}
    {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))} {σ : ℝ} {i : ℤ} {u v : Fin 2 → ℤ}
    (hu : ‖freqVec L u‖ ≤ (2 : ℝ) ^ (i - 2) * φ.rIn)
    (hm : lpBlockCommMult L φ σ i u v ≠ 0) : wideAnnulus L φ i (v - u) := by
  have hrIn := φ.rIn_pos; have hrOut := φ.rOut_pos
  have h2i2 : (2 : ℝ) ^ (i - 2) * φ.rIn + (2 : ℝ) ^ (i - 2) * φ.rIn =
      (2 : ℝ) ^ (i - 1) * φ.rIn := by
    rw [← two_mul, show i - 1 = 1 + (i - 2) by ring, zpow_add₀ two_ne_zero, zpow_one]; ring
  have h2i_rOut : (2 : ℝ) ^ i * φ.rOut + (2 : ℝ) ^ (i - 2) * φ.rIn ≤
      (2 : ℝ) ^ (i + 1) * φ.rOut := by
    have h2 : (2 : ℝ) ^ (i - 2) * φ.rIn ≤ (2 : ℝ) ^ i * φ.rOut := mul_le_mul
      (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_lt_rOut.le hrIn.le (by positivity)
    rw [zpow_add_one₀ two_ne_zero]; linarith
  by_cases h1 : φ.littlewoodPaley i (freqVec L (v - u)) ≠ 0
  · refine ⟨lt_of_le_of_lt (by linarith [mul_pos (zpow_pos (two_pos (α := ℝ)) (i - 2)) hrIn])
        (lt_of_not_ge fun h ↦ h1 (φ.littlewoodPaley_eq_zero_of_norm_le h)),
      (lt_of_not_ge fun h ↦ h1 (φ.littlewoodPaley_eq_zero_of_le_norm h)).trans_le
        (le_trans (le_add_of_nonneg_right (by positivity)) h2i_rOut)⟩
  · have h2 : φ.littlewoodPaley i (freqVec L v) ≠ 0 :=
      fun h0 ↦ hm (by rw [lpBlockCommMult_def, not_not.1 h1, h0]; simp)
    have hlo := lt_of_not_ge fun hle ↦ h2 (φ.littlewoodPaley_eq_zero_of_norm_le hle)
    have hhi := lt_of_not_ge fun hle ↦ h2 (φ.littlewoodPaley_eq_zero_of_le_norm hle)
    have htri1 : ‖freqVec L v‖ ≤ ‖freqVec L (v - u)‖ + ‖freqVec L u‖ := by
      simpa only [← freqVec_add, sub_add_cancel] using
        norm_add_le (freqVec L (v - u)) (freqVec L u)
    exact ⟨by linarith, (by rw [freqVec_sub_comm]; exact norm_sub_le (freqVec L v) (freqVec L u) :
      ‖freqVec L (v - u)‖ ≤ ‖freqVec L v‖ + ‖freqVec L u‖).trans_lt (by linarith)⟩

private def lpKρ (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) (k : ℕ) : ℝ :=
  max (((2 : ℝ) ^ (k + 1) / φ.rIn) ^ ρ) (((2 : ℝ) ^ k * φ.rOut) ^ (-ρ))

private theorem lpKρ_pos (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) (k : ℕ) :
    0 < lpKρ φ ρ k := have := φ.rIn_pos; lt_max_of_lt_left (by positivity)

private def lpCA (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (s ρ : ℝ) (k : ℕ) (M_G : ℝ) :
    ℝ := M_G * (4 / φ.rIn) ^ s * lpKρ φ ρ k

private theorem lpCA_pos (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (s ρ : ℝ) (k : ℕ)
    {M_G : ℝ} (hMG : 0 < M_G) : 0 < lpCA φ s ρ k M_G :=
  have := φ.rIn_pos; mul_pos (mul_pos hMG (by positivity)) (lpKρ_pos φ ρ k)

private def lpKB (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (s : ℝ) (i : ℤ) : ℝ :=
  φ.rOut ^ (s + 1) * (16 / φ.rIn ^ 2) * ((2 : ℝ) ^ i) ^ (s - 1)

private theorem lpKB_nonneg (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (s : ℝ) (i : ℤ) :
    0 ≤ lpKB φ s i := have := φ.rIn_pos; have := φ.rOut_pos; by dsimp only [lpKB]; positivity

private def lpCCD (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) (k : ℕ) : ℝ :=
  4 * φ.rOut / φ.rIn +
    max ((φ.rIn / 2) ^ (1 + ρ)) (φ.rOut ^ (1 + ρ)) * (4 / φ.rIn) * lpKρ φ ρ k

private theorem lpCCD_pos (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) (k : ℕ) :
    0 < lpCCD φ ρ k :=
  have := φ.rIn_pos; have := φ.rOut_pos
  add_pos (by positivity) (mul_pos (mul_pos (lt_max_of_lt_left (by positivity)) (by positivity))
    (lpKρ_pos φ ρ k))

private abbrev lpWideCoeff (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) {L : Fin 2 → ℝ}
    {t r : ℝ} (htr : t ≤ r) (f : PeriodicBoxSobolev L r) (i : ℤ) (w : Fin 2 → ℤ) : ℝ≥0∞ :=
  if wideAnnulus L φ i w then ‖(fracLaplacianL2 L t htr f).coeff w‖ₑ else 0

private abbrev lpMidBandCoeff (L : Fin 2 → ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    {s r₂ : ℝ} (hr₂ : s ≤ r₂) (f₂ : PeriodicBoxSobolev L r₂) (i : ℤ) (w : Fin 2 → ℤ) : ℝ≥0∞ :=
  if w ≠ 0 ∧ ‖freqVec L w‖ ≤ 3 * (2 : ℝ) ^ i * φ.rOut then
    ENNReal.ofReal (fracLaplacianWeight L (-s) w) * ‖(fracLaplacianL2 L s hr₂ f₂).coeff w‖ₑ
  else 0

private abbrev lpTailCoeff (L : Fin 2 → ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (c₁ : (Fin 2 → ℤ) → ℂ) (i : ℤ) (u : Fin 2 → ℤ) : ℝ≥0∞ :=
  if (2 : ℝ) ^ (i - 2) * φ.rIn < ‖freqVec L u‖ then
    ENNReal.ofReal ((2 : ℝ) ^ (i - 2) * φ.rIn * ‖c₁ u‖)
  else 0

private theorem lpComm_pointwise_bound
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) {s : ℝ} (hs0 : 0 ≤ s) (ρ : ℝ) (k : ℕ)
    {M_G : ℝ} (hMG : 0 < M_G)
    (hLip : ∀ (L : Fin 2 → ℝ) (i : ℤ) (u v : Fin 2 → ℤ),
      |lpBlockCommMult L φ (s + ρ + 1) i u v| ≤ M_G * ((2 : ℝ) ^ i) ^ (s + ρ) * ‖freqVec L u‖)
    {L : Fin 2 → ℝ} {r₁ r₂ r₃ : ℝ} (hr₁ : 2 ≤ r₁) (hr₂ : s ≤ r₂) (hr₃0 : 0 ≤ r₃) (hr₃ : ρ ≤ r₃)
    (f₁ : PeriodicBoxSobolev L r₁) {f₂ : PeriodicBoxSobolev L r₂} (hf₂ : IsZeroMean f₂)
    {i j : ℤ} (hij : |i - j| ≤ (k : ℤ)) {f₃ : PeriodicBoxSobolev L r₃}
    (hf₃ : InDyadicAnnulus L φ j f₃) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    ‖starRingEnd ℂ ((lpBlockCommMult L φ (s + ρ + 1) i p.1 p.2 : ℂ) *
        (inclusion (by linarith : (0 : ℝ) ≤ r₁) f₁).coeff p.1 *
        (inclusion (by linarith : (0 : ℝ) ≤ r₂) f₂).coeff (p.2 - p.1)) *
      (inclusion hr₃0 f₃).coeff p.2‖ₑ ≤
      ENNReal.ofReal (lpCA φ s ρ k M_G) *
        (ENNReal.ofReal (‖freqVec L p.1‖ * ‖f₁.coeff p.1‖) *
          lpWideCoeff φ hr₂ f₂ i (p.2 - p.1) * ‖(fracLaplacianL2 L ρ hr₃ f₃).coeff p.2‖ₑ) +
      ENNReal.ofReal (lpKB φ s i) *
        (lpWideCoeff φ hr₁ f₁ i p.1 * lpMidBandCoeff L φ hr₂ f₂ i (p.2 - p.1) *
          ‖(fracLaplacianL2 L ρ hr₃ f₃).coeff p.2‖ₑ) +
      ENNReal.ofReal (lpCCD φ ρ k) *
        (lpTailCoeff L φ f₁.coeff i p.1 * ‖(fracLaplacianL2 L s hr₂ f₂).coeff (p.2 - p.1)‖ₑ *
          ‖(fracLaplacianL2 L ρ hr₃ f₃).coeff p.2‖ₑ) := by
  rcases p with ⟨u, v⟩; dsimp only
  by_cases h0 : u = 0 ∨ v - u = 0 ∨ f₃.coeff v = 0
  · rcases h0 with rfl | hvu | hv3 <;> simp [*, (isZeroMean_iff f₂).1 hf₂]
  push Not at h0; obtain ⟨hu, hvu, hv3⟩ := h0
  obtain ⟨hv_lo, hv_hi⟩ := (inDyadicAnnulus_iff L φ j f₃).1 hf₃ v hv3
  have hrIn := φ.rIn_pos; have hrOut := φ.rOut_pos
  have h2i : (0 : ℝ) < (2 : ℝ) ^ i := zpow_pos two_pos i
  have hv0 : v ≠ 0 := fun h0 ↦ by
    rw [h0, freqVec_zero, norm_zero] at hv_lo; linarith [mul_pos (zpow_pos two_pos (j - 1)) hrIn]
  have h2ρ : ((2 : ℝ) ^ i) ^ ρ ≤ lpKρ φ ρ k * fracLaplacianWeight L ρ v :=
    zpow_rpow_le_of_annulus_band φ ρ k hij hv_lo hv_hi
  have hfw_s := fracLaplacianWeight_nonneg L s (v - u)
  have hfwρ := fracLaplacianWeight_nonneg L ρ v
  have h2i_pow : (2 : ℝ) ^ i = (4 / φ.rIn) * ((2 : ℝ) ^ (i - 2) * φ.rIn) := by
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (-2 : ℤ) = (4 : ℝ)⁻¹ by norm_num]
    field_simp [hrIn.ne']
  rw [eNorm_mul, enorm_conj_eq, eNorm_mul, eNorm_mul, enorm_ofReal_eq,
    inclusion_coeff, inclusion_coeff, inclusion_coeff]
  rcases le_or_gt ‖freqVec L u‖ ((2 : ℝ) ^ (i - 2) * φ.rIn) with hu_sm | hu_lg
  · refine le_trans ?_ (le_self_add.trans le_self_add)
    by_cases hm0 : lpBlockCommMult L φ (s + ρ + 1) i u v = 0
    · simp [hm0]
    have hwide := wideAnnulus_of_lpBlockCommMult_ne_zero hu_sm hm0
    have h2s : ((2 : ℝ) ^ i) ^ s ≤ (4 / φ.rIn) ^ s * fracLaplacianWeight L s (v - u) := by
      rw [fracLaplacianWeight_eq_norm_rpow L s hvu,
        ← Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact Real.rpow_le_rpow h2i.le
        (h2i_pow ▸ mul_le_mul_of_nonneg_left hwide.1.le (by positivity)) hs0
    have hmult_e : ENNReal.ofReal |lpBlockCommMult L φ (s + ρ + 1) i u v| ≤
        ENNReal.ofReal (lpCA φ s ρ k M_G) * ENNReal.ofReal ‖freqVec L u‖ *
          ENNReal.ofReal (fracLaplacianWeight L s (v - u)) *
          ENNReal.ofReal (fracLaplacianWeight L ρ v) := by
      have hCA := (lpCA_pos φ s ρ k hMG).le
      have hmult_r : |lpBlockCommMult L φ (s + ρ + 1) i u v| ≤
          lpCA φ s ρ k M_G * ‖freqVec L u‖ * fracLaplacianWeight L s (v - u) *
            fracLaplacianWeight L ρ v := by
        calc |lpBlockCommMult L φ (s + ρ + 1) i u v|
            ≤ M_G * (((2 : ℝ) ^ i) ^ s * ((2 : ℝ) ^ i) ^ ρ) * ‖freqVec L u‖ := by
              simpa only [Real.rpow_add h2i] using hLip L i u v
          _ ≤ M_G * (((4 / φ.rIn) ^ s * fracLaplacianWeight L s (v - u)) *
                (lpKρ φ ρ k * fracLaplacianWeight L ρ v)) * ‖freqVec L u‖ := by gcongr
          _ = lpCA φ s ρ k M_G * ‖freqVec L u‖ * fracLaplacianWeight L s (v - u) *
                fracLaplacianWeight L ρ v := by dsimp only [lpCA]; ring
      refine (ENNReal.ofReal_le_ofReal hmult_r).trans_eq ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCA (norm_nonneg _)) hfw_s),
        ENNReal.ofReal_mul (mul_nonneg hCA (norm_nonneg _)), ENNReal.ofReal_mul hCA]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hmult_e zero_le) zero_le) zero_le).trans_eq ?_
    dsimp only [lpWideCoeff]; rw [ite_eq_left hwide]
    simp only [enorm_fracLaplacianL2_coeff hr₃, enorm_fracLaplacianL2_coeff hr₂,
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]; ring
  have hvu_pos : 0 < ‖freqVec L (v - u)‖ := norm_pos_iff.2 (freqVec_ne_zero hvu)
  have hv_pos : 0 < ‖freqVec L v‖ := norm_pos_iff.2 (freqVec_ne_zero hv0)
  let C_C := 4 * φ.rOut / φ.rIn
  let C_D := max ((φ.rIn / 2) ^ (1 + ρ)) (φ.rOut ^ (1 + ρ)) * (4 / φ.rIn) * lpKρ φ ρ k
  have hCD_nn : 0 ≤ C_D := by have := (lpKρ_pos φ ρ k).le; positivity
  have h2i2_nn : 0 ≤ (2 : ℝ) ^ (i - 2) * φ.rIn := by positivity
  let tail := lpTailCoeff L φ f₁.coeff i u *
    ‖(fracLaplacianL2 L s hr₂ f₂).coeff (v - u)‖ₑ * ‖(fracLaplacianL2 L ρ hr₃ f₃).coeff v‖ₑ
  have htail_eq (c : ℝ) (hc : 0 ≤ c) :
      ENNReal.ofReal (c * ((2 : ℝ) ^ (i - 2) * φ.rIn) * fracLaplacianWeight L s (v - u) *
          fracLaplacianWeight L ρ v) * ‖f₁.coeff u‖ₑ * ‖f₂.coeff (v - u)‖ₑ * ‖f₃.coeff v‖ₑ =
        ENNReal.ofReal c * tail := by
    dsimp only [tail, lpTailCoeff]; rw [ite_eq_left hu_lg]
    simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc h2i2_nn) hfw_s),
      ENNReal.ofReal_mul (mul_nonneg hc h2i2_nn), ENNReal.ofReal_mul hc,
      ENNReal.ofReal_mul h2i2_nn, ofReal_norm,
      enorm_fracLaplacianL2_coeff hr₃, enorm_fracLaplacianL2_coeff hr₂]; ring
  have hm_split : ENNReal.ofReal |lpBlockCommMult L φ (s + ρ + 1) i u v| ≤
      ENNReal.ofReal |fracLaplacianWeight L (s + ρ + 1) v * φ.littlewoodPaley i (freqVec L v)| +
      ENNReal.ofReal |fracLaplacianWeight L (s + ρ + 1) (v - u) *
        φ.littlewoodPaley i (freqVec L (v - u))| :=
    (ENNReal.ofReal_le_ofReal (by rw [lpBlockCommMult_def]; exact abs_sub _ _)).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
  have hterm2_e : ENNReal.ofReal |fracLaplacianWeight L (s + ρ + 1) (v - u) *
        φ.littlewoodPaley i (freqVec L (v - u))| * ‖f₁.coeff u‖ₑ *
        ‖f₂.coeff (v - u)‖ₑ * ‖f₃.coeff v‖ₑ ≤ ENNReal.ofReal C_D * tail := by
    rw [← htail_eq C_D hCD_nn]; gcongr
    by_cases hlp : φ.littlewoodPaley i (freqVec L (v - u)) = 0
    · simp only [hlp, MulZeroClass.mul_zero, abs_zero]; positivity
    have hw_lo := lt_of_not_ge fun hle ↦ hlp (φ.littlewoodPaley_eq_zero_of_norm_le hle)
    have hw_hi := lt_of_not_ge fun hle ↦ hlp (φ.littlewoodPaley_eq_zero_of_le_norm hle)
    have hw_1ρ : ‖freqVec L (v - u)‖ ^ (1 + ρ) ≤
        max ((φ.rIn / 2) ^ (1 + ρ)) (φ.rOut ^ (1 + ρ)) * ((2 : ℝ) ^ i) ^ (1 + ρ) := by
      rcases le_or_gt 0 (1 + ρ) with h1ρ | h1ρ
      · exact (Real.rpow_le_rpow hvu_pos.le (hw_hi.le.trans_eq (_root_.mul_comm _ _)) h1ρ).trans
          (by rw [Real.mul_rpow hrOut.le h2i.le]; gcongr; exact le_max_right _ _)
      · have hlo' : (φ.rIn / 2) * (2 : ℝ) ^ i ≤ ‖freqVec L (v - u)‖ := by
          rw [show (φ.rIn / 2) * (2 : ℝ) ^ i = (2 : ℝ) ^ (i - 1) * φ.rIn by
            rw [zpow_sub_one₀ two_ne_zero]; ring]; exact hw_lo.le
        exact (Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hrIn) h2i) hlo' h1ρ.le).trans
          (by rw [Real.mul_rpow (half_pos hrIn).le h2i.le]; gcongr; exact le_max_left _ _)
    have h2_1ρ : ((2 : ℝ) ^ i) ^ (1 + ρ) ≤ ((4 / φ.rIn) * ((2 : ℝ) ^ (i - 2) * φ.rIn)) *
        (lpKρ φ ρ k * fracLaplacianWeight L ρ v) := by
      rw [Real.rpow_add h2i, Real.rpow_one, ← h2i_pow]; gcongr
    rw [abs_mul, abs_of_nonneg (fracLaplacianWeight_nonneg L _ _)]
    refine (mul_le_of_le_one_right (fracLaplacianWeight_nonneg L _ _)
      (abs_littlewoodPaley_le_one_bd φ i _)).trans ?_
    rw [fracLaplacianWeight_eq_norm_rpow L (s + ρ + 1) hvu, show s + ρ + 1 = s + (1 + ρ) by ring,
      Real.rpow_add hvu_pos, ← fracLaplacianWeight_eq_norm_rpow L s hvu]
    exact (mul_le_mul_of_nonneg_left (hw_1ρ.trans (mul_le_mul_of_nonneg_left h2_1ρ
      (le_max_of_le_left (by positivity)))) hfw_s).trans_eq (by dsimp only [C_D]; ring)
  have hterm1_e : ENNReal.ofReal |fracLaplacianWeight L (s + ρ + 1) v *
        φ.littlewoodPaley i (freqVec L v)| * ‖f₁.coeff u‖ₑ *
        ‖f₂.coeff (v - u)‖ₑ * ‖f₃.coeff v‖ₑ ≤
      ENNReal.ofReal (lpKB φ s i) * (lpWideCoeff φ hr₁ f₁ i u *
        lpMidBandCoeff L φ hr₂ f₂ i (v - u) * ‖(fracLaplacianL2 L ρ hr₃ f₃).coeff v‖ₑ) +
      ENNReal.ofReal C_C * tail := by
    by_cases hlp : φ.littlewoodPaley i (freqVec L v) = 0
    · rw [hlp]; simp
    have hv_lp_hi := lt_of_not_ge fun hle ↦ hlp (φ.littlewoodPaley_eq_zero_of_le_norm hle)
    have habs_v : |fracLaplacianWeight L (s + ρ + 1) v * φ.littlewoodPaley i (freqVec L v)| ≤
        ‖freqVec L v‖ ^ (s + 1) * fracLaplacianWeight L ρ v := by
      rw [abs_mul, abs_of_nonneg (fracLaplacianWeight_nonneg L _ _)]
      refine (mul_le_of_le_one_right (fracLaplacianWeight_nonneg L _ _)
        (abs_littlewoodPaley_le_one_bd φ i _)).trans_eq ?_
      rw [fracLaplacianWeight_eq_norm_rpow L (s + ρ + 1) hv0,
        show s + ρ + 1 = (s + 1) + ρ by ring, Real.rpow_add hv_pos,
        ← fracLaplacianWeight_eq_norm_rpow L ρ hv0]
    rcases lt_or_ge ‖freqVec L u‖ ((2 : ℝ) ^ (i + 1) * φ.rOut) with hu_mid | hu_big
    · refine le_trans ?_ le_self_add
      have hwide_u : wideAnnulus L φ i u := ⟨hu_lg, hu_mid⟩
      have htri : ‖freqVec L (v - u)‖ ≤ 3 * (2 : ℝ) ^ i * φ.rOut := by
        rw [freqVec_sub_comm]; refine (norm_sub_le (freqVec L v) (freqVec L u)).trans ?_
        rw [zpow_add_one₀ two_ne_zero] at hu_mid; linarith
      have hvs1 : ‖freqVec L v‖ ^ (s + 1) ≤ φ.rOut ^ (s + 1) * ((2 : ℝ) ^ i) ^ (s + 1) :=
        (Real.rpow_le_rpow hv_pos.le hv_lp_hi.le (by linarith)).trans_eq
          (by rw [Real.mul_rpow h2i.le hrOut.le, _root_.mul_comm])
      have h2i_sq : ((2 : ℝ) ^ i) ^ (2 : ℝ) ≤ (16 / φ.rIn ^ 2) * fracLaplacianWeight L 2 u := by
        rw [Real.rpow_two, fracLaplacianWeight_two, ← norm_freqVec_sq]
        exact (pow_le_pow_left₀ h2i.le (h2i_pow ▸
          mul_le_mul_of_nonneg_left hu_lg.le (by positivity)) 2).trans_eq (by ring)
      have hr_v : |fracLaplacianWeight L (s + ρ + 1) v * φ.littlewoodPaley i (freqVec L v)| ≤
          lpKB φ s i * fracLaplacianWeight L 2 u * (fracLaplacianWeight L (-s) (v - u) *
            fracLaplacianWeight L s (v - u)) * fracLaplacianWeight L ρ v := by
        calc |fracLaplacianWeight L (s + ρ + 1) v * φ.littlewoodPaley i (freqVec L v)|
            ≤ ‖freqVec L v‖ ^ (s + 1) * fracLaplacianWeight L ρ v := habs_v
          _ ≤ (φ.rOut ^ (s + 1) * (((2 : ℝ) ^ i) ^ (s - 1) *
                ((16 / φ.rIn ^ 2) * fracLaplacianWeight L 2 u))) *
                fracLaplacianWeight L ρ v := by
              gcongr; refine hvs1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
              rw [show s + 1 = (s - 1) + 2 by ring, Real.rpow_add h2i]
              exact mul_le_mul_of_nonneg_left h2i_sq (by positivity)
          _ = lpKB φ s i * fracLaplacianWeight L 2 u * (fracLaplacianWeight L (-s) (v - u) *
                fracLaplacianWeight L s (v - u)) * fracLaplacianWeight L ρ v := by
              rw [← fracLaplacianWeight_add, neg_add_cancel,
                fracLaplacianWeight_zero_left_of_ne_zero L hvu, mul_one]; dsimp only [lpKB]; ring
      have h2 := fracLaplacianWeight_nonneg L 2 u
      have hns := fracLaplacianWeight_nonneg L (-s) (v - u)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal hr_v) zero_le) zero_le) zero_le).trans_eq ?_
      dsimp only [lpWideCoeff, lpMidBandCoeff]; rw [ite_eq_left hwide_u, ite_eq_left ⟨hvu, htri⟩]
      simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (lpKB_nonneg φ s i) h2)
          (mul_nonneg hns hfw_s)), ENNReal.ofReal_mul (mul_nonneg (lpKB_nonneg φ s i) h2),
        ENNReal.ofReal_mul (lpKB_nonneg φ s i), ENNReal.ofReal_mul hns,
        enorm_fracLaplacianL2_coeff hr₃, enorm_fracLaplacianL2_coeff hr₂,
        enorm_fracLaplacianL2_coeff hr₁]; ring
    · refine le_trans ?_ le_add_self; rw [← htail_eq C_C (by positivity)]; gcongr
      have hvu_gt : φ.rOut * (2 : ℝ) ^ i ≤ ‖freqVec L (v - u)‖ := by
        have htri : ‖freqVec L u‖ ≤ ‖freqVec L (v - u)‖ + ‖freqVec L v‖ := by
          rw [show freqVec L u = freqVec L v - freqVec L (v - u) by rw [freqVec_sub_comm]; abel]
          exact (norm_sub_le _ _).trans_eq (add_comm _ _)
        rw [zpow_add_one₀ two_ne_zero] at hu_big; linarith
      calc |fracLaplacianWeight L (s + ρ + 1) v * φ.littlewoodPaley i (freqVec L v)|
          ≤ ‖freqVec L v‖ ^ (s + 1) * fracLaplacianWeight L ρ v := habs_v
        _ ≤ (φ.rOut * (2 : ℝ) ^ i) ^ (s + 1) * fracLaplacianWeight L ρ v :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv_pos.le
              (hv_lp_hi.le.trans_eq (_root_.mul_comm _ _)) (by linarith)) hfwρ
        _ ≤ ((φ.rOut * (2 : ℝ) ^ i) * fracLaplacianWeight L s (v - u)) *
              fracLaplacianWeight L ρ v := by
            rw [show s + 1 = 1 + s by ring, Real.rpow_add (mul_pos hrOut h2i), Real.rpow_one]
            gcongr; rw [fracLaplacianWeight_eq_norm_rpow L s hvu]
            exact Real.rpow_le_rpow (mul_pos hrOut h2i).le hvu_gt hs0
        _ = C_C * ((2 : ℝ) ^ (i - 2) * φ.rIn) * fracLaplacianWeight L s (v - u) *
              fracLaplacianWeight L ρ v := by rw [h2i_pow]; dsimp only [C_C]; ring
  refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm_split zero_le) zero_le) zero_le).trans_eq
    (by simp only [_root_.add_mul]; rfl)).trans ?_
  refine ((add_le_add hterm1_e hterm2_e).trans_eq ?_).trans (add_le_add_left le_add_self _)
  rw [add_assoc, ← _root_.add_mul, ← ENNReal.ofReal_add (by positivity) hCD_nn]; rfl

private theorem lpComm_midBand_l1_bound (L : Fin 2 → ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) {s r₂ : ℝ} (hr₂ : s ≤ r₂)
    {C_lat : ℝ} (hClat : 0 < C_lat)
    (hlat : ∀ {R : ℝ}, 0 ≤ R →
      Summable (fun w : Fin 2 → ℤ ↦
        if w ≠ 0 ∧ ‖freqVec L w‖ ≤ R then (fracLaplacianWeight L (-s) w) ^ 2 else 0) ∧
      (∑' w : Fin 2 → ℤ,
        if w ≠ 0 ∧ ‖freqVec L w‖ ≤ R then (fracLaplacianWeight L (-s) w) ^ 2 else 0) ≤
        C_lat * maxLen L ^ 2 * R ^ (2 - 2 * s))
    (f₂ : PeriodicBoxSobolev L r₂) (i : ℤ) :
    let M_lat :=
      Real.sqrt C_lat * maxLen L * (3 * φ.rOut) ^ (1 - s) * ((2 : ℝ) ^ i) ^ (1 - s)
    ∑' w, lpMidBandCoeff L φ hr₂ f₂ i w ≤
      ENNReal.ofReal M_lat *
        (∑' w, ‖(fracLaplacianL2 L s hr₂ f₂).coeff w‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  intro M_lat; let R : ℝ := 3 * (2 : ℝ) ^ i * φ.rOut
  have hrOut := φ.rOut_pos; have hR : 0 ≤ R := by positivity
  let K_w : (Fin 2 → ℤ) → ℝ≥0∞ := fun w ↦
    if w ≠ 0 ∧ ‖freqVec L w‖ ≤ R then ENNReal.ofReal (fracLaplacianWeight L (-s) w) else 0
  have hKw_sq : ∑' w : Fin 2 → ℤ, K_w w ^ (2 : ℝ) ≤
      ENNReal.ofReal (C_lat * maxLen L ^ 2 * R ^ (2 - 2 * s)) := by
    have heq : (∑' w : Fin 2 → ℤ, K_w w ^ (2 : ℝ)) = ENNReal.ofReal (∑' w : Fin 2 → ℤ,
        if w ≠ 0 ∧ ‖freqVec L w‖ ≤ R then (fracLaplacianWeight L (-s) w) ^ 2 else 0) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity) (hlat hR).1]
      exact tsum_congr fun w ↦ by
        dsimp only [K_w]; rw [ENNReal.rpow_two]
        by_cases hw : w ≠ 0 ∧ ‖freqVec L w‖ ≤ R <;>
          simp [hw, ENNReal.ofReal_pow (fracLaplacianWeight_nonneg L (-s) w)]
    exact heq ▸ ENNReal.ofReal_le_ofReal (hlat hR).2
  have hr_eq : Real.sqrt (C_lat * maxLen L ^ 2 * R ^ (2 - 2 * s)) = M_lat := by
    rw [Real.sqrt_mul (mul_nonneg hClat.le (sq_nonneg _)), Real.sqrt_mul hClat.le,
      Real.sqrt_sq (maxLen_nonneg L), Real.sqrt_eq_rpow (R ^ (2 - 2 * s)), ← Real.rpow_mul hR,
      show (2 - 2 * s) * (1 / 2 : ℝ) = 1 - s by ring,
      show R = (3 * φ.rOut) * (2 : ℝ) ^ i by dsimp only [R]; ring,
      Real.mul_rpow (by positivity) (zpow_nonneg zero_le_two _)]; dsimp only [M_lat]; ring
  rw [show (∑' w, lpMidBandCoeff L φ hr₂ f₂ i w) =
      ∑' w, K_w w * ‖(fracLaplacianL2 L s hr₂ f₂).coeff w‖ₑ from
    tsum_congr fun w ↦ by dsimp only [lpMidBandCoeff, K_w]; split_ifs <;> simp]
  refine (ENNReal.inner_le_Lp_mul_Lq_tsum _ _ Real.HolderConjugate.two_two).trans ?_
  have hsqrt_le : (∑' w, K_w w ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal M_lat := by
    simp_rw [← ENNReal.rpow_two]
    exact (ENNReal.rpow_le_rpow hKw_sq (by positivity)).trans_eq (by
      rw [← hr_eq, Real.sqrt_eq_rpow,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)])
  simp_rw [ENNReal.rpow_two]; gcongr

/-- **Littlewood–Paley dyadic commutator estimate**: for `0 ≤ s < 1`, `ρ : ℝ`, and `k : ℕ`, there
exists `C > 0` depending only on `(φ, s, ρ, k)` such that for any periodic box lengths `L`,
fields `f₁ ∈ H^{r₁}` (`r₁ ≥ 2`) with `‖ξ_u‖ ‖f₁.coeff u‖ ∈ ℓ¹`, and zero-mean `f₂ ∈ H^{r₂}`
(`r₂ ≥ s`), there exists a single `ℓ²(ℤ)`-normalized sequence `c` (independent of `i, j, f₃`)
bounding `‖lpBlockCommInner L φ (s + ρ + 1) i f₁ f₂ f₃‖` uniformly for all `|i - j| ≤ k` and
`InDyadicAnnulus L φ j f₃`. -/
theorem exists_norm_lpBlockCommInner_le
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ρ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : Fin 2 → ℝ} {r₁ r₂ r₃ : ℝ} (hr₁ : 2 ≤ r₁) (hr₂ : s ≤ r₂)
      (hr₃0 : 0 ≤ r₃) (hr₃ : ρ ≤ r₃) (f₁ : PeriodicBoxSobolev L r₁),
      (Summable fun u : Fin 2 → ℤ ↦ ‖freqVec L u‖ * ‖f₁.coeff u‖) →
      ∀ {f₂ : PeriodicBoxSobolev L r₂}, IsZeroMean f₂ →
        ∃ c : ℤ → ℝ, (∀ i, 0 ≤ c i) ∧ Summable (fun i ↦ c i ^ 2) ∧ (∑' i, c i ^ 2 ≤ 1) ∧
          ∀ (i j : ℤ), |i - j| ≤ (k : ℤ) → ∀ (f₃ : PeriodicBoxSobolev L r₃),
            InDyadicAnnulus L φ j f₃ →
            ‖lpBlockCommInner L φ (s + ρ + 1) i (inclusion (by linarith) f₁)
                (inclusion (by linarith) f₂) (inclusion hr₃0 f₃)‖ ≤
              C * c i *
                ((∑' u : Fin 2 → ℤ, ‖freqVec L u‖ * ‖f₁.coeff u‖) +
                  (maxLen L / Real.sqrt (boxVol L)) * ‖fracLaplacianL2 L 2 hr₁ f₁‖) *
                ‖fracLaplacianL2 L s hr₂ f₂‖ * ‖fracLaplacianL2 L ρ hr₃ f₃‖ := by
  have hrIn := φ.rIn_pos; have hrOut := φ.rOut_pos
  obtain ⟨M_G, hMG, hLip⟩ := exists_lipschitz_lpBlockCommMult φ s ρ
  obtain ⟨L_ov, hn_ov⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  let M_ov : ℝ := (L_ov + 3 : ℕ); have hMov_pos : 0 < M_ov := by positivity
  obtain ⟨C_lat, hClat, hlat⟩ := tsum_freqSq_inv_rpow_le hs0 hs1
  let C_A := lpCA φ s ρ k M_G; let C_CD := lpCCD φ ρ k
  let C_B := φ.rOut ^ (s + 1) * (16 / φ.rIn ^ 2) * Real.sqrt C_lat * (3 * φ.rOut) ^ (1 - s)
  have hCA := lpCA_pos φ s ρ k hMG; have hCB : 0 < C_B := by positivity
  have hCCD := lpCCD_pos φ ρ k
  let C_tot := (C_A * Real.sqrt M_ov + C_B * Real.sqrt M_ov + 2 * C_CD) * Real.sqrt 3
  refine ⟨C_tot, by positivity, fun {L r₁ r₂ r₃} hr₁ hr₂ hr₃0 hr₃ f₁ h1l1 {f₂} hf₂ ↦ ?_⟩
  let G₁ := ∑' u : Fin 2 → ℤ, ‖freqVec L u‖ * ‖f₁.coeff u‖
  let X₂ := ‖fracLaplacianL2 L s hr₂ f₂‖; let N₁ := ‖fracLaplacianL2 L 2 hr₁ f₁‖
  have hG₁_nn : 0 ≤ G₁ := tsum_nonneg fun _ ↦ by positivity
  obtain ⟨ha_sum, ha_tsum⟩ := tsum_annulusNorm_sq_le L φ hn_ov.le (fracLaplacianL2 L s hr₂ f₂)
  obtain ⟨hb_sum, hb_tsum⟩ := tsum_annulusNorm_sq_le L φ hn_ov.le (fracLaplacianL2 L 2 hr₁ f₁)
  obtain ⟨hq_sum, hq_tsum⟩ := tsum_qSeq_sq_le L φ h1l1
  let a' := normalizeSeq (annulusNorm L φ (fracLaplacianL2 L s hr₂ f₂)) M_ov X₂
  let b' := normalizeSeq (annulusNorm L φ (fracLaplacianL2 L 2 hr₁ f₁)) M_ov N₁
  let q' := normalizeSeq (qSeq L φ f₁.coeff) 4 G₁
  obtain ⟨ha'_nn, ha'_sum, ha'_tsum, ha_eq⟩ := normalizeSeq_sq_le ha_sum
    (annulusNorm_nonneg L φ _) hMov_pos (norm_nonneg _) ha_tsum
  obtain ⟨hb'_nn, hb'_sum, hb'_tsum, hb_eq⟩ := normalizeSeq_sq_le hb_sum
    (annulusNorm_nonneg L φ _) hMov_pos (norm_nonneg _) hb_tsum
  obtain ⟨hq'_nn, hq'_sum, hq'_tsum, hq_eq⟩ := normalizeSeq_sq_le hq_sum
    (qSeq_nonneg L φ f₁.coeff) (by norm_num : (0 : ℝ) < 4) hG₁_nn hq_tsum
  let c : ℤ → ℝ := fun i ↦ Real.sqrt ((a' i ^ 2 + b' i ^ 2 + q' i ^ 2) / 3)
  have hc_sq : (fun i ↦ c i ^ 2) = fun i ↦ (a' i ^ 2 + b' i ^ 2 + q' i ^ 2) / 3 :=
    funext fun i ↦ Real.sq_sqrt (by positivity)
  refine ⟨c, fun i ↦ Real.sqrt_nonneg _,
    by rw [hc_sq]; exact ((ha'_sum.add hb'_sum).add hq'_sum).div_const 3,
    by rw [hc_sq, tsum_div_const, (ha'_sum.add hb'_sum).tsum_add hq'_sum,
         ha'_sum.tsum_add hb'_sum]; linarith, fun i j hij f₃ hf₃ ↦ ?_⟩
  have hsqrt3 (x : ℝ) (hx : 0 ≤ x) (hsq : x ^ 2 ≤ a' i ^ 2 + b' i ^ 2 + q' i ^ 2) :
      x ≤ Real.sqrt 3 * c i := (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 <| by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; linarith
  have ha'_le := hsqrt3 _ (ha'_nn i) (by linarith [sq_nonneg (b' i), sq_nonneg (q' i)])
  have hb'_le := hsqrt3 _ (hb'_nn i) (by linarith [sq_nonneg (a' i), sq_nonneg (q' i)])
  have hq'_le := hsqrt3 _ (hq'_nn i) (by linarith [sq_nonneg (a' i), sq_nonneg (b' i)])
  let X₁ := G₁ + (maxLen L / Real.sqrt (boxVol L)) * N₁; let N₃ := ‖fracLaplacianL2 L ρ hr₃ f₃‖
  have hX2_nn := norm_nonneg (fracLaplacianL2 L s hr₂ f₂)
  have hM1_nn : 0 ≤ (maxLen L / Real.sqrt (boxVol L)) * N₁ :=
    mul_nonneg (div_nonneg (maxLen_nonneg L) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hRHS_nn : 0 ≤ C_tot * c i * X₁ * X₂ * N₃ := by
    have : 0 ≤ c i := Real.sqrt_nonneg _; have : 0 ≤ X₁ := add_nonneg hG₁_nn hM1_nn; positivity
  let A_A : (Fin 2 → ℤ) → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (‖freqVec L u‖ * ‖f₁.coeff u‖)
  let B_A := lpWideCoeff φ hr₂ f₂ i; let A_B := lpWideCoeff φ hr₁ f₁ i
  let B_B := lpMidBandCoeff L φ hr₂ f₂ i; let A_CD := lpTailCoeff L φ f₁.coeff i
  let B_CD : (Fin 2 → ℤ) → ℝ≥0∞ := fun w ↦ ‖(fracLaplacianL2 L s hr₂ f₂).coeff w‖ₑ
  let C₃ : (Fin 2 → ℤ) → ℝ≥0∞ := fun v ↦ ‖(fracLaplacianL2 L ρ hr₃ f₃).coeff v‖ₑ
  let P₁ := C_A * G₁ * annulusNorm L φ (fracLaplacianL2 L s hr₂ f₂) i * N₃
  let P₂ := C_B * (maxLen L / Real.sqrt (boxVol L)) *
    annulusNorm L φ (fracLaplacianL2 L 2 hr₁ f₁) i * X₂ * N₃
  let P₃ := C_CD * qSeq L φ f₁.coeff i * X₂ * N₃
  have hA_bd : ENNReal.ofReal (boxVol L) * ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      ENNReal.ofReal C_A * (A_A p.1 * B_A (p.2 - p.1) * C₃ p.2) ≤ ENNReal.ofReal P₁ :=
    enorm_conv_l1_l2_vol_bound L A_A B_A C₃ hCA.le hG₁_nn (annulusNorm_nonneg L φ _ _)
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h1l1).symm
      (boxVol_mul_tsum_wideAnnulus_enorm_eq L φ _ i) (boxVol_mul_tsum_sq_enorm_eq _)
  have hB_bd : ENNReal.ofReal (boxVol L) * ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      ENNReal.ofReal (lpKB φ s i) * (A_B p.1 * B_B (p.2 - p.1) * C₃ p.2) ≤ ENNReal.ofReal P₂ := by
    let M_lat := Real.sqrt C_lat * maxLen L * (3 * φ.rOut) ^ (1 - s) * ((2 : ℝ) ^ i) ^ (1 - s)
    rw [show P₂ = lpKB φ s i * M_lat * (Real.sqrt (boxVol L))⁻¹ *
        annulusNorm L φ (fracLaplacianL2 L 2 hr₁ f₁) i * X₂ * N₃ by
      rw [show lpKB φ s i * M_lat * (Real.sqrt (boxVol L))⁻¹ = C_B * (((2 : ℝ) ^ i) ^ (s - 1) *
          ((2 : ℝ) ^ i) ^ (1 - s)) * (maxLen L * (Real.sqrt (boxVol L))⁻¹) by
          dsimp only [lpKB, M_lat, C_B]; ring, ← Real.rpow_add (zpow_pos two_pos i),
        show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero, mul_one, ← div_eq_mul_inv]]
    exact enorm_conv_l2_l1_vol_bound L A_B B_B B_CD C₃ (lpKB_nonneg φ s i)
      (by dsimp only [M_lat]; have := maxLen_nonneg L; positivity)
      (annulusNorm_nonneg L φ _ _) hX2_nn (lpComm_midBand_l1_bound L φ hr₂ hClat (hlat L) f₂ i)
      (boxVol_mul_tsum_wideAnnulus_enorm_eq L φ _ i) (boxVol_mul_tsum_sq_enorm_eq _)
      (boxVol_mul_tsum_sq_enorm_eq _)
  have hCD_bd : ENNReal.ofReal (boxVol L) * ∑' p : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      ENNReal.ofReal C_CD * (A_CD p.1 * B_CD (p.2 - p.1) * C₃ p.2) ≤ ENNReal.ofReal P₃ :=
    enorm_conv_l1_l2_vol_bound L A_CD B_CD C₃ hCCD.le (qSeq_nonneg _ _ _ _) hX2_nn (by
      rw [qSeq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity)
        (h1l1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun u ↦ by
          split_ifs with h
          · exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
          · positivity)]
      exact tsum_congr fun u ↦ by dsimp only [A_CD, lpTailCoeff]; split_ifs <;> simp)
      (boxVol_mul_tsum_sq_enorm_eq _) (boxVol_mul_tsum_sq_enorm_eq _)
  have hA_nn : 0 ≤ P₁ := by
    have := annulusNorm_nonneg L φ (fracLaplacianL2 L s hr₂ f₂) i; positivity
  have hB_nn : 0 ≤ P₂ := by
    have := maxLen_nonneg L; have := annulusNorm_nonneg L φ (fracLaplacianL2 L 2 hr₁ f₁) i
    positivity
  have hCD_nn : 0 ≤ P₃ := by have := qSeq_nonneg L φ f₁.coeff i; positivity
  have hreal_bd : P₁ + P₂ + P₃ ≤ C_tot * c i * X₁ * X₂ * N₃ := by
    have hG1 : G₁ ≤ X₁ := le_add_of_nonneg_right hM1_nn
    have hN1 : (maxLen L / Real.sqrt (boxVol L)) * N₁ ≤ X₁ := le_add_of_nonneg_left hG₁_nn
    have hA_le : P₁ ≤ C_A * X₁ * (Real.sqrt M_ov * X₂ * (Real.sqrt 3 * c i)) * N₃ := by
      dsimp only [P₁]; rw [ha_eq i]; have := ha'_nn i; gcongr
    have hB_le : P₂ ≤ C_B * Real.sqrt M_ov * (Real.sqrt 3 * c i) * X₁ * X₂ * N₃ := by
      dsimp only [P₂]; rw [hb_eq i, show C_B * (maxLen L / Real.sqrt (boxVol L)) *
          (Real.sqrt M_ov * N₁ * b' i) * X₂ * N₃ =
        C_B * Real.sqrt M_ov * b' i * ((maxLen L / Real.sqrt (boxVol L)) * N₁) * X₂ * N₃ by ring]
      have := hb'_nn i; gcongr
    have hCD_le : P₃ ≤ C_CD * (Real.sqrt 4 * X₁ * (Real.sqrt 3 * c i)) * X₂ * N₃ := by
      dsimp only [P₃]; rw [hq_eq i]; have := hq'_nn i; gcongr
    exact (add_le_add (add_le_add hA_le hB_le) hCD_le).trans_eq (by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; dsimp only [C_tot]; ring)
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn, ofReal_norm, lpBlockCommInner_def, eNorm_mul,
    enorm_ofReal_eq, abs_of_nonneg (boxVol_pos L).le]
  refine (mul_le_mul_of_nonneg_left (eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun p ↦
    lpComm_pointwise_bound φ hs0 ρ k hMG hLip hr₁ hr₂ hr₃0 hr₃ f₁ hf₂ hij hf₃ p))
    zero_le).trans ?_
  rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    _root_.mul_add, _root_.mul_add]
  refine (add_le_add (add_le_add hA_bd hB_bd) hCD_bd).trans ?_
  rw [← ENNReal.ofReal_add hA_nn hB_nn, ← ENNReal.ofReal_add (add_nonneg hA_nn hB_nn) hCD_nn]
  exact ENNReal.ofReal_le_ofReal hreal_bd

/-- Isotropic square-box specialization of `exists_norm_lpBlockCommInner_le` for
`L = fun _ : Fin 2 ↦ L₀` (`0 < L₀`), where `maxLen L / Real.sqrt (boxVol L) = 1`. -/
theorem exists_norm_lpBlockCommInner_le_const_box
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ρ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ {r₁ r₂ r₃ : ℝ} (hr₁ : 2 ≤ r₁) (hr₂ : s ≤ r₂)
      (hr₃0 : 0 ≤ r₃) (hr₃ : ρ ≤ r₃) (f₁ : PeriodicBoxSobolev (fun _ : Fin 2 ↦ L₀) r₁),
      (Summable fun u : Fin 2 → ℤ ↦ ‖freqVec (fun _ : Fin 2 ↦ L₀) u‖ * ‖f₁.coeff u‖) →
      ∀ {f₂ : PeriodicBoxSobolev (fun _ : Fin 2 ↦ L₀) r₂}, IsZeroMean f₂ →
        ∃ c : ℤ → ℝ, (∀ i, 0 ≤ c i) ∧ Summable (fun i ↦ c i ^ 2) ∧ (∑' i, c i ^ 2 ≤ 1) ∧
          ∀ (i j : ℤ), |i - j| ≤ (k : ℤ) → ∀ (f₃ : PeriodicBoxSobolev (fun _ : Fin 2 ↦ L₀) r₃),
            InDyadicAnnulus (fun _ : Fin 2 ↦ L₀) φ j f₃ →
            ‖lpBlockCommInner (fun _ : Fin 2 ↦ L₀) φ (s + ρ + 1) i
                (inclusion (by linarith) f₁) (inclusion (by linarith) f₂)
                (inclusion hr₃0 f₃)‖ ≤
              C * c i *
                ((∑' u : Fin 2 → ℤ, ‖freqVec (fun _ : Fin 2 ↦ L₀) u‖ * ‖f₁.coeff u‖) +
                  ‖fracLaplacianL2 (fun _ : Fin 2 ↦ L₀) 2 hr₁ f₁‖) *
                ‖fracLaplacianL2 (fun _ : Fin 2 ↦ L₀) s hr₂ f₂‖ *
                ‖fracLaplacianL2 (fun _ : Fin 2 ↦ L₀) ρ hr₃ f₃‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_lpBlockCommInner_le φ hs0 hs1 ρ k
  refine ⟨C, hC, fun {L₀} hL₀ {r₁ r₂ r₃} hr₁ hr₂ hr₃0 hr₃ f₁ h1l1 {f₂} hf₂ ↦ ?_⟩
  let L : Fin 2 → ℝ := fun _ ↦ L₀
  have hratio : maxLen L / Real.sqrt (boxVol L) = 1 := by
    have hmax : maxLen L = L₀ := inv_injective <| mul_left_cancel₀
      (by positivity : 2 * Real.pi ≠ 0) (by
        simpa only [minFreq_def, div_eq_mul_inv] using minFreq_eq_of_const hL₀ Nat.zero_lt_two)
    rw [hmax, boxVol_eq_prod (fun _ ↦ hL₀), Fin.prod_univ_two, ← sq, Real.sqrt_sq hL₀.le,
      div_self hL₀.ne']
  obtain ⟨c, hc0, hcsum, hctsum, hci⟩ := hbd hr₁ hr₂ hr₃0 hr₃ f₁ h1l1 hf₂
  exact ⟨c, hc0, hcsum, hctsum, fun i j hij f₃ hf₃ ↦ by
    have hci' := hci i j hij f₃ hf₃; rwa [hratio, one_mul] at hci'⟩

end LPCommBounds

end PeriodicBox
