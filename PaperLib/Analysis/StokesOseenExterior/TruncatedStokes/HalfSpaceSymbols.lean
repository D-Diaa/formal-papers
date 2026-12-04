module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceOperator
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.MultiplierKernel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half-Space Stokes Resolvent Fourier Symbols

$2\pi$-rescaled tangential Fourier symbols `blTau`, `blA`, `blB`, `blM` for the Shibata–Shimizu
half-space Stokes resolvent boundary-layer representation, uniform-in-$\lambda$ order-$2$ Mihlin
estimates on $\mathbb{R}^2 \setminus \{0\}$, and the three fundamental uniform-in-$\lambda$
`IsHardyMihlinSymbol` kernel bounds ($A e^{-A(x+y)}$, $B e^{-B(x+y)}$, and $A^2 M(x) e^{-Ay}$).
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

/-! ### Section 1: Order-$2$ 2D Mihlin Multipliers and Closure with `IsHardyMihlinSymbol` -/

section Order2Mihlin

/-- Uniform order-$2$ Mihlin regularity on $\mathbb{R}^2 \setminus \{0\}$. -/
@[expose] def IsOrder2MihlinEuclid2 (a : Euc2 → ℂ) (C : ℝ≥0) : Prop :=
  ContDiffOn ℝ ∞ a {0}ᶜ ∧
  ∀ k ≤ 2, ∀ ξ' : Euc2, ξ' ≠ 0 → ‖iteratedFDeriv ℝ k a ξ'‖ ≤ (C : ℝ) / ‖ξ'‖ ^ k

private lemma contDiff_cexp : ContDiff ℝ ∞ Complex.exp :=
  (Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ

private lemma norm_iteratedFDeriv_two_eq (f : Euc2 → ℂ) (ξ' : Euc2) :
    ‖iteratedFDeriv ℝ 2 f ξ'‖ = ‖fderiv ℝ (fderiv ℝ f) ξ'‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

private lemma norm_iteratedFDeriv_mul_le_compl_zero_sym {f g : Euc2 → ℂ} {ξ' : Euc2}
    (hξ' : ξ' ≠ 0) (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hg : ContDiffOn ℝ ∞ g {0}ᶜ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x ↦ f x * g x) ξ'‖ ≤ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f ξ'‖ * ‖iteratedFDeriv ℝ (k - i) g ξ'‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg isOpen_compl_singleton.uniqueDiffOn
    (Set.mem_compl_singleton_iff.mpr hξ') (n := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k isOpen_compl_singleton hξ'] at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton hξ',
      iteratedFDerivWithin_of_isOpen (k - i) isOpen_compl_singleton hξ'])

private lemma sum_choose_le_four_sym {k : ℕ} (hk : k ≤ 2) {c : ℝ} (hc : 0 ≤ c) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c ≤ 4 * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have h2k : ((2 ^ k : ℕ) : ℝ) ≤ 4 := by interval_cases k <;> norm_num
  exact mul_le_mul_of_nonneg_right h2k hc

private lemma mihlin_two_mul_sym {f g : Euc2 → ℂ} {ξ' : Euc2} (hξ' : ξ' ≠ 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ ∞ f {0}ᶜ) (hg : ContDiffOn ℝ ∞ g {0}ᶜ)
    (hfA : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f ξ'‖ ≤ A / ‖ξ'‖ ^ k)
    (hgB : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g ξ'‖ ≤ B / ‖ξ'‖ ^ k) :
    ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun x ↦ f x * g x) ξ'‖ ≤ (4 * A * B) / ‖ξ'‖ ^ k :=
  fun k hk ↦ by
    refine (norm_iteratedFDeriv_mul_le_compl_zero_sym hξ' hf hg k).trans <|
      (Finset.sum_le_sum (g := fun i ↦ (k.choose i : ℝ) * (A * B / ‖ξ'‖ ^ k)) fun i hi ↦ ?_).trans
        ((sum_choose_le_four_sym hk (by positivity)).trans_eq (by ring))
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc _ ≤ (k.choose i : ℝ) * (A / ‖ξ'‖ ^ i) * (B / ‖ξ'‖ ^ (k - i)) := by
          gcongr; exacts [hfA i (hik.trans hk), hgB (k - i) ((Nat.sub_le k i).trans hk)]
      _ = _ := by rw [mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hik]

lemma isOrder2MihlinEuclid2_const (c : ℂ) :
    IsOrder2MihlinEuclid2 (fun _ : Euc2 ↦ c) ‖c‖₊ := by
  refine ⟨contDiffOn_const, fun k _ ξ' _ ↦ ?_⟩
  rcases k with _ | k'
  · simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
    positivity

lemma IsOrder2MihlinEuclid2.add {a b : Euc2 → ℂ} {C₁ C₂ : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C₁) (hb : IsOrder2MihlinEuclid2 b C₂) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ a ξ' + b ξ') (C₁ + C₂) := by
  refine ⟨ha.1.add hb.1, fun k hk ξ' hξ' ↦ ?_⟩
  have hca : ContDiffAt ℝ k a ξ' :=
    (ha.1.contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
  have hcb : ContDiffAt ℝ k b ξ' :=
    (hb.1.contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
  have hadd : iteratedFDeriv ℝ k (fun ξ ↦ a ξ + b ξ) ξ' =
      iteratedFDeriv ℝ k a ξ' + iteratedFDeriv ℝ k b ξ' := iteratedFDeriv_add_apply hca hcb
  rw [hadd]
  refine (norm_add_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ k a ξ'‖ + ‖iteratedFDeriv ℝ k b ξ'‖
      ≤ (C₁ : ℝ) / ‖ξ'‖ ^ k + (C₂ : ℝ) / ‖ξ'‖ ^ k :=
        add_le_add (ha.2 k hk ξ' hξ') (hb.2 k hk ξ' hξ')
    _ = ((C₁ + C₂ : ℝ≥0) : ℝ) / ‖ξ'‖ ^ k := by push_cast; ring

lemma IsOrder2MihlinEuclid2.smul (c : ℂ) {a : Euc2 → ℂ} {C : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ c * a ξ') (‖c‖₊ * C) := by
  refine ⟨contDiffOn_const.mul ha.1, fun k hk ξ' hξ' ↦ ?_⟩
  have hca : ContDiffAt ℝ k a ξ' :=
    (ha.1.contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
  have hsm : iteratedFDeriv ℝ k (fun ξ ↦ c * a ξ) ξ' = c • iteratedFDeriv ℝ k a ξ' := by
    change iteratedFDeriv ℝ k (c • a) ξ' = c • iteratedFDeriv ℝ k a ξ'
    exact iteratedFDeriv_const_smul_apply (f := a) (a := c) hca
  rw [hsm, norm_smul]
  calc ‖c‖ * ‖iteratedFDeriv ℝ k a ξ'‖
      ≤ ‖c‖ * ((C : ℝ) / ‖ξ'‖ ^ k) :=
        mul_le_mul_of_nonneg_left (ha.2 k hk ξ' hξ') (norm_nonneg c)
    _ = ((‖c‖₊ * C : ℝ≥0) : ℝ) / ‖ξ'‖ ^ k := by
        simp only [NNReal.coe_mul, coe_nnNorm]; ring

lemma IsOrder2MihlinEuclid2.neg {a : Euc2 → ℂ} {C : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C) : IsOrder2MihlinEuclid2 (fun ξ' ↦ -a ξ') C := by
  have h := ha.smul (-1 : ℂ)
  have heq : (fun ξ' ↦ (-1 : ℂ) * a ξ') = (fun ξ' ↦ -a ξ') := funext fun _ ↦ by ring
  simpa [heq] using h

lemma IsOrder2MihlinEuclid2.sub {a b : Euc2 → ℂ} {C₁ C₂ : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C₁) (hb : IsOrder2MihlinEuclid2 b C₂) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ a ξ' - b ξ') (C₁ + C₂) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

lemma IsOrder2MihlinEuclid2.mul {a b : Euc2 → ℂ} {C₁ C₂ : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C₁) (hb : IsOrder2MihlinEuclid2 b C₂) :
    IsOrder2MihlinEuclid2 (fun ξ' ↦ a ξ' * b ξ') (4 * C₁ * C₂) := by
  refine ⟨ha.1.mul hb.1, fun k hk ξ' hξ' ↦ ?_⟩
  have h := mihlin_two_mul_sym hξ' C₁.coe_nonneg C₂.coe_nonneg ha.1 hb.1
    (fun j hj ↦ ha.2 j hj ξ' hξ') (fun j hj ↦ hb.2 j hj ξ' hξ') k hk
  exact h.trans_eq (by simp only [NNReal.coe_mul, NNReal.coe_ofNat])

lemma IsOrder2MihlinEuclid2.congr {a b : Euc2 → ℂ} {C : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C) (heq : ∀ ξ' : Euc2, ξ' ≠ 0 → a ξ' = b ξ') :
    IsOrder2MihlinEuclid2 b C := by
  refine ⟨ha.1.congr fun ξ' hξ' ↦ (heq ξ' hξ').symm, fun k hk ξ' hξ' ↦ ?_⟩
  have hev : b =ᶠ[𝓝 ξ'] a :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hξ') fun ζ hζ ↦ (heq ζ hζ).symm
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  exact ha.2 k hk ξ' hξ'

lemma IsOrder2MihlinEuclid2.mono {a : Euc2 → ℂ} {C₁ C₂ : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C₁) (hC : C₁ ≤ C₂) : IsOrder2MihlinEuclid2 a C₂ :=
  ⟨ha.1, fun k hk ξ' hξ' ↦ (ha.2 k hk ξ' hξ').trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hC) (by positivity))⟩

/-- Multiplying an `IsHardyMihlinSymbol` on the left by an order-$2$ 2D Mihlin multiplier preserves
`IsHardyMihlinSymbol` with multiplicative constant `4 * C * A`. -/
lemma IsHardyMihlinSymbol.mul_left_mihlin {a : Euc2 → ℂ} {C : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) :
    IsHardyMihlinSymbol (fun x y ξ' ↦ a ξ' * m x y ξ') (4 * C * A) := by
  refine ⟨fun x hx y hy ↦ ha.1.mul (hm.1 x hx y hy), fun x hx y hy k hk ξ' hξ' ↦ ?_, ?_⟩
  · have hxy : 0 < x + y := add_pos hx hy
    have h := mihlin_two_mul_sym hξ' C.coe_nonneg (div_nonneg A.coe_nonneg hxy.le)
      ha.1 (hm.1 x hx y hy) (fun j hj ↦ ha.2 j hj ξ' hξ')
      (fun j hj ↦ hm.2.1 x hx y hy j hj ξ' hξ') k hk
    exact h.trans_eq (by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring)
  · have ha_c : ContinuousOn (fun p : (ℝ × ℝ) × Euc2 ↦ a p.2)
        ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ×ˢ ({0}ᶜ : Set Euc2)) :=
      ha.1.continuousOn.comp continuousOn_snd (fun _ hp ↦ hp.2)
    exact ha_c.mul hm.2.2

/-- Multiplying an `IsHardyMihlinSymbol` on the right by an order-$2$ 2D Mihlin multiplier preserves
`IsHardyMihlinSymbol`. -/
lemma IsHardyMihlinSymbol.mul_right_mihlin {a : Euc2 → ℂ} {C : ℝ≥0}
    (ha : IsOrder2MihlinEuclid2 a C) {m : ℝ → ℝ → Euc2 → ℂ} {A : ℝ≥0}
    (hm : IsHardyMihlinSymbol m A) :
    IsHardyMihlinSymbol (fun x y ξ' ↦ m x y ξ' * a ξ') (4 * C * A) :=
  (hm.mul_left_mihlin ha).congr fun _ _ _ _ _ _ ↦ mul_comm _ _

end Order2Mihlin

/-! ### Section 2: $2\pi$-Rescaled Stokes Symbols and Algebraic Identities -/

section RescaledSymbols

/-- Tangential Fourier derivative multiplier $\tau_k(\xi') = 2\pi i \xi'_k$ ($k \in \{0, 1\}$). -/
@[expose] def blTau (k : Fin 2) (ξ' : Euc2) : ℂ := 2 * Real.pi * Complex.I * (ξ' k : ℂ)

/-- Tangential Fourier wave-number modulus $A(\xi') = 2\pi \|\xi'\|$. -/
@[expose] def blA (ξ' : Euc2) : ℂ := ((2 * Real.pi * ‖ξ'‖ : ℝ) : ℂ)

/-- Rescaled resolvent parameter $\tilde\lambda = \lambda / (4\pi^2)$ matching `stokesMu`. -/
@[expose] def blLam (lam : ℂ) : ℂ := lam / ((4 * Real.pi ^ 2 : ℝ) : ℂ)

/-- Principal square root $\sqrt{\lambda} = \exp(\frac{1}{2}\log \lambda)$ on
$\{\mathrm{Re}\,\lambda > 0\}$. -/
@[expose] def blSqrt (lam : ℂ) : ℂ := Complex.exp (Complex.log lam / 2)

/-- Rescaled Stokes square root $B(\lambda, \xi') = 2\pi \mu(\lambda/(4\pi^2), \xi')$, satisfying
$B^2 = A^2 + \lambda$. -/
@[expose] def blB (lam : ℂ) (ξ' : Euc2) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * stokesMu (blLam lam) ξ'

/-- Half-space Stokes difference quotient $M(x, \lambda, \xi') = (e^{-Bx} - e^{-Ax}) / (B - A)$. -/
@[expose] def blM (x : ℝ) (lam : ℂ) (ξ' : Euc2) : ℂ :=
  (Complex.exp (-(x : ℂ) * blB lam ξ') - Complex.exp (-(x : ℂ) * blA ξ')) /
    (blB lam ξ' - blA ξ')

lemma blTau_apply (k : Fin 2) (ξ' : Euc2) :
    blTau k ξ' = 2 * Real.pi * Complex.I * (ξ' k : ℂ) := rfl

lemma blA_apply (ξ' : Euc2) : blA ξ' = ((2 * Real.pi * ‖ξ'‖ : ℝ) : ℂ) := rfl

lemma blLam_apply (lam : ℂ) : blLam lam = lam / ((4 * Real.pi ^ 2 : ℝ) : ℂ) := rfl

lemma blSqrt_apply (lam : ℂ) : blSqrt lam = Complex.exp (Complex.log lam / 2) := rfl

lemma blB_apply (lam : ℂ) (ξ' : Euc2) :
    blB lam ξ' = ((2 * Real.pi : ℝ) : ℂ) * stokesMu (blLam lam) ξ' := rfl

lemma blM_apply (x : ℝ) (lam : ℂ) (ξ' : Euc2) :
    blM x lam ξ' =
      (Complex.exp (-(x : ℂ) * blB lam ξ') - Complex.exp (-(x : ℂ) * blA ξ')) /
        (blB lam ξ' - blA ξ') := rfl

lemma re_blLam_pos {lam : ℂ} (hlam : 0 < lam.re) : 0 < (blLam lam).re := by
  dsimp only [blLam]
  rw [Complex.div_ofReal_re]
  exact div_pos hlam (by positivity)

lemma blSqrt_sq {lam : ℂ} (hlam : 0 < lam.re) : blSqrt lam ^ 2 = lam := by
  have hlam0 : lam ≠ 0 := fun h ↦ by simp [h] at hlam
  rw [blSqrt, ← Complex.exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (Complex.log lam / 2) = Complex.log lam by push_cast; ring,
    Complex.exp_log hlam0]

lemma blSqrt_ne_zero (lam : ℂ) : blSqrt lam ≠ 0 := Complex.exp_ne_zero _

lemma norm_blSqrt {lam : ℂ} (hlam : 0 < lam.re) : ‖blSqrt lam‖ = Real.sqrt ‖lam‖ := by
  have hsq : ‖blSqrt lam‖ ^ 2 = ‖lam‖ := by rw [← norm_pow, blSqrt_sq hlam]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma blTau_sq_sum (ξ' : Euc2) :
    blTau 0 ξ' ^ 2 + blTau 1 ξ' ^ 2 = -(blA ξ' ^ 2) := by
  have hnorm_sq : ‖ξ'‖ ^ 2 = (ξ' 0) ^ 2 + (ξ' 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  dsimp only [blTau, blA]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcast : ((‖ξ'‖ ^ 2 : ℝ) : ℂ) = ((ξ' 0 : ℂ) ^ 2 + (ξ' 1 : ℂ) ^ 2) := by
    rw [hnorm_sq]; push_cast; ring
  calc (2 * ↑Real.pi * Complex.I * ↑(ξ' 0)) ^ 2 + (2 * ↑Real.pi * Complex.I * ↑(ξ' 1)) ^ 2
      = (2 * ↑Real.pi) ^ 2 * Complex.I ^ 2 * ((ξ' 0 : ℂ) ^ 2 + (ξ' 1 : ℂ) ^ 2) := by ring
    _ = -((2 * ↑Real.pi) ^ 2 * ((‖ξ'‖ ^ 2 : ℝ) : ℂ)) := by rw [hI2, hcast]; ring
    _ = -((↑(2 * Real.pi * ‖ξ'‖) : ℂ) ^ 2) := by push_cast; ring

@[simp]
lemma blB_sq {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    blB lam ξ' ^ 2 = blA ξ' ^ 2 + lam := by
  dsimp only [blB, blA]
  rw [mul_pow, stokesMu_sq (re_blLam_pos hlam)]
  dsimp only [blLam]
  have hpi : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 4 * Real.pi ^ 2 by positivity).ne'
  push_cast
  field_simp [hpi]
  ring

lemma re_blB_pos {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) : 0 < (blB lam ξ').re := by
  dsimp only [blB]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (by positivity) (re_stokesMu_pos (re_blLam_pos hlam) ξ')

lemma blA_lt_re_blB {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    2 * Real.pi * ‖ξ'‖ < (blB lam ξ').re := by
  dsimp only [blB]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_lt_mul_of_pos_left (norm_lt_re_stokesMu (re_blLam_pos hlam) ξ') (by positivity)

lemma blA_ne_zero {ξ' : Euc2} (hξ' : ξ' ≠ 0) : blA ξ' ≠ 0 := by
  dsimp only [blA]
  exact_mod_cast (mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (norm_pos_iff.mpr hξ')).ne'

lemma blB_ne_zero {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) : blB lam ξ' ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [Complex.zero_re] at this
  linarith [re_blB_pos hlam ξ']

lemma blB_sub_blA_ne_zero {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    blB lam ξ' - blA ξ' ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [Complex.sub_re, blA, Complex.ofReal_re, Complex.zero_re] at this
  linarith [blA_lt_re_blB hlam ξ']

lemma blB_add_blA_ne_zero {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) :
    blB lam ξ' + blA ξ' ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [Complex.add_re, blA, Complex.ofReal_re, Complex.zero_re] at this
  linarith [re_blB_pos hlam ξ', show (0 : ℝ) ≤ 2 * Real.pi * ‖ξ'‖ by positivity]

@[simp]
lemma blM_zero (lam : ℂ) (ξ' : Euc2) : blM 0 lam ξ' = 0 := by
  simp [blM]

lemma blB_sub_blA_mul_blM {lam : ℂ} (hlam : 0 < lam.re) (x : ℝ) (ξ' : Euc2) :
    (blB lam ξ' - blA ξ') * blM x lam ξ' =
      Complex.exp (-(x : ℂ) * blB lam ξ') - Complex.exp (-(x : ℂ) * blA ξ') := by
  dsimp only [blM]
  exact mul_div_cancel₀ _ (blB_sub_blA_ne_zero hlam ξ')

lemma lam_mul_blM {lam : ℂ} (hlam : 0 < lam.re) (x : ℝ) (ξ' : Euc2) :
    lam * blM x lam ξ' = (blB lam ξ' + blA ξ') *
      (Complex.exp (-(x : ℂ) * blB lam ξ') - Complex.exp (-(x : ℂ) * blA ξ')) := by
  calc lam * blM x lam ξ'
      = (blB lam ξ' + blA ξ') * ((blB lam ξ' - blA ξ') * blM x lam ξ') := by
        linear_combination -(blM x lam ξ') * blB_sq hlam ξ'
    _ = (blB lam ξ' + blA ξ') *
          (Complex.exp (-(x : ℂ) * blB lam ξ') - Complex.exp (-(x : ℂ) * blA ξ')) := by
        rw [blB_sub_blA_mul_blM hlam x ξ']

lemma blB_mul_blM {lam : ℂ} (hlam : 0 < lam.re) (x : ℝ) (ξ' : Euc2) :
    blB lam ξ' * blM x lam ξ' =
      (Complex.exp (-(x : ℂ) * blB lam ξ') - Complex.exp (-(x : ℂ) * blA ξ')) +
        blA ξ' * blM x lam ξ' := by
  linear_combination blB_sub_blA_mul_blM hlam x ξ'

lemma hasDerivAt_exp_neg_mul_const (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * c)) (-c * Complex.exp (-(x : ℂ) * c)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) * c) (-c) x := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := x)).neg).mul_const c
    simpa using this
  have h2 := h1.cexp
  simpa [mul_comm] using h2

lemma hasDerivAt_blM {lam : ℂ} (hlam : 0 < lam.re) (ξ' : Euc2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ blM t lam ξ')
      (-blA ξ' * blM x lam ξ' - Complex.exp (-(x : ℂ) * blB lam ξ')) x := by
  have hnum := (hasDerivAt_exp_neg_mul_const (blB lam ξ') x).sub
    (hasDerivAt_exp_neg_mul_const (blA ξ') x)
  have hdiv := hnum.div_const (blB lam ξ' - blA ξ')
  refine hdiv.congr_deriv ?_
  have hne := blB_sub_blA_ne_zero hlam ξ'
  dsimp only [blM]
  field_simp [hne]
  ring

lemma blM_eq_neg_integral {lam : ℂ} (hlam : 0 < lam.re) (x : ℝ) (ξ' : Euc2) :
    blM x lam ξ' = -(∫ t in (0 : ℝ)..x,
      Complex.exp (-((x - t : ℝ) : ℂ) * blA ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')) := by
  have hne : blB lam ξ' - blA ξ' ≠ 0 := blB_sub_blA_ne_zero hlam ξ'
  let F : ℝ → ℂ := fun t ↦
    -(Complex.exp (-((x - t : ℝ) : ℂ) * blA ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')) /
      (blB lam ξ' - blA ξ')
  have hF : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt F
      (Complex.exp (-((x - t : ℝ) : ℂ) * blA ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -((x - s : ℝ) : ℂ) * blA ξ') (blA ξ') t := by
      have hs : HasDerivAt (fun s : ℝ ↦ ((x - s : ℝ) : ℂ)) (-1 : ℂ) t := by
        simpa using ((hasDerivAt_id' t).const_sub x).ofReal_comp
      have hneg := (hs.neg).mul_const (blA ξ')
      simpa using hneg
    have h2 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * blB lam ξ') (-blB lam ξ') t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).neg).mul_const (blB lam ξ')
      simpa using this
    have hprod := (h1.cexp).mul (h2.cexp)
    have hdiv := (hprod.neg).div_const (blB lam ξ' - blA ξ')
    refine hdiv.congr_deriv ?_
    field_simp [hne]
    ring
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (-((x - t : ℝ) : ℂ) * blA ξ') * Complex.exp (-(t : ℂ) * blB lam ξ')) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 x)]
  dsimp only [F, blM]
  simp only [sub_self, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    sub_zero, mul_one]
  ring

end RescaledSymbols

/-! ### Section 3: Uniform-in-$\lambda$ Order-$2$ 2D Mihlin Bounds -/

section UniformOrder2Mihlin

private lemma two_pi_complex_ne_zero : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'

private lemma nnnorm_I_eq_one : ‖Complex.I‖₊ = 1 := by
  ext; simp

/-- Uniform order-$2$ Mihlin bound for $\tau_k(\xi') / A(\xi') = i \xi'_k / \|\xi'\|$. -/
theorem exists_mihlin_blTau_div_blA :
    ∃ C : ℝ≥0, ∀ k : Fin 2, IsOrder2MihlinEuclid2 (fun ξ' ↦ blTau k ξ' / blA ξ') C := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_riesz_euclid2
  refine ⟨A₀, fun k ↦ ?_⟩
  have hriesz : IsOrder2MihlinEuclid2 (fun ξ' : Euc2 ↦ (ξ' k : ℂ) / (‖ξ'‖ : ℂ)) A₀ :=
    ⟨(hA₀ k).1, (hA₀ k).2⟩
  have hsm : IsOrder2MihlinEuclid2
      (fun ξ' : Euc2 ↦ Complex.I * ((ξ' k : ℂ) / (‖ξ'‖ : ℂ))) A₀ := by
    simpa [nnnorm_I_eq_one] using hriesz.smul Complex.I
  refine hsm.congr fun ξ' hξ' ↦ ?_
  dsimp only [blTau, blA]
  have hpi := two_pi_complex_ne_zero
  have hn : (‖ξ'‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hξ').ne'
  push_cast
  field_simp [hpi, hn]

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bound for $A(\xi') / B(\lambda, \xi')$. -/
theorem exists_mihlin_blA_div_blB :
    ∃ C : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
      IsOrder2MihlinEuclid2 (fun ξ' ↦ blA ξ' / blB lam ξ') C := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_norm_div_stokesMu_euclid2
  refine ⟨A₀, fun lam hlam ↦ ?_⟩
  have h1 : IsOrder2MihlinEuclid2 (fun ξ' ↦ (‖ξ'‖ : ℂ) / stokesMu (blLam lam) ξ') A₀ :=
    ⟨(hA₀ (blLam lam) (re_blLam_pos hlam)).1, (hA₀ (blLam lam) (re_blLam_pos hlam)).2⟩
  refine h1.congr fun ξ' _ ↦ ?_
  dsimp only [blA, blB]
  have hpi := two_pi_complex_ne_zero
  have hμ : stokesMu (blLam lam) ξ' ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [re_stokesMu_pos (re_blLam_pos hlam) ξ']
  push_cast
  field_simp [hpi, hμ]

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bound for $\tau_k(\xi') / B(\lambda, \xi')$. -/
theorem exists_mihlin_blTau_div_blB :
    ∃ C : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → ∀ k : Fin 2,
      IsOrder2MihlinEuclid2 (fun ξ' ↦ blTau k ξ' / blB lam ξ') C := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_coord_div_stokesMu_euclid2
  refine ⟨A₀, fun lam hlam k ↦ ?_⟩
  have h1 : IsOrder2MihlinEuclid2 (fun ξ' ↦ (ξ' k : ℂ) / stokesMu (blLam lam) ξ') A₀ :=
    ⟨(hA₀ (blLam lam) (re_blLam_pos hlam) k).1.contDiffOn,
      (hA₀ (blLam lam) (re_blLam_pos hlam) k).2⟩
  have hsm : IsOrder2MihlinEuclid2
      (fun ξ' ↦ Complex.I * ((ξ' k : ℂ) / stokesMu (blLam lam) ξ')) A₀ := by
    simpa [nnnorm_I_eq_one] using h1.smul Complex.I
  refine hsm.congr fun ξ' _ ↦ ?_
  dsimp only [blTau, blB]
  have hpi := two_pi_complex_ne_zero
  have hμ : stokesMu (blLam lam) ξ' ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [re_stokesMu_pos (re_blLam_pos hlam) ξ']
  push_cast
  field_simp [hpi, hμ]

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bound for $(B + A) / B = 1 + A / B$. -/
theorem exists_mihlin_blB_add_blA_div_blB :
    ∃ C : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
      IsOrder2MihlinEuclid2 (fun ξ' ↦ (blB lam ξ' + blA ξ') / blB lam ξ') C := by
  obtain ⟨C₀, hC₀⟩ := exists_mihlin_blA_div_blB
  refine ⟨1 + C₀, fun lam hlam ↦ ?_⟩
  have h1 : IsOrder2MihlinEuclid2 (fun _ : Euc2 ↦ (1 : ℂ)) 1 := by
    simpa using isOrder2MihlinEuclid2_const (1 : ℂ)
  refine (h1.add (hC₀ lam hlam)).congr fun ξ' _ ↦ ?_
  have hB0 := blB_ne_zero hlam ξ'
  field_simp [hB0]

private lemma norm_stokesMu_lower_bounds {μ : ℂ} (hμ : 0 < μ.re) (ξ' : Euc2) :
    ‖ξ'‖ ≤ ‖stokesMu μ ξ'‖ ∧ ‖μ‖ ≤ ‖stokesMu μ ξ'‖ ^ 2 := by
  have hsq : ‖stokesMu μ ξ'‖ ^ 2 = ‖((‖ξ'‖ ^ 2 : ℝ) : ℂ) + μ‖ := by
    rw [← norm_pow, stokesMu_sq hμ]
  have hsq2 : ‖ξ'‖ ^ 4 + ‖μ‖ ^ 2 ≤ (‖stokesMu μ ξ'‖ ^ 2) ^ 2 := by
    rw [hsq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    nlinarith [sq_nonneg ‖ξ'‖]
  have h1 : ‖ξ'‖ ^ 2 ≤ ‖stokesMu μ ξ'‖ ^ 2 := by
    nlinarith [sq_nonneg ‖ξ'‖, sq_nonneg ‖stokesMu μ ξ'‖, sq_nonneg ‖μ‖]
  exact ⟨by nlinarith [norm_nonneg ξ', norm_nonneg (stokesMu μ ξ')],
    by nlinarith [norm_nonneg μ, sq_nonneg ‖stokesMu μ ξ'‖, sq_nonneg ‖ξ'‖]⟩

private lemma hasFDerivAt_stokesMu {μ : ℂ} (hμ : 0 < μ.re) (ξ' : Euc2) :
    HasFDerivAt (stokesMu μ)
      ((stokesMu μ ξ')⁻¹ • (Complex.ofRealCLM.comp (innerSL ℝ ξ'))) ξ' := by
  have hdiff : DifferentiableAt ℝ (stokesMu μ) ξ' :=
    (contDiff_stokesMu hμ).differentiable (by simp) ξ'
  have hsq_deriv1 : HasFDerivAt (fun y : Euc2 ↦ stokesMu μ y ^ 2)
      ((2 * stokesMu μ ξ') • fderiv ℝ (stokesMu μ) ξ') ξ' := by
    have h1 := hdiff.hasFDerivAt.pow 2
    simpa [pow_one, mul_smul] using h1
  have hsq_eq : (fun y : Euc2 ↦ stokesMu μ y ^ 2) = fun y ↦ ((‖y‖ ^ 2 : ℝ) : ℂ) + μ :=
    funext (stokesMu_sq hμ)
  have hnsq : HasFDerivAt (fun y : Euc2 ↦ ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ ξ') ξ' :=
    (hasStrictFDerivAt_norm_sq ξ').hasFDerivAt
  have hsq_deriv2 : HasFDerivAt (fun y : Euc2 ↦ ((‖y‖ ^ 2 : ℝ) : ℂ) + μ)
      ((2 : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ ξ'))) ξ' := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp ξ' hnsq).add_const μ
    refine h1.congr_fderiv ?_
    ext v
    simp [two_smul]
  rw [hsq_eq] at hsq_deriv1
  have huniq := hsq_deriv1.unique hsq_deriv2
  have hne : stokesMu μ ξ' ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [re_stokesMu_pos hμ ξ']
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  ext v
  have hv := congrArg (fun L : Euc2 →L[ℝ] ℂ ↦ L v) huniq
  simp only [smul_apply, smul_eq_mul, comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply] at hv ⊢
  have h2ne : (2 : ℂ) * stokesMu μ ξ' ≠ 0 := mul_ne_zero (by norm_num) hne
  apply mul_left_cancel₀ h2ne
  calc (2 * stokesMu μ ξ') * fderiv ℝ (stokesMu μ) ξ' v
      = 2 * (⟪ξ', v⟫_ℝ : ℂ) := hv
    _ = (2 * stokesMu μ ξ') * ((stokesMu μ ξ')⁻¹ * (⟪ξ', v⟫_ℝ : ℂ)) := by
        field_simp [hne]

/-- Uniform-in-$\lambda$ order-$2$ Mihlin bound for $\sqrt{\lambda} / B(\lambda, \xi')$. -/
theorem exists_mihlin_sqrtLam_div_blB :
    ∃ C : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
      IsOrder2MihlinEuclid2 (fun ξ' ↦ blSqrt lam / blB lam ξ') C := by
  refine ⟨4, fun lam hlam ↦ ?_⟩
  set μ : ℂ := blLam lam
  have hμ : 0 < μ.re := re_blLam_pos hlam
  set c : ℂ := blSqrt lam / ((2 * Real.pi : ℝ) : ℂ)
  have hc_norm : ‖c‖ = Real.sqrt ‖μ‖ := by
    dsimp only [c, μ, blLam]
    rw [norm_div, norm_blSqrt hlam, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2),
      Real.sqrt_div (norm_nonneg lam),
      show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  let f : Euc2 → ℂ := fun ξ' ↦ c * (stokesMu μ ξ')⁻¹
  have hf_eq : ∀ ξ' : Euc2, f ξ' = blSqrt lam / blB lam ξ' := fun ξ' ↦ by
    dsimp only [f, c, blB, μ]
    have hpi := two_pi_complex_ne_zero
    have hμ0 : stokesMu (blLam lam) ξ' ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [re_stokesMu_pos hμ ξ']
    field_simp [hpi, hμ0]
  have hμ_ne : ∀ ξ' : Euc2, stokesMu μ ξ' ≠ 0 := fun ξ' h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [re_stokesMu_pos hμ ξ']
  have hf_sm : ContDiff ℝ ∞ f :=
    contDiff_const.mul ((contDiff_stokesMu hμ).inv hμ_ne)
  let I : Euc2 →L[ℝ] (Euc2 →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ Euc2 ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ)
  have hI_apply : ∀ ξ' v : Euc2, I ξ' v = (⟪ξ', v⟫_ℝ : ℂ) := fun _ _ ↦ rfl
  have hI_norm_le : ‖I‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun ξ' ↦ ?_
    rw [one_mul]
    refine opNorm_le_bound _ (norm_nonneg ξ') fun v ↦ ?_
    rw [hI_apply, Complex.norm_real, Real.norm_eq_abs]
    exact abs_real_inner_le_norm ξ' v
  have hI_vec_norm : ∀ ξ' : Euc2, ‖I ξ'‖ ≤ ‖ξ'‖ := fun ξ' ↦
    (le_opNorm I ξ').trans (by nlinarith [norm_nonneg ξ'])
  have hf1 : ∀ ξ' : Euc2, HasFDerivAt f ((-c / stokesMu μ ξ' ^ 3) • I ξ') ξ' := fun ξ' ↦ by
    have hinv : HasFDerivAt (fun y : Euc2 ↦ (stokesMu μ y)⁻¹)
        (-(stokesMu μ ξ' ^ 2)⁻¹ • ((stokesMu μ ξ')⁻¹ • I ξ')) ξ' := by
      have h := ((hasDerivAt_inv (hμ_ne ξ')).hasFDerivAt.restrictScalars ℝ).comp ξ'
        (hasFDerivAt_stokesMu hμ ξ')
      refine h.congr_fderiv ?_
      ext v
      simp only [comp_apply, coe_restrictScalars', toSpanSingleton_apply, smul_apply,
        smul_eq_mul, hI_apply, innerSL_apply_apply, Complex.ofRealCLM_apply]
      ring
    have hmul := hinv.const_mul c
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, hI_apply]
    have hne := hμ_ne ξ'
    field_simp [hne]
  have hf_fderiv : fderiv ℝ f = fun ξ' ↦ (-c / stokesMu μ ξ' ^ 3) • I ξ' :=
    funext fun ξ' ↦ (hf1 ξ').fderiv
  have hf2 : ∀ ξ' : Euc2, HasFDerivAt (fderiv ℝ f)
      (((-c / stokesMu μ ξ' ^ 3) • I) +
        ((3 * c / stokesMu μ ξ' ^ 5) • I ξ').smulRight (I ξ')) ξ' := fun ξ' ↦ by
    rw [hf_fderiv]
    have hpow3 : HasFDerivAt (fun y : Euc2 ↦ stokesMu μ y ^ 3)
        ((3 * stokesMu μ ξ' ^ 2) • ((stokesMu μ ξ')⁻¹ • I ξ')) ξ' := by
      have h := (hasFDerivAt_stokesMu hμ ξ').pow 3
      refine h.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, comp_apply, innerSL_apply_apply,
        Complex.ofRealCLM_apply, hI_apply]
      ring
    have hcoeff : HasFDerivAt (fun y : Euc2 ↦ -c / stokesMu μ y ^ 3)
        ((3 * c / stokesMu μ ξ' ^ 5) • I ξ') ξ' := by
      have hinv :=
        ((hasDerivAt_inv (pow_ne_zero 3 (hμ_ne ξ'))).hasFDerivAt.restrictScalars ℝ).comp
          ξ' hpow3
      have hcm := hinv.const_mul (-c)
      dsimp only [Function.comp_apply] at hcm
      have heq : (fun y : Euc2 ↦ -c * (stokesMu μ y ^ 3)⁻¹) =
          (fun y : Euc2 ↦ -c / stokesMu μ y ^ 3) := funext fun _ ↦ by ring
      rw [heq] at hcm
      refine hcm.congr_fderiv ?_
      ext v
      simp only [comp_apply, coe_restrictScalars', toSpanSingleton_apply, smul_apply,
        smul_eq_mul, hI_apply]
      have hne := hμ_ne ξ'
      field_simp [hne]
    exact hcoeff.smul I.hasFDerivAt
  refine (IsOrder2MihlinEuclid2.congr (a := f) ⟨hf_sm.contDiffOn, fun k hk ξ' hξ' ↦ ?_⟩
    fun ξ' _ ↦ hf_eq ξ')
  have hr : 0 < ‖ξ'‖ := norm_pos_iff.mpr hξ'
  obtain ⟨hξ_le, hμ_le⟩ := norm_stokesMu_lower_bounds hμ ξ'
  have hst_pos : 0 < ‖stokesMu μ ξ'‖ := hr.trans_le hξ_le
  have hc_le : ‖c‖ ≤ ‖stokesMu μ ξ'‖ := by
    rw [hc_norm]
    have hsq : Real.sqrt ‖μ‖ ^ 2 ≤ ‖stokesMu μ ξ'‖ ^ 2 := by
      rw [Real.sq_sqrt (norm_nonneg μ)]; exact hμ_le
    nlinarith [Real.sqrt_nonneg ‖μ‖, norm_nonneg (stokesMu μ ξ')]
  interval_cases k
  · rw [pow_zero, div_one, norm_iteratedFDeriv_zero]
    dsimp only [f]
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact ((div_le_one hst_pos).mpr hc_le).trans (by norm_num)
  · rw [pow_one, norm_iteratedFDeriv_one, hf_fderiv]
    rw [norm_smul, norm_div, norm_neg, norm_pow]
    calc (‖c‖ / ‖stokesMu μ ξ'‖ ^ 3) * ‖I ξ'‖
        ≤ (‖c‖ / ‖stokesMu μ ξ'‖ ^ 3) * ‖ξ'‖ :=
          mul_le_mul_of_nonneg_left (hI_vec_norm ξ') (by positivity)
      _ = (‖c‖ / ‖stokesMu μ ξ'‖) * (‖ξ'‖ / ‖stokesMu μ ξ'‖) * (1 / ‖stokesMu μ ξ'‖) := by ring
      _ ≤ 1 * 1 * (1 / ‖ξ'‖) := by
          gcongr
          · exact (div_le_one hst_pos).mpr hc_le
          · exact (div_le_one hst_pos).mpr hξ_le
      _ ≤ (4 : ℝ) / ‖ξ'‖ := by rw [one_mul, one_mul]; gcongr; norm_num
  · rw [norm_iteratedFDeriv_two_eq, (hf2 ξ').fderiv]
    refine (norm_add_le _ _).trans ?_
    have hterm1 : ‖((3 * c / stokesMu μ ξ' ^ 5) • I ξ').smulRight (I ξ')‖ ≤ 3 / ‖ξ'‖ ^ 2 := by
      have hsr : ‖((3 * c / stokesMu μ ξ' ^ 5) • I ξ').smulRight (I ξ')‖ ≤
          ‖(3 * c / stokesMu μ ξ' ^ 5) • I ξ'‖ * ‖I ξ'‖ := by
        refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖((3 * c / stokesMu μ ξ' ^ 5) • I ξ') v‖ * ‖I ξ'‖
            ≤ (‖(3 * c / stokesMu μ ξ' ^ 5) • I ξ'‖ * ‖v‖) * ‖I ξ'‖ :=
              mul_le_mul_of_nonneg_right (le_opNorm _ v) (norm_nonneg _)
          _ = ‖(3 * c / stokesMu μ ξ' ^ 5) • I ξ'‖ * ‖I ξ'‖ * ‖v‖ := by ring
      refine hsr.trans ?_
      rw [norm_smul, norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
      calc (3 * ‖c‖ / ‖stokesMu μ ξ'‖ ^ 5) * ‖I ξ'‖ * ‖I ξ'‖
          ≤ (3 * ‖c‖ / ‖stokesMu μ ξ'‖ ^ 5) * ‖ξ'‖ * ‖ξ'‖ := by
            gcongr; exacts [hI_vec_norm ξ', hI_vec_norm ξ']
        _ = 3 * (‖c‖ / ‖stokesMu μ ξ'‖) * (‖ξ'‖ / ‖stokesMu μ ξ'‖) ^ 2 *
              (1 / ‖stokesMu μ ξ'‖ ^ 2) := by ring
        _ ≤ 3 * 1 * 1 ^ 2 * (1 / ‖ξ'‖ ^ 2) := by
            gcongr
            · exact (div_le_one hst_pos).mpr hc_le
            · exact (div_le_one hst_pos).mpr hξ_le
        _ = 3 / ‖ξ'‖ ^ 2 := by ring
    have hterm2 : ‖(-c / stokesMu μ ξ' ^ 3) • I‖ ≤ 1 / ‖ξ'‖ ^ 2 := by
      rw [norm_smul, norm_div, norm_neg, norm_pow]
      calc (‖c‖ / ‖stokesMu μ ξ'‖ ^ 3) * ‖I‖
          ≤ (‖c‖ / ‖stokesMu μ ξ'‖ ^ 3) * 1 :=
            mul_le_mul_of_nonneg_left hI_norm_le (by positivity)
        _ = (‖c‖ / ‖stokesMu μ ξ'‖) * (1 / ‖stokesMu μ ξ'‖ ^ 2) := by ring
        _ ≤ 1 * (1 / ‖ξ'‖ ^ 2) := by
            gcongr
            exact (div_le_one hst_pos).mpr hc_le
        _ = 1 / ‖ξ'‖ ^ 2 := by ring
    calc _ ≤ 1 / ‖ξ'‖ ^ 2 + 3 / ‖ξ'‖ ^ 2 := add_le_add hterm2 hterm1
      _ = ((4 : ℝ≥0) : ℝ) / ‖ξ'‖ ^ 2 := by push_cast; ring

end UniformOrder2Mihlin

/-! ### Section 4: The Three Fundamental `IsHardyMihlinSymbol` Kernels -/

section FundamentalHardyKernels

/-- Fundamental Hardy–Mihlin kernel 1: $A(\xi') e^{-(x+y) A(\xi')}$. -/
theorem exists_hardyMihlin_blA_exp_neg_blA :
    ∃ A₀ : ℝ≥0, IsHardyMihlinSymbol
      (fun x y ξ' ↦ blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ')) A₀ := by
  obtain ⟨Cₑ, hCₑ⟩ := exists_mihlin_exp_neg_norm_euclid2
  let K : ℝ := 32 * (12 : ℝ) ^ (1 : ℕ) * ((((1 : ℕ).factorial + (1 + 3).factorial : ℕ) : ℝ)) * Cₑ
  have hK0 : 0 ≤ K := by positivity
  refine ⟨⟨K, hK0⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    set t : ℝ := 2 * Real.pi * (x + y)
    have ht : 0 < t := mul_pos (by positivity) (add_pos hx hy)
    have hpow := mihlin_pow_mul_of_exp_mihlin ht Cₑ.coe_nonneg 1 (hCₑ ht).1 (hCₑ ht).2
    have hsm : ContDiffOn ℝ ∞
        (fun ξ' : Euc2 ↦ (((x + y : ℝ) : ℂ)⁻¹) *
          (((t * ‖ξ'‖ : ℝ) : ℂ) ^ 1 * Complex.exp (-(t : ℂ) * (‖ξ'‖ : ℂ)))) {0}ᶜ :=
      contDiffOn_const.mul hpow.1
    refine hsm.congr fun ξ' _ ↦ ?_
    have hxy0 : (x : ℂ) + (y : ℂ) ≠ 0 := by exact_mod_cast (add_pos hx hy).ne'
    dsimp only [blA, t]
    push_cast
    have hexp : -(2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ))) * (‖ξ'‖ : ℂ) =
        -((x : ℂ) + (y : ℂ)) * (2 * (Real.pi : ℂ) * (‖ξ'‖ : ℂ)) := by ring
    rw [hexp, pow_one]
    field_simp [hxy0]
  · intro x hx y hy k hk ξ' hξ'
    set t : ℝ := 2 * Real.pi * (x + y)
    have ht : 0 < t := mul_pos (by positivity) (add_pos hx hy)
    have hxy : 0 < x + y := add_pos hx hy
    have hxy0 : (x : ℂ) + (y : ℂ) ≠ 0 := by exact_mod_cast hxy.ne'
    have hpow := mihlin_pow_mul_of_exp_mihlin ht Cₑ.coe_nonneg 1 (hCₑ ht).1 (hCₑ ht).2
    let g : Euc2 → ℂ := fun ζ ↦
      ((t * ‖ζ‖ : ℝ) : ℂ) ^ 1 * Complex.exp (-(t : ℂ) * (‖ζ‖ : ℂ))
    have hfeq : (fun ζ : Euc2 ↦ blA ζ * Complex.exp (-((x + y : ℝ) : ℂ) * blA ζ)) =
        (((x + y : ℝ) : ℂ)⁻¹) • g := funext fun ζ ↦ by
      dsimp only [g, blA, t, Pi.smul_apply]
      rw [smul_eq_mul]
      push_cast
      have hexp : -(2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ))) * (‖ζ‖ : ℂ) =
          -((x : ℂ) + (y : ℂ)) * (2 * (Real.pi : ℂ) * (‖ζ‖ : ℂ)) := by ring
      rw [hexp, pow_one]
      field_simp [hxy0]
    dsimp only
    rw [hfeq]
    have hcg : ContDiffAt ℝ k g ξ' :=
      (hpow.1.contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply (f := g) (a := ((x + y : ℝ) : ℂ)⁻¹) hcg,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxy.le]
    calc (x + y)⁻¹ * ‖iteratedFDeriv ℝ k g ξ'‖
        ≤ (x + y)⁻¹ * (K / ‖ξ'‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hpow.2 k hk ξ' hξ') (by positivity)
      _ = ((⟨K, hK0⟩ : ℝ≥0) : ℝ) / (x + y) / ‖ξ'‖ ^ k := by ring
  · have hA_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ blA p.2) := by
      dsimp only [blA]
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_norm.comp continuous_snd))
    have hexp_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦
        Complex.exp (-((p.1.1 + p.1.2 : ℝ) : ℂ) * blA p.2)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst))).neg).mul
            hA_c)
    exact (hA_c.mul hexp_c).continuousOn

/-- Fundamental Hardy–Mihlin kernel 2: $B(\lambda, \xi') e^{-(x+y) B(\lambda, \xi')}$, uniform in
$\lambda$ ($\mathrm{Re}\,\lambda > 0$). -/
theorem exists_hardyMihlin_blB_exp_neg_blB :
    ∃ A₀ : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
      IsHardyMihlinSymbol
        (fun x y ξ' ↦ blB lam ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) A₀ := by
  obtain ⟨A₀, hA₀⟩ := exists_mihlin_stokesMu_mul_exp_neg_stokesMu_euclid2
  refine ⟨A₀, fun lam hlam ↦ ?_⟩
  have hμ := re_blLam_pos hlam
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy k hk ξ' hξ' ↦ ?_, ?_⟩
  · have hB_cd : ContDiff ℝ ∞ (blB lam) := contDiff_const.mul (contDiff_stokesMu hμ)
    exact (hB_cd.mul (contDiff_cexp.comp (contDiff_const.mul hB_cd))).contDiffOn
  · set t : ℝ := 2 * Real.pi * (x + y)
    have hxy : 0 < x + y := add_pos hx hy
    have ht : 0 < t := mul_pos (by positivity) hxy
    have hxy0 : (x : ℂ) + (y : ℂ) ≠ 0 := by exact_mod_cast hxy.ne'
    have hbd := hA₀ ht hμ
    let g : Euc2 → ℂ := fun ζ ↦
      ((t : ℂ) * stokesMu (blLam lam) ζ) * Complex.exp (-(t : ℂ) * stokesMu (blLam lam) ζ)
    have hfeq : (fun ζ : Euc2 ↦ blB lam ζ * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ζ)) =
        (((x + y : ℝ) : ℂ)⁻¹) • g := funext fun ζ ↦ by
      dsimp only [g, blB, t, Pi.smul_apply]
      rw [smul_eq_mul]
      push_cast
      have hexp : -(2 * (Real.pi : ℂ) * ((x : ℂ) + (y : ℂ))) * stokesMu (blLam lam) ζ =
          -((x : ℂ) + (y : ℂ)) * (2 * (Real.pi : ℂ) * stokesMu (blLam lam) ζ) := by ring
      rw [hexp]
      field_simp [hxy0]
    dsimp only
    rw [hfeq]
    have hcg : ContDiffAt ℝ k g ξ' := (hbd.1.of_le (by exact_mod_cast le_top)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply (f := g) (a := ((x + y : ℝ) : ℂ)⁻¹) hcg,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxy.le]
    calc (x + y)⁻¹ * ‖iteratedFDeriv ℝ k g ξ'‖
        ≤ (x + y)⁻¹ * ((A₀ : ℝ) / ‖ξ'‖ ^ k) :=
          mul_le_mul_of_nonneg_left ((hbd.2.2 k hk ξ' hξ').1) (by positivity)
      _ = (A₀ : ℝ) / (x + y) / ‖ξ'‖ ^ k := by ring
  · have hB_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ blB lam p.2) :=
      continuous_const.mul ((contDiff_stokesMu hμ).continuous.comp continuous_snd)
    have hexp_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦
        Complex.exp (-((p.1.1 + p.1.2 : ℝ) : ℂ) * blB lam p.2)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst))).neg).mul
            hB_c)
    exact (hB_c.mul hexp_c).continuousOn

private lemma contDiffOn_blA : ContDiffOn ℝ ∞ blA ({0}ᶜ : Set Euc2) := by
  have hnorm : ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ ‖ξ'‖) ({0}ᶜ : Set Euc2) :=
    fun ξ' hξ' ↦ (contDiffAt_norm ℝ hξ').contDiffWithinAt
  have hmul : ContDiffOn ℝ ∞ (fun ξ' : Euc2 ↦ 2 * Real.pi * ‖ξ'‖) ({0}ᶜ : Set Euc2) :=
    contDiffOn_const.mul hnorm
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hmul

/-- Fundamental Hardy–Mihlin kernel 3: $A(\xi')^2 M(x, \lambda, \xi') e^{-y A(\xi')}$, uniform in
$\lambda$ ($\mathrm{Re}\,\lambda > 0$). -/
theorem exists_hardyMihlin_blA_sq_blM_exp_neg_blA :
    ∃ A₀ : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
      IsHardyMihlinSymbol
        (fun x y ξ' ↦ blA ξ' ^ 2 * blM x lam ξ' * Complex.exp (-(y : ℂ) * blA ξ')) A₀ := by
  obtain ⟨C₁, hC₁⟩ := exists_mihlin_exp_neg_norm_euclid2
  obtain ⟨C₂, hC₂⟩ := exists_mihlin_exp_neg_stokesMu_euclid2
  let K (a : ℕ) (C : ℝ≥0) : ℝ≥0 :=
    ⟨32 * (12 : ℝ) ^ a * (((a.factorial + (a + 3).factorial : ℕ) : ℝ)) * C, by positivity⟩
  let A₀ : ℝ≥0 :=
    4 * (K 2 C₁) * (K 0 C₂) + 2 * (4 * (K 1 C₁) * (K 1 C₂)) + 4 * (K 0 C₁) * (K 2 C₂)
  refine ⟨A₀, fun lam hlam ↦ ?_⟩
  have hμ := re_blLam_pos hlam
  have hB_cd : ContDiff ℝ ∞ (blB lam) := contDiff_const.mul (contDiff_stokesMu hμ)
  have hslice_mihlin : ∀ {x y t : ℝ}, 0 < x → 0 < y → 0 < t → t < x →
      IsOrder2MihlinEuclid2 (fun ξ' : Euc2 ↦
        ((x + y : ℝ) : ℂ) ^ 2 * blA ξ' ^ 2 *
          Complex.exp (-((x + y - t : ℝ) : ℂ) * blA ξ') *
          Complex.exp (-(t : ℂ) * blB lam ξ')) A₀ := by
    intro x y t hx hy ht htx
    set s₁ : ℝ := 2 * Real.pi * (x + y - t)
    set s₂ : ℝ := 2 * Real.pi * t
    have hs₁ : 0 < s₁ := mul_pos (by positivity) (by linarith)
    have hs₂ : 0 < s₂ := mul_pos (by positivity) ht
    have h1 := hC₁ hs₁
    have h2 := hC₂ hs₂ hμ
    have hp1 (a : ℕ) : IsOrder2MihlinEuclid2
        (fun ξ' : Euc2 ↦ ((s₁ * ‖ξ'‖ : ℝ) : ℂ) ^ a *
          Complex.exp (-(s₁ : ℂ) * (‖ξ'‖ : ℂ))) (K a C₁) := by
      have hm := mihlin_pow_mul_of_exp_mihlin hs₁ C₁.coe_nonneg a h1.1 h1.2
      exact ⟨hm.1, fun k hk ξ' hξ' ↦ hm.2 k hk ξ' hξ'⟩
    have hp2 (a : ℕ) : IsOrder2MihlinEuclid2
        (fun ξ' : Euc2 ↦ ((s₂ * ‖ξ'‖ : ℝ) : ℂ) ^ a *
          Complex.exp (-(s₂ : ℂ) * stokesMu (blLam lam) ξ')) (K a C₂) := by
      have hm := mihlin_pow_mul_of_exp_mihlin hs₂ C₂.coe_nonneg a h2.1.contDiffOn h2.2
      exact ⟨hm.1, fun k hk ξ' hξ' ↦ hm.2 k hk ξ' hξ'⟩
    have ht20 := (hp1 2).mul (hp2 0)
    have ht11 := ((hp1 1).mul (hp2 1)).smul (2 : ℂ)
    have ht02 := (hp1 0).mul (hp2 2)
    have hsum : IsOrder2MihlinEuclid2 (fun ξ' : Euc2 ↦
        (((s₁ * ‖ξ'‖ : ℝ) : ℂ) ^ 2 * Complex.exp (-(s₁ : ℂ) * (‖ξ'‖ : ℂ))) *
          (((s₂ * ‖ξ'‖ : ℝ) : ℂ) ^ 0 * Complex.exp (-(s₂ : ℂ) * stokesMu (blLam lam) ξ')) +
        (2 : ℂ) * ((((s₁ * ‖ξ'‖ : ℝ) : ℂ) ^ 1 * Complex.exp (-(s₁ : ℂ) * (‖ξ'‖ : ℂ))) *
          (((s₂ * ‖ξ'‖ : ℝ) : ℂ) ^ 1 * Complex.exp (-(s₂ : ℂ) * stokesMu (blLam lam) ξ'))) +
        (((s₁ * ‖ξ'‖ : ℝ) : ℂ) ^ 0 * Complex.exp (-(s₁ : ℂ) * (‖ξ'‖ : ℂ))) *
          (((s₂ * ‖ξ'‖ : ℝ) : ℂ) ^ 2 * Complex.exp (-(s₂ : ℂ) * stokesMu (blLam lam) ξ'))) A₀ := by
      have h := (ht20.add ht11).add ht02
      simpa only [A₀, Complex.nnNorm_ofNat] using h
    refine hsum.congr fun ξ' _ ↦ ?_
    dsimp only [s₁, s₂, blA, blB]
    have he1 : -((2 * Real.pi * (x + y - t) : ℝ) : ℂ) * (‖ξ'‖ : ℂ) =
        -((x + y - t : ℝ) : ℂ) * ((2 * Real.pi * ‖ξ'‖ : ℝ) : ℂ) := by push_cast; ring
    have he2 : -((2 * Real.pi * t : ℝ) : ℂ) * stokesMu (blLam lam) ξ' =
        -(t : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * stokesMu (blLam lam) ξ') := by push_cast; ring
    rw [he1, he2]
    push_cast
    ring
  have hM_cd : ∀ x : ℝ, ContDiffOn ℝ ∞ (fun ζ : Euc2 ↦ blM x lam ζ) ({0}ᶜ : Set Euc2) :=
    fun x ↦ by
      have hnum : ContDiffOn ℝ ∞ (fun ζ : Euc2 ↦
          Complex.exp (-(x : ℂ) * blB lam ζ) - Complex.exp (-(x : ℂ) * blA ζ))
          ({0}ᶜ : Set Euc2) :=
        (contDiff_cexp.comp (contDiff_const.mul hB_cd)).contDiffOn.sub
          (contDiff_cexp.comp_contDiffOn (contDiffOn_const.mul contDiffOn_blA))
      have hden : ContDiffOn ℝ ∞ (fun ζ : Euc2 ↦ (blB lam ζ - blA ζ)⁻¹) ({0}ᶜ : Set Euc2) :=
        (hB_cd.contDiffOn.sub contDiffOn_blA).inv fun ζ _ ↦ blB_sub_blA_ne_zero hlam ζ
      exact (hnum.mul hden).congr fun ζ _ ↦ by dsimp only [blM]; rw [div_eq_mul_inv]
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy k hk ξ' hξ' ↦ ?_, ?_⟩
  · exact ((contDiffOn_blA.pow 2).mul (hM_cd x)).mul
      (contDiff_cexp.comp_contDiffOn (contDiffOn_const.mul contDiffOn_blA))
  · set hxy : ℝ := x + y
    have hxy_pos : 0 < hxy := add_pos hx hy
    let G : ℝ → Euc2 → ℂ := fun t ζ ↦
      ((hxy : ℝ) : ℂ) ^ 2 * blA ζ ^ 2 *
        Complex.exp (-((hxy - t : ℝ) : ℂ) * blA ζ) *
        Complex.exp (-(t : ℂ) * blB lam ζ)
    have htarget_eq : (fun ζ : Euc2 ↦
        blA ζ ^ 2 * blM x lam ζ * Complex.exp (-(y : ℂ) * blA ζ)) =
        (-((hxy : ℝ) : ℂ) ^ 2)⁻¹ • (fun ζ : Euc2 ↦ ∫ t in (0 : ℝ)..x, G t ζ) := funext fun ζ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, blM_eq_neg_integral hlam x ζ]
      have hpull : (∫ t in (0 : ℝ)..x, G t ζ) =
          (((hxy : ℝ) : ℂ) ^ 2 * blA ζ ^ 2 * Complex.exp (-(y : ℂ) * blA ζ)) *
            ∫ t in (0 : ℝ)..x,
              Complex.exp (-((x - t : ℝ) : ℂ) * blA ζ) * Complex.exp (-(t : ℂ) * blB lam ζ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [G, hxy]
        have hexp : Complex.exp (-(y : ℂ) * blA ζ) * Complex.exp (-((x - t : ℝ) : ℂ) * blA ζ) =
            Complex.exp (-((x + y - t : ℝ) : ℂ) * blA ζ) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc ((x + y : ℝ) : ℂ) ^ 2 * blA ζ ^ 2 *
                Complex.exp (-((x + y - t : ℝ) : ℂ) * blA ζ) * Complex.exp (-(t : ℂ) * blB lam ζ)
            = ((x + y : ℝ) : ℂ) ^ 2 * blA ζ ^ 2 *
                (Complex.exp (-(y : ℂ) * blA ζ) * Complex.exp (-((x - t : ℝ) : ℂ) * blA ζ)) *
                Complex.exp (-(t : ℂ) * blB lam ζ) := by rw [hexp]
          _ = _ := by ring
      rw [hpull]
      set J : ℂ := ∫ t in (0 : ℝ)..x,
        Complex.exp (-((x - t : ℝ) : ℂ) * blA ζ) * Complex.exp (-(t : ℂ) * blB lam ζ)
      have hne : ((hxy : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxy_pos.ne'
      field_simp [hne]
    have hG_cont : ContinuousOn (fun p : ℝ × Euc2 ↦ G p.1 p.2)
        (Icc (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) := by
      have hA_c : Continuous (fun p : ℝ × Euc2 ↦ blA p.2) := by
        dsimp only [blA]
        exact Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_norm.comp continuous_snd))
      have hB_c : Continuous (fun p : ℝ × Euc2 ↦ blB lam p.2) :=
        continuous_const.mul ((contDiff_stokesMu hμ).continuous.comp continuous_snd)
      have h1 : Continuous (fun p : ℝ × Euc2 ↦
          Complex.exp (-((hxy - p.1 : ℝ) : ℂ) * blA p.2)) :=
        Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).neg).mul hA_c)
      have h2 : Continuous (fun p : ℝ × Euc2 ↦ Complex.exp (-(p.1 : ℂ) * blB lam p.2)) :=
        Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp continuous_fst).neg).mul hB_c)
      exact (((continuous_const.mul (hA_c.pow 2)).mul h1).mul h2).continuousOn
    have hG_cd : ∀ t ∈ Ioo (0 : ℝ) x, ContDiffOn ℝ ∞ (G t) ({0}ᶜ : Set Euc2) :=
      fun t ht ↦ (hslice_mihlin hx hy ht.1 ht.2).1
    have hG_joint_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 ↦ G p.1 p.2)
        (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) := by
      have hA_p : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 ↦ blA p.2)
          (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
        contDiffOn_blA.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
      have hB_p : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 ↦ blB lam p.2)
          (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
        (hB_cd.comp contDiff_snd).contDiffOn
      have ht1 : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 ↦ -((hxy - p.1 : ℝ) : ℂ))
          (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).neg).contDiffOn
      have ht2 : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 ↦ -(p.1 : ℂ))
          (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).neg).contDiffOn
      exact (((contDiffOn_const.mul (hA_p.pow 2)).mul
        (contDiff_cexp.comp_contDiffOn (ht1.mul hA_p))).mul
        (contDiff_cexp.comp_contDiffOn (ht2.mul hB_p)))
    have hbd_int : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun ζ : Euc2 ↦ ∫ t in (0 : ℝ)..x, G t ζ) ξ'‖ ≤
        x * ((A₀ : ℝ) / ‖ξ'‖ ^ j) := by
      intro j hj
      have hball_bd : ∀ m ≤ 2, ∀ t ∈ Ioo (0 : ℝ) x, ∀ ζ ∈ Metric.ball ξ' (‖ξ'‖ / 2),
          ‖iteratedFDeriv ℝ m (G t) ζ‖ ≤ (A₀ : ℝ) / (‖ξ'‖ / 2) ^ m := by
        intro m hm t ht ζ hζ
        have hr : 0 < ‖ξ'‖ := norm_pos_iff.mpr hξ'
        have hζ_norm : ‖ξ'‖ / 2 ≤ ‖ζ‖ := by
          rw [Metric.mem_ball, dist_eq_norm] at hζ
          have htri := norm_sub_norm_le ξ' ζ
          rw [norm_sub_rev] at htri
          linarith
        have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) hζ_norm)
        refine ((hslice_mihlin hx hy ht.1 ht.2).2 m hm ζ hζ0).trans ?_
        exact div_le_div_of_nonneg_left A₀.coe_nonneg (pow_pos (half_pos hr) m)
          (pow_le_pow_left₀ (half_pos hr).le hζ_norm m)
      have hF1_cont : ContinuousOn (fun p : ℝ × Euc2 ↦ fderiv ℝ (G p.1) p.2)
          (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) := by
        have hopen : IsOpen (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
          isOpen_Ioo.prod isOpen_compl_singleton
        have hcd1 : ContinuousOn
            (fun p : ℝ × Euc2 ↦ fderiv ℝ (fun q : ℝ × Euc2 ↦ G q.1 q.2) p)
            (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
          (hG_joint_cd.fderiv_of_isOpen (m := ∞) hopen (by simp)).continuousOn
        have hcomp_c : ContinuousOn (fun p : ℝ × Euc2 ↦
            (fderiv ℝ (fun q : ℝ × Euc2 ↦ G q.1 q.2) p).comp
              (ContinuousLinearMap.inr ℝ ℝ Euc2))
            (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
          ((ContinuousLinearMap.compL ℝ Euc2 (ℝ × Euc2) ℂ).flip
            (ContinuousLinearMap.inr ℝ ℝ Euc2)).continuous.comp_continuousOn hcd1
        refine hcomp_c.congr fun p hp ↦ ?_
        have hdiff : DifferentiableAt ℝ (fun q : ℝ × Euc2 ↦ G q.1 q.2) p :=
          ((hG_joint_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp))
        have hinj : HasFDerivAt (fun ζ : Euc2 ↦ (p.1, ζ))
            (ContinuousLinearMap.inr ℝ ℝ Euc2) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        exact (hdiff.hasFDerivAt.comp p.2 hinj).fderiv
      have hF2_cont : ContinuousOn (fun p : ℝ × Euc2 ↦ fderiv ℝ (fderiv ℝ (G p.1)) p.2)
          (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) := by
        have hopen : IsOpen (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
          isOpen_Ioo.prod isOpen_compl_singleton
        have hcd1 : ContDiffOn ℝ ∞
            (fun p : ℝ × Euc2 ↦ fderiv ℝ (fun q : ℝ × Euc2 ↦ G q.1 q.2) p)
            (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
          hG_joint_cd.fderiv_of_isOpen (m := ∞) hopen (by simp)
        have hcd_slice : ContDiffOn ℝ ∞ (fun p : ℝ × Euc2 ↦ fderiv ℝ (G p.1) p.2)
            (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) := by
          have h1 := ((ContinuousLinearMap.compL ℝ Euc2 (ℝ × Euc2) ℂ).flip
            (ContinuousLinearMap.inr ℝ ℝ Euc2)).contDiff.comp_contDiffOn hcd1
          refine h1.congr fun p hp ↦ ?_
          have hdiff : DifferentiableAt ℝ (fun q : ℝ × Euc2 ↦ G q.1 q.2) p :=
            ((hG_joint_cd.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp))
          have hinj : HasFDerivAt (fun ζ : Euc2 ↦ (p.1, ζ))
              (ContinuousLinearMap.inr ℝ ℝ Euc2) p.2 :=
            (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
          exact (hdiff.hasFDerivAt.comp p.2 hinj).fderiv
        have hcd2 : ContinuousOn (fun p : ℝ × Euc2 ↦
            fderiv ℝ (fun q : ℝ × Euc2 ↦ fderiv ℝ (G q.1) q.2) p)
            (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
          (hcd_slice.fderiv_of_isOpen (m := ∞) hopen (by simp)).continuousOn
        have hcomp_c : ContinuousOn (fun p : ℝ × Euc2 ↦
            (fderiv ℝ (fun q : ℝ × Euc2 ↦ fderiv ℝ (G q.1) q.2) p).comp
              (ContinuousLinearMap.inr ℝ ℝ Euc2))
            (Ioo (0 : ℝ) x ×ˢ ({0}ᶜ : Set Euc2)) :=
          ((ContinuousLinearMap.compL ℝ Euc2 (ℝ × Euc2) (Euc2 →L[ℝ] ℂ)).flip
            (ContinuousLinearMap.inr ℝ ℝ Euc2)).continuous.comp_continuousOn hcd2
        refine hcomp_c.congr fun p hp ↦ ?_
        have hdiff : DifferentiableAt ℝ (fun q : ℝ × Euc2 ↦ fderiv ℝ (G q.1) q.2) p :=
          ((hcd_slice.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp))
        have hinj : HasFDerivAt (fun ζ : Euc2 ↦ (p.1, ζ))
            (ContinuousLinearMap.inr ℝ ℝ Euc2) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        exact (hdiff.hasFDerivAt.comp p.2 hinj).fderiv
      have hderiv1 : ∀ ζ ∈ Metric.ball ξ' (‖ξ'‖ / 2),
          HasFDerivAt (fun w : Euc2 ↦ ∫ t in (0 : ℝ)..x, G t w)
            (∫ t in (0 : ℝ)..x, fderiv ℝ (G t) ζ) ζ := by
        intro ζ hζ
        have hr : 0 < ‖ξ'‖ := norm_pos_iff.mpr hξ'
        have hζ_norm : ‖ξ'‖ / 2 < ‖ζ‖ := by
          rw [Metric.mem_ball, dist_eq_norm] at hζ
          have htri := norm_sub_norm_le ξ' ζ
          rw [norm_sub_rev] at htri
          linarith
        have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (lt_trans (half_pos hr) hζ_norm)
        set δ : ℝ := min (‖ξ'‖ / 2 - dist ζ ξ') (‖ζ‖ / 2)
        have hδ : 0 < δ := lt_min (by rw [Metric.mem_ball] at hζ; linarith)
          (half_pos (norm_pos_iff.mpr hζ0))
        have hsub : Metric.ball ζ δ ⊆ Metric.ball ξ' (‖ξ'‖ / 2) := fun w hw ↦ by
          rw [Metric.mem_ball] at hw ⊢
          calc dist w ξ' ≤ dist w ζ + dist ζ ξ' := dist_triangle w ζ ξ'
            _ < δ + dist ζ ξ' := by linarith
            _ ≤ (‖ξ'‖ / 2 - dist ζ ξ') + dist ζ ξ' := by gcongr; exact min_le_left _ _
            _ = ‖ξ'‖ / 2 := by ring
        have hball_ne : Metric.ball ζ δ ⊆ ({0}ᶜ : Set Euc2) := fun w hw h0 ↦ by
          rw [Metric.mem_ball, h0, dist_zero_left] at hw
          have := lt_of_lt_of_le hw (min_le_right _ _)
          linarith [norm_pos_iff.mpr hζ0]
        have hIoc_eq : ∀ w ∈ Metric.ball ζ δ,
            (∫ t in (0 : ℝ)..x, G t w) = ∫ t in Ioo (0 : ℝ) x, G t w := fun w _ ↦ by
          rw [intervalIntegral.integral_of_le hx.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        rw [intervalIntegral.integral_of_le hx.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hmeas_G : ∀ᶠ w in 𝓝 ζ,
            AEStronglyMeasurable (fun t : ℝ ↦ G t w) (volume.restrict (Ioo (0 : ℝ) x)) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds ζ hδ) fun w hw ↦
            ((hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun t ht ↦ ⟨ht, hball_ne hw⟩).mono Ioo_subset_Icc_self).aestronglyMeasurable
              measurableSet_Ioo
        have hint_G : Integrable (fun t : ℝ ↦ G t ζ) (volume.restrict (Ioo (0 : ℝ) x)) :=
          (hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun t ht ↦ ⟨ht, hζ0⟩).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hmeas_G' : AEStronglyMeasurable (fun t : ℝ ↦ fderiv ℝ (G t) ζ)
            (volume.restrict (Ioo (0 : ℝ) x)) :=
          (hF1_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun t ht ↦ ⟨ht, hζ0⟩).aestronglyMeasurable measurableSet_Ioo
        have hbd1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)),
            ∀ w ∈ Metric.ball ζ δ, ‖fderiv ℝ (G t) w‖ ≤ (A₀ : ℝ) / (‖ξ'‖ / 2) :=
          (ae_restrict_mem measurableSet_Ioo).mono fun t ht w hw ↦ by
            simpa only [norm_iteratedFDeriv_one, pow_one] using
              hball_bd 1 (by omega) t ht w (hsub hw)
        have hdiff1 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)),
            ∀ w ∈ Metric.ball ζ δ, HasFDerivAt (G t) (fderiv ℝ (G t) w) w :=
          (ae_restrict_mem measurableSet_Ioo).mono fun t ht w hw ↦
            (((hG_cd t ht).contDiffAt
              (isOpen_compl_singleton.mem_nhds (hball_ne hw))).differentiableAt
              (by simp)).hasFDerivAt
        exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds ζ hδ)
          hmeas_G hint_G hmeas_G' hbd1 (integrableOn_const (by simp))
          hdiff1).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.ball_mem_nhds ζ hδ) hIoc_eq)
      interval_cases j
      · rw [pow_zero, div_one, norm_iteratedFDeriv_zero]
        rw [intervalIntegral.integral_of_le hx.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hnorm : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)), ‖G t ξ'‖ ≤ (A₀ : ℝ) :=
          (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
            simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
              (hslice_mihlin hx hy ht.1 ht.2).2 0 (by omega) ξ' hξ'
        have hle := MeasureTheory.norm_integral_le_of_norm_le_const hnorm
        simpa [Real.volume_Ioo, ENNReal.toReal_ofReal hx.le, max_eq_left hx.le, mul_comm] using hle
      · rw [pow_one, norm_iteratedFDeriv_one,
          (hderiv1 ξ' (Metric.mem_ball_self (half_pos (norm_pos_iff.mpr hξ')))).fderiv]
        rw [intervalIntegral.integral_of_le hx.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hnorm : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)),
            ‖fderiv ℝ (G t) ξ'‖ ≤ (A₀ : ℝ) / ‖ξ'‖ :=
          (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
            simpa only [norm_iteratedFDeriv_one, pow_one] using
              (hslice_mihlin hx hy ht.1 ht.2).2 1 (by omega) ξ' hξ'
        have hle := MeasureTheory.norm_integral_le_of_norm_le_const hnorm
        simpa [Real.volume_Ioo, ENNReal.toReal_ofReal hx.le, max_eq_left hx.le, mul_comm] using hle
      · rw [norm_iteratedFDeriv_two_eq]
        have hr : 0 < ‖ξ'‖ / 2 := half_pos (norm_pos_iff.mpr hξ')
        have hball_ne : Metric.ball ξ' (‖ξ'‖ / 2) ⊆ ({0}ᶜ : Set Euc2) := fun w hw h0 ↦ by
          rw [Metric.mem_ball, h0, dist_zero_left] at hw; linarith
        have hfderiv_eq : fderiv ℝ (fun w : Euc2 ↦ ∫ t in (0 : ℝ)..x, G t w) =ᶠ[𝓝 ξ']
            fun w : Euc2 ↦ ∫ t in Ioo (0 : ℝ) x, fderiv ℝ (G t) w :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds ξ' hr) fun w hw ↦ by
            rw [(hderiv1 w hw).fderiv, intervalIntegral.integral_of_le hx.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hmeas_G1 : ∀ᶠ w in 𝓝 ξ',
            AEStronglyMeasurable (fun t : ℝ ↦ fderiv ℝ (G t) w) (volume.restrict (Ioo (0 : ℝ) x)) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds ξ' hr) fun w hw ↦
            (hF1_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun t ht ↦ ⟨ht, hball_ne hw⟩).aestronglyMeasurable measurableSet_Ioo
        have hint_G1 : Integrable (fun t : ℝ ↦ fderiv ℝ (G t) ξ')
            (volume.restrict (Ioo (0 : ℝ) x)) := by
          refine Integrable.mono' (integrableOn_const (C := (A₀ : ℝ) / ‖ξ'‖) (by simp))
            ((hF1_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun t ht ↦ ⟨ht, hξ'⟩).aestronglyMeasurable measurableSet_Ioo) ?_
          exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
            simpa only [norm_iteratedFDeriv_one, pow_one] using
              (hslice_mihlin hx hy ht.1 ht.2).2 1 (by omega) ξ' hξ'
        have hmeas_G2 : AEStronglyMeasurable (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ (G t)) ξ')
            (volume.restrict (Ioo (0 : ℝ) x)) :=
          (hF2_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun t ht ↦ ⟨ht, hξ'⟩).aestronglyMeasurable measurableSet_Ioo
        have hbd2 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)),
            ∀ w ∈ Metric.ball ξ' (‖ξ'‖ / 2),
              ‖fderiv ℝ (fderiv ℝ (G t)) w‖ ≤ (A₀ : ℝ) / (‖ξ'‖ / 2) ^ 2 :=
          (ae_restrict_mem measurableSet_Ioo).mono fun t ht w hw ↦ by
            have h := hball_bd 2 (by omega) t ht w hw
            rwa [norm_iteratedFDeriv_two_eq] at h
        have hdiff2 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)),
            ∀ w ∈ Metric.ball ξ' (‖ξ'‖ / 2),
              HasFDerivAt (fderiv ℝ (G t)) (fderiv ℝ (fderiv ℝ (G t)) w) w :=
          (ae_restrict_mem measurableSet_Ioo).mono fun t ht w hw ↦ by
            have hcd1 : ContDiffOn ℝ ∞ (fderiv ℝ (G t)) ({0}ᶜ : Set Euc2) :=
              (hG_cd t ht).fderiv_of_isOpen (m := ∞) isOpen_compl_singleton (by simp)
            exact ((hcd1.contDiffAt
              (isOpen_compl_singleton.mem_nhds (hball_ne hw))).differentiableAt
              (by simp)).hasFDerivAt
        have hderiv2 :=
          (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds ξ' hr)
            hmeas_G1 hint_G1 hmeas_G2 hbd2 (integrableOn_const (by simp))
            hdiff2).congr_of_eventuallyEq hfderiv_eq
        rw [hderiv2.fderiv]
        have hnorm : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) x)),
            ‖fderiv ℝ (fderiv ℝ (G t)) ξ'‖ ≤ (A₀ : ℝ) / ‖ξ'‖ ^ 2 :=
          (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
            have h := (hslice_mihlin hx hy ht.1 ht.2).2 2 (by omega) ξ' hξ'
            rwa [norm_iteratedFDeriv_two_eq] at h
        have hle := MeasureTheory.norm_integral_le_of_norm_le_const hnorm
        simpa [Real.volume_Ioo, ENNReal.toReal_ofReal hx.le, max_eq_left hx.le, mul_comm] using hle
    dsimp only
    rw [htarget_eq]
    have hcd_int : ContDiffAt ℝ k (fun ζ : Euc2 ↦ ∫ t in (0 : ℝ)..x, G t ζ) ξ' := by
      have hne : (-((hxy : ℝ) : ℂ) ^ 2) ≠ 0 :=
        neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast hxy_pos.ne'))
      have heq_f : (fun ζ : Euc2 ↦ ∫ t in (0 : ℝ)..x, G t ζ) =
          (-((hxy : ℝ) : ℂ) ^ 2) • (fun ζ : Euc2 ↦
            blA ζ ^ 2 * blM x lam ζ * Complex.exp (-(y : ℂ) * blA ζ)) := by
        rw [htarget_eq, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [heq_f]
      have hprod_cd : ContDiffOn ℝ ∞ (fun ζ : Euc2 ↦
          blA ζ ^ 2 * blM x lam ζ * Complex.exp (-(y : ℂ) * blA ζ)) ({0}ᶜ : Set Euc2) :=
        ((contDiffOn_blA.pow 2).mul (hM_cd x)).mul
          (contDiff_cexp.comp_contDiffOn (contDiffOn_const.mul contDiffOn_blA))
      exact ((hprod_cd.const_smul (-((hxy : ℝ) : ℂ) ^ 2)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply (f := fun ζ : Euc2 ↦ ∫ t in (0 : ℝ)..x, G t ζ)
      (a := (-((hxy : ℝ) : ℂ) ^ 2)⁻¹) hcd_int,
      norm_smul, norm_inv, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hxy_pos.le]
    calc (hxy ^ 2)⁻¹ * ‖iteratedFDeriv ℝ k (fun ζ : Euc2 ↦ ∫ t in (0 : ℝ)..x, G t ζ) ξ'‖
        ≤ (hxy ^ 2)⁻¹ * (x * ((A₀ : ℝ) / ‖ξ'‖ ^ k)) :=
          mul_le_mul_of_nonneg_left (hbd_int k hk) (by positivity)
      _ = (x / hxy) * (((A₀ : ℝ) / hxy) / ‖ξ'‖ ^ k) := by field_simp [hxy_pos.ne']
      _ ≤ 1 * (((A₀ : ℝ) / hxy) / ‖ξ'‖ ^ k) :=
          mul_le_mul_of_nonneg_right ((div_le_one hxy_pos).mpr (by dsimp only [hxy]; linarith))
            (by positivity)
      _ = (A₀ : ℝ) / (x + y) / ‖ξ'‖ ^ k := by rw [one_mul]
  · have hA_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ blA p.2) := by
      dsimp only [blA]
      exact Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_norm.comp continuous_snd))
    have hB_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ blB lam p.2) :=
      continuous_const.mul ((contDiff_stokesMu hμ).continuous.comp continuous_snd)
    have hM_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ blM p.1.1 lam p.2) := by
      dsimp only [blM]
      refine Continuous.div ?_ (hB_c.sub hA_c) (fun p ↦ blB_sub_blA_ne_zero hlam p.2)
      have hx_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ -(p.1.1 : ℂ)) :=
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).neg
      exact (Complex.continuous_exp.comp (hx_c.mul hB_c)).sub
        (Complex.continuous_exp.comp (hx_c.mul hA_c))
    have hy_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ -(p.1.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).neg
    exact (((hA_c.pow 2).mul hM_c).mul (Complex.continuous_exp.comp (hy_c.mul hA_c))).continuousOn

end FundamentalHardyKernels

/-! ### Section 5: Derived `IsHardyMihlinSymbol` Kernels Used by the Stokes Boundary Layer -/

section DerivedHardyKernels

private lemma hardyMihlin_mul_blB_exp {a : ℂ → Euc2 → ℂ} {C : ℝ≥0}
    (ha : ∀ (lam : ℂ), 0 < lam.re →
      IsOrder2MihlinEuclid2 (fun ξ' ↦ a lam ξ' / blB lam ξ') C) :
    ∃ A₀ : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → IsHardyMihlinSymbol
      (fun x y ξ' ↦ a lam ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) A₀ := by
  obtain ⟨A, hA⟩ := exists_hardyMihlin_blB_exp_neg_blB
  refine ⟨4 * C * A, fun lam hlam ↦
    ((hA lam hlam).mul_left_mihlin (ha lam hlam)).congr fun x _ y _ ξ' _ ↦ ?_⟩
  have hB0 := blB_ne_zero hlam ξ'
  field_simp [hB0]

lemma exists_hardyMihlin_blTau_exp_neg_blA :
    ∃ A₀ : ℝ≥0, ∀ k : Fin 2, IsHardyMihlinSymbol
      (fun x y ξ' ↦ blTau k ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ')) A₀ := by
  obtain ⟨C, hC⟩ := exists_mihlin_blTau_div_blA
  obtain ⟨A, hA⟩ := exists_hardyMihlin_blA_exp_neg_blA
  refine ⟨4 * C * A, fun k ↦ (hA.mul_left_mihlin (hC k)).congr fun x _ y _ ξ' hξ' ↦ ?_⟩
  have hA0 := blA_ne_zero hξ'
  field_simp [hA0]

lemma exists_hardyMihlin_blA_exp_neg_blB :
    ∃ A₀ : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → IsHardyMihlinSymbol
      (fun x y ξ' ↦ blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) A₀ := by
  obtain ⟨C, hC⟩ := exists_mihlin_blA_div_blB
  exact hardyMihlin_mul_blB_exp (a := fun _ ξ' ↦ blA ξ') hC

lemma exists_hardyMihlin_blTau_exp_neg_blB :
    ∃ A₀ : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → ∀ k : Fin 2, IsHardyMihlinSymbol
      (fun x y ξ' ↦ blTau k ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) A₀ := by
  obtain ⟨C, hC⟩ := exists_mihlin_blTau_div_blB
  obtain ⟨A, hA⟩ := exists_hardyMihlin_blB_exp_neg_blB
  refine ⟨4 * C * A, fun lam hlam k ↦
    ((hA lam hlam).mul_left_mihlin (hC lam hlam k)).congr fun x _ y _ ξ' _ ↦ ?_⟩
  have hB0 := blB_ne_zero hlam ξ'
  field_simp [hB0]

lemma exists_hardyMihlin_blSqrt_exp_neg_blB :
    ∃ A₀ : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → IsHardyMihlinSymbol
      (fun x y ξ' ↦ blSqrt lam * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) A₀ := by
  obtain ⟨C, hC⟩ := exists_mihlin_sqrtLam_div_blB
  exact hardyMihlin_mul_blB_exp (a := fun lam _ ↦ blSqrt lam) hC

lemma exists_hardyMihlin_blB_add_blA_exp_neg_blB :
    ∃ A₀ : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re → IsHardyMihlinSymbol
      (fun x y ξ' ↦
        (blB lam ξ' + blA ξ') * Complex.exp (-((x + y : ℝ) : ℂ) * blB lam ξ')) A₀ := by
  obtain ⟨C, hC⟩ := exists_mihlin_blB_add_blA_div_blB
  exact hardyMihlin_mul_blB_exp (a := fun lam ξ' ↦ blB lam ξ' + blA ξ') hC

/-- For fixed $\lambda$ with $\mathrm{Re}\,\lambda > 0$, $B(\lambda, \xi')^{-1}$ is an order-2
Mihlin multiplier on $\mathbb{R}^2$. -/
lemma exists_mihlin_inv_blB {lam : ℂ} (hlam : 0 < lam.re) :
    ∃ C : ℝ≥0, IsOrder2MihlinEuclid2 (fun ξ' ↦ (blB lam ξ')⁻¹) C := by
  obtain ⟨C, hC⟩ := exists_mihlin_sqrtLam_div_blB
  refine ⟨‖(blSqrt lam)⁻¹‖₊ * C, ((hC lam hlam).smul (blSqrt lam)⁻¹).congr fun ξ' _ ↦ ?_⟩
  have hs0 : blSqrt lam ≠ 0 := blSqrt_ne_zero lam
  field_simp [hs0]

/-- Mixed Hardy–Mihlin kernel: $A(\xi') e^{-x B(\lambda, \xi')} e^{-y A(\xi')}$, uniform in
$\lambda$ ($\mathrm{Re}\,\lambda > 0$). -/
theorem exists_hardyMihlin_blA_exp_neg_blB_exp_neg_blA :
    ∃ A₀ : ℝ≥0, ∀ (lam : ℂ), 0 < lam.re →
      IsHardyMihlinSymbol
        (fun x y ξ' ↦ blA ξ' * Complex.exp (-(x : ℂ) * blB lam ξ') *
          Complex.exp (-(y : ℂ) * blA ξ')) A₀ := by
  obtain ⟨C₁, hC₁⟩ := exists_mihlin_exp_neg_norm_euclid2
  obtain ⟨C₂, hC₂⟩ := exists_mihlin_exp_neg_stokesMu_euclid2
  let K (a : ℕ) (C : ℝ≥0) : ℝ≥0 :=
    ⟨32 * (12 : ℝ) ^ a * (((a.factorial + (a + 3).factorial : ℕ) : ℝ)) * C, by positivity⟩
  let A₀ : ℝ≥0 := 4 * (K 1 C₁) * (K 0 C₂) + 4 * (K 0 C₁) * (K 1 C₂)
  refine ⟨A₀, fun lam hlam ↦ ?_⟩
  have hμ := re_blLam_pos hlam
  have hB_cd : ContDiff ℝ ∞ (blB lam) := contDiff_const.mul (contDiff_stokesMu hμ)
  have hprod_mihlin : ∀ {x y : ℝ}, 0 < x → 0 < y →
      IsOrder2MihlinEuclid2 (fun ξ' : Euc2 ↦
        ((x + y : ℝ) : ℂ) * blA ξ' *
          Complex.exp (-(x : ℂ) * blB lam ξ') * Complex.exp (-(y : ℂ) * blA ξ')) A₀ := by
    intro x y hx hy
    set s₁ : ℝ := 2 * Real.pi * y
    set s₂ : ℝ := 2 * Real.pi * x
    have hs₁ : 0 < s₁ := mul_pos (by positivity) hy
    have hs₂ : 0 < s₂ := mul_pos (by positivity) hx
    have h1 := hC₁ hs₁
    have h2 := hC₂ hs₂ hμ
    have hp1 (a : ℕ) : IsOrder2MihlinEuclid2
        (fun ξ' : Euc2 ↦ ((s₁ * ‖ξ'‖ : ℝ) : ℂ) ^ a *
          Complex.exp (-(s₁ : ℂ) * (‖ξ'‖ : ℂ))) (K a C₁) := by
      have hm := mihlin_pow_mul_of_exp_mihlin hs₁ C₁.coe_nonneg a h1.1 h1.2
      exact ⟨hm.1, fun k hk ξ' hξ' ↦ hm.2 k hk ξ' hξ'⟩
    have hp2 (a : ℕ) : IsOrder2MihlinEuclid2
        (fun ξ' : Euc2 ↦ ((s₂ * ‖ξ'‖ : ℝ) : ℂ) ^ a *
          Complex.exp (-(s₂ : ℂ) * stokesMu (blLam lam) ξ')) (K a C₂) := by
      have hm := mihlin_pow_mul_of_exp_mihlin hs₂ C₂.coe_nonneg a h2.1.contDiffOn h2.2
      exact ⟨hm.1, fun k hk ξ' hξ' ↦ hm.2 k hk ξ' hξ'⟩
    refine (((hp1 1).mul (hp2 0)).add ((hp1 0).mul (hp2 1))).congr fun ξ' _ ↦ ?_
    dsimp only [s₁, s₂, blA, blB]
    have he1 : -((2 * Real.pi * y : ℝ) : ℂ) * (‖ξ'‖ : ℂ) =
        -(y : ℂ) * ((2 * Real.pi * ‖ξ'‖ : ℝ) : ℂ) := by push_cast; ring
    have he2 : -((2 * Real.pi * x : ℝ) : ℂ) * stokesMu (blLam lam) ξ' =
        -(x : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * stokesMu (blLam lam) ξ') := by push_cast; ring
    rw [he1, he2]; push_cast; ring
  refine ⟨fun x _ y _ ↦ ?_, fun x hx y hy k hk ξ' hξ' ↦ ?_, ?_⟩
  · exact (contDiffOn_blA.mul (contDiff_cexp.comp (contDiff_const.mul hB_cd)).contDiffOn).mul
      (contDiff_cexp.comp_contDiffOn (contDiffOn_const.mul contDiffOn_blA))
  · have hxy : 0 < x + y := add_pos hx hy
    have hxy0 : ((x + y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxy.ne'
    have hm := hprod_mihlin hx hy
    let g : Euc2 → ℂ := fun ζ ↦
      ((x + y : ℝ) : ℂ) * blA ζ *
        Complex.exp (-(x : ℂ) * blB lam ζ) * Complex.exp (-(y : ℂ) * blA ζ)
    have hfeq : (fun ζ : Euc2 ↦ blA ζ * Complex.exp (-(x : ℂ) * blB lam ζ) *
          Complex.exp (-(y : ℂ) * blA ζ)) = (((x + y : ℝ) : ℂ)⁻¹) • g := funext fun ζ ↦ by
      dsimp only [g, Pi.smul_apply]; rw [smul_eq_mul]; field_simp [hxy0]
    dsimp only; rw [hfeq]
    have hcg : ContDiffAt ℝ k g ξ' :=
      (hm.1.contDiffAt (isOpen_compl_singleton.mem_nhds hξ')).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply (f := g) (a := ((x + y : ℝ) : ℂ)⁻¹) hcg,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hxy.le]
    calc (x + y)⁻¹ * ‖iteratedFDeriv ℝ k g ξ'‖
        ≤ (x + y)⁻¹ * ((A₀ : ℝ) / ‖ξ'‖ ^ k) :=
          mul_le_mul_of_nonneg_left (hm.2 k hk ξ' hξ') (by positivity)
      _ = (A₀ : ℝ) / (x + y) / ‖ξ'‖ ^ k := by ring
  · have hA_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ blA p.2) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_norm.comp continuous_snd))
    have hB_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦ blB lam p.2) :=
      continuous_const.mul ((contDiff_stokesMu hμ).continuous.comp continuous_snd)
    have hexpB_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦
        Complex.exp (-(p.1.1 : ℂ) * blB lam p.2)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).neg).mul hB_c)
    have hexpA_c : Continuous (fun p : (ℝ × ℝ) × Euc2 ↦
        Complex.exp (-(p.1.2 : ℂ) * blA p.2)) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).neg).mul hA_c)
    exact ((hA_c.mul hexpB_c).mul hexpA_c).continuousOn

end DerivedHardyKernels

end TauCeti.PDE
