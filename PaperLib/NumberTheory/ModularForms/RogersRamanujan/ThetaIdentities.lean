module

public import PaperLib.NumberTheory.ModularForms.RogersRamanujan.ContinuedFraction
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

import PaperLib.Analysis.QCalculus.QGauss
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Ramanujan's Rogers--Ramanujan Theta Identities, Yi's Formula, and Modular Transformations

This module develops Ramanujan's theta-quotient identities and the modular transformation laws of
the Rogers--Ramanujan continued fraction on the disk and upper half-plane:

1. **Five-dissection of Jacobi's theta product (`QSeries`)**:
   Residue-class dissection modulo $5$ of Jacobi's triple product at fifth roots of unity over any
   complete normed field `𝕜` (`QSeries.qPochhammerInf_five_dissection`).
2. **Ramanujan's first theta identity (`QSeries`, `Real`, `ModularForm`)**:
   The identity $r^{-1} - 1 - r = (q^{1/5}; q^{1/5})_\infty / (q^{1/5} (q^5; q^5)_\infty)$ in
   complex, real, and Dedekind-eta upper-half-plane forms
   (`QSeries.inv_rogersRamanujan_sub_one_sub`, `Real.inv_rogersRamanujanCF_sub_one_sub`,
   `ModularForm.inv_rogersRamanujan_sub_one_sub`).
3. **Ramanujan's fifth-power theta identity and Yi's quadratic formula (`QSeries`, `Real`,
   `ModularForm`)**:
   The identity $(r^5)^{-1} - 11 - r^5 = (q; q)_\infty^6 / (q (q^5; q^5)_\infty^6)$ and its eta
   quotient form $(\eta(\tau) / \eta(5\tau))^6$, icosahedral nonvanishing
   `ModularForm.rogersRamanujan_pow_ten_add_eleven_ne_zero`, and Yi's positive-real quadratic
   evaluations `Real.rogersRamanujanCF_pow_five_eq_sqrt_sub` and
   `Real.rogersRamanujanCF_pow_five_exp_neg_two_pi_sqrt_div_five`.
4. **Modular transformations under $T$ and $S$ and $R(e^{-2\pi})$ (`ModularForm`, `Real`)**:
   The $T$-transformation $r(\tau + 1) = e^{2\pi i / 5} r(\tau)$, the $S$-transformation
   $r(-1 / \tau) = (1 - \varphi r(\tau)) / (\varphi + r(\tau))$ with $\varphi = (1 + \sqrt{5}) / 2$
   and nonvanishing denominator $\varphi + r(\tau) \ne 0$, and Ramanujan's evaluation
   $R(e^{-2\pi}) = \sqrt{(5 + \sqrt{5}) / 2} - (\sqrt{5} + 1) / 2$ at $\tau = i$.

## Main declarations

* `QSeries.qPochhammerInf_five_dissection`, `QSeries.inv_rogersRamanujan_sub_one_sub`,
  `QSeries.inv_rogersRamanujan_sub_one_sub_cexp`, `QSeries.inv_rogersRamanujan_pow_five_sub`,
  `QSeries.inv_rogersRamanujan_pow_five_sub_of_norm_lt_one`.
* `Real.inv_rogersRamanujanCF_sub_one_sub`, `Real.inv_rogersRamanujanCF_sub_one_sub_of_pos`,
  `Real.inv_rogersRamanujanCF_pow_five_sub`, `Real.rogersRamanujanCF_pow_five_eq_sqrt_sub`,
  `Real.rogersRamanujanCF_pow_five_exp_neg_two_pi_sqrt_div_five`,
  `Real.rogersRamanujanCF_exp_neg_two_pi`.
* `ModularForm.inv_rogersRamanujan_sub_one_sub_qPochhammerInf`,
  `ModularForm.inv_rogersRamanujan_sub_one_sub`,
  `ModularForm.inv_rogersRamanujan_pow_five_sub_qPochhammerInf`,
  `ModularForm.inv_rogersRamanujan_pow_five_sub`,
  `ModularForm.rogersRamanujan_pow_ten_add_eleven_ne_zero`,
  `ModularForm.rogersRamanujan_T_smul`, `ModularForm.rogersRamanujan_add_one`,
  `ModularForm.goldenRatio_add_rogersRamanujan_ne_zero`,
  `ModularForm.rogersRamanujan_S_smul`, `ModularForm.rogersRamanujan_neg_one_div`.
-/

@[expose] public section

private lemma norm_pow_lt_one_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma qPochhammerInf_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {r m : ℕ} (hr : 0 < r) (hm : 0 < m) : TauCeti.qPochhammerInf (q ^ r) (q ^ m) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one_pos hq hm)
    (norm_pow_lt_one_pos hq hr)

private lemma prod_one_sub_zeta_pow_mul {R : Type*} [CommRing R] {ζ : R}
    (hphi : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (x : R) :
    (∏ j ∈ Finset.range 5, (1 - ζ ^ j * x)) = 1 - x ^ 5 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one, one_mul]
  linear_combination (-x + ζ * x ^ 2 + ζ ^ 3 * x ^ 2 - ζ ^ 3 * x ^ 3 - ζ ^ 5 * x ^ 3 +
    ζ ^ 6 * x ^ 4 + x ^ 5 - ζ * x ^ 5 + ζ ^ 5 * x ^ 5 - ζ ^ 6 * x ^ 5) * hphi

private lemma five_dissection_quad_identity {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 5 = 1)
    (A B : R) :
    ((1 - ζ) * A + (ζ ^ 2 - ζ ^ 4) * B) * ((1 - ζ ^ 2) * A + (ζ ^ 4 - ζ ^ 3) * B) =
      (1 - ζ) * (1 - ζ ^ 2) * (A ^ 2 - A * B - B ^ 2) := by
  linear_combination ((ζ - 1) * A * B + (-1 + ζ + ζ ^ 2 - ζ ^ 3) * B ^ 2) * hζ

private lemma fifth_root_unity_props :
    let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 5)
    ζ ^ 5 = 1 ∧ ζ ≠ 1 ∧ ζ ≠ 0 ∧ 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  intro ζ
  have h5 : ζ ^ 5 = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]
    rw [show ((5 : ℕ) : ℂ) * (-2 * Real.pi * Complex.I / 5) = -(2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hne1 : ζ ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    have hrew : -2 * (Real.pi : ℂ) * Complex.I / 5 =
        ((-2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [ζ] at him
    rw [hrew, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_I_im, Complex.sin_ofReal_re, zero_add, Complex.one_im] at him
    have hsin : 0 < Real.sin (2 * Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show -2 * Real.pi / 5 = -(2 * Real.pi / 5) by ring, Real.sin_neg] at him
    linarith
  have hne0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hphi : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr hne1.symm) ?_
    rw [mul_zero, show (1 - ζ) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 1 - ζ ^ 5 by ring, h5, sub_self]
  exact ⟨h5, hne1, hne0, hphi⟩

private lemma tendsto_prod_range_five {α : Type*} [CommSemiring α] [TopologicalSpace α]
    [ContinuousMul α] {f : ℕ → ℕ → α} {g : ℕ → α}
    (hf : ∀ j : ℕ, Filter.Tendsto (f j) Filter.atTop (nhds (g j))) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range 5, f j N) Filter.atTop
      (nhds (∏ j ∈ Finset.range 5, g j)) := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  exact ((((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)).mul (hf 4)

/-! ### Part 1: Five-Dissection of Jacobi's Theta Product -/

namespace QSeries

section FiveDissection

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma zpow_five_mul_eq_one {ζ : 𝕜} (hζ : ζ ^ 5 = 1) (m : ℤ) : ζ ^ (5 * m) = 1 := by
  rw [zpow_mul, show ζ ^ (5 : ℤ) = ζ ^ (5 : ℕ) from zpow_natCast ζ 5, hζ, one_zpow]

omit [CompleteSpace 𝕜] in
private lemma neg_one_zpow_five_mul (m : ℤ) : (-1 : 𝕜) ^ (5 * m) = (-1 : 𝕜) ^ m := by
  rw [show (5 * m : ℤ) = 4 * m + m by ring, zpow_add₀ (by norm_num), zpow_mul,
    show (-1 : 𝕜) ^ (4 : ℤ) = 1 by norm_num, one_zpow, one_mul]

omit [CompleteSpace 𝕜] in
private lemma neg_one_zpow_inv (m : ℤ) : ((-1 : 𝕜) ^ m)⁻¹ = (-1 : 𝕜) ^ m :=
  (eq_inv_of_mul_eq_one_left (a := (-1 : 𝕜) ^ m) (b := (-1 : 𝕜) ^ m)
    (by rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]; norm_num)).symm

/-- **Five-dissection of Jacobi's theta product**: for $\lVert p \rVert < 1$ and $\zeta^5 = 1$ in
any complete normed field `𝕜`,
$$(1 - \zeta) (\zeta p; p)_\infty (\zeta^{-1} p; p)_\infty (p; p)_\infty
  = (p^{25}; p^{25})_\infty \Bigl((1 - \zeta) (p^{10}; p^{25})_\infty (p^{15}; p^{25})_\infty
      + (\zeta^2 - \zeta^{-1}) p (p^5; p^{25})_\infty (p^{20}; p^{25})_\infty\Bigr).$$ -/
theorem qPochhammerInf_five_dissection {p ζ : 𝕜} (hp : ‖p‖ < 1) (hζ : ζ ^ 5 = 1) :
    (1 - ζ) * TauCeti.qPochhammerInf (ζ * p) p * TauCeti.qPochhammerInf (ζ⁻¹ * p) p *
        TauCeti.qPochhammerInf p p =
      TauCeti.qPochhammerInf (p ^ 25) (p ^ 25) *
        ((1 - ζ) * TauCeti.qPochhammerInf (p ^ 10) (p ^ 25) *
            TauCeti.qPochhammerInf (p ^ 15) (p ^ 25) +
          (ζ ^ 2 - ζ⁻¹) * p * TauCeti.qPochhammerInf (p ^ 5) (p ^ 25) *
            TauCeti.qPochhammerInf (p ^ 20) (p ^ 25)) := by
  by_cases hζ1 : ζ = 1
  · subst hζ1; simp
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  let F : ℤ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * p ^ (k * (k - 1) / 2) * ζ ^ k
  have hF : Summable F := (QCalculus.summable_norm_jacobi_triple_product hp hζ0).of_norm
  have hLHS : (1 - ζ) * TauCeti.qPochhammerInf (ζ * p) p *
      TauCeti.qPochhammerInf (ζ⁻¹ * p) p * TauCeti.qPochhammerInf p p = ∑' k : ℤ, F k := by
    calc (1 - ζ) * TauCeti.qPochhammerInf (ζ * p) p *
            TauCeti.qPochhammerInf (ζ⁻¹ * p) p * TauCeti.qPochhammerInf p p
        = TauCeti.qPochhammerInf p p * ((1 - ζ) * TauCeti.qPochhammerInf (ζ * p) p) *
            TauCeti.qPochhammerInf (p / ζ) p := by rw [div_eq_mul_inv, mul_comm p ζ⁻¹]; ring
      _ = TauCeti.qPochhammerInf p p * TauCeti.qPochhammerInf ζ p *
            TauCeti.qPochhammerInf (p / ζ) p := by rw [← TauCeti.qPochhammerInf_eq_mul_shift hp ζ]
      _ = ∑' k : ℤ, F k := (QCalculus.tsum_jacobi_triple_product hp hζ0).symm
  let J₁ : ℤ → 𝕜 := fun m ↦ (-1 : 𝕜) ^ m * (p ^ 25) ^ (m * (m - 1) / 2) * (p ^ 10) ^ m
  let J₂ : ℤ → 𝕜 := fun m ↦ (-1 : 𝕜) ^ m * (p ^ 25) ^ (m * (m - 1) / 2) * (p ^ 5) ^ m
  have hr0 : (∑' m : ℤ, F (m * 5 + 0)) = ∑' m : ℤ, J₁ m := tsum_congr fun m ↦ by
    dsimp only [F, J₁]; rw [add_zero, mul_comm m 5]
    obtain ⟨u, hu⟩ := (Int.even_mul_pred_self m).two_dvd
    have hexp : 5 * m * (5 * m - 1) / 2 = 25 * (m * (m - 1) / 2) + 10 * m := by
      rw [show m * (m - 1) / 2 = u by omega,
        show 5 * m * (5 * m - 1) = 2 * (25 * u + 10 * m) by linear_combination 25 * hu,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [neg_one_zpow_five_mul, zpow_five_mul_eq_one hζ, mul_one, hexp, zpow_add₀ hp0,
      zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat]; ring
  have hr1 : (∑' m : ℤ, F (m * 5 + 1)) = -ζ * ∑' m : ℤ, J₁ m := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun m ↦ F (m * 5 + 1)), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply]; dsimp only [F, J₁]
    obtain ⟨u, hu⟩ := (Int.even_mul_pred_self m).two_dvd
    have hexp : (-m * 5 + 1) * (-m * 5 + 1 - 1) / 2 = 25 * (m * (m - 1) / 2) + 10 * m := by
      rw [show m * (m - 1) / 2 = u by omega,
        show (-m * 5 + 1) * (-m * 5 + 1 - 1) = 2 * (25 * u + 10 * m) by linear_combination 25 * hu,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have hs : (-1 : 𝕜) ^ (-m * 5 + 1) = -((-1 : 𝕜) ^ m) := by
      rw [show -m * 5 + 1 = 5 * (-m) + 1 by ring, zpow_add₀ (by norm_num), zpow_one,
        neg_one_zpow_five_mul, zpow_neg, neg_one_zpow_inv]; ring
    have hz : ζ ^ (-m * 5 + 1) = ζ := by
      rw [show -m * 5 + 1 = 5 * (-m) + 1 by ring, zpow_add₀ hζ0, zpow_five_mul_eq_one hζ,
        one_mul, zpow_one]
    rw [hs, hz, hexp, zpow_add₀ hp0, zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat]; ring
  have hr2 : (∑' m : ℤ, F (m * 5 + 2)) = ζ ^ 2 * p * ∑' m : ℤ, J₂ m := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun m ↦ F (m * 5 + 2)), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply]; dsimp only [F, J₂]
    obtain ⟨u, hu⟩ := (Int.even_mul_pred_self m).two_dvd
    have hexp : (-m * 5 + 2) * (-m * 5 + 2 - 1) / 2 = 25 * (m * (m - 1) / 2) + 5 * m + 1 := by
      rw [show m * (m - 1) / 2 = u by omega,
        show (-m * 5 + 2) * (-m * 5 + 2 - 1) = 2 * (25 * u + 5 * m + 1) by
          linear_combination 25 * hu,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have hs : (-1 : 𝕜) ^ (-m * 5 + 2) = (-1 : 𝕜) ^ m := by
      rw [show -m * 5 + 2 = 5 * (-m) + 2 by ring, zpow_add₀ (by norm_num), zpow_two,
        neg_one_zpow_five_mul, zpow_neg, neg_one_zpow_inv]; ring
    have hz : ζ ^ (-m * 5 + 2) = ζ ^ 2 := by
      rw [show -m * 5 + 2 = 5 * (-m) + 2 by ring, zpow_add₀ hζ0, zpow_five_mul_eq_one hζ,
        one_mul, zpow_two]; ring
    rw [hs, hz, hexp, zpow_add₀ hp0, zpow_add₀ hp0, zpow_one, zpow_mul, zpow_mul,
      zpow_ofNat, zpow_ofNat]; ring
  have hr4 : (∑' m : ℤ, F (m * 5 + 4)) = -ζ⁻¹ * p * ∑' m : ℤ, J₂ m := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun m ↦ F (m * 5 + 4)), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subRight_apply]; dsimp only [F, J₂]
    obtain ⟨u, hu⟩ := (Int.even_mul_pred_self m).two_dvd
    have hexp : ((m - 1) * 5 + 4) * ((m - 1) * 5 + 4 - 1) / 2 =
        25 * (m * (m - 1) / 2) + 5 * m + 1 := by
      rw [show m * (m - 1) / 2 = u by omega,
        show ((m - 1) * 5 + 4) * ((m - 1) * 5 + 4 - 1) = 2 * (25 * u + 5 * m + 1) by
          linear_combination 25 * hu,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have hs : (-1 : 𝕜) ^ ((m - 1) * 5 + 4) = -((-1 : 𝕜) ^ m) := by
      rw [show (m - 1) * 5 + 4 = 5 * m + (-1) by ring, zpow_add₀ (by norm_num), zpow_neg,
        zpow_one, neg_one_zpow_five_mul]; norm_num
    have hz : ζ ^ ((m - 1) * 5 + 4) = ζ⁻¹ := by
      rw [show (m - 1) * 5 + 4 = 5 * m - 1 by ring, zpow_sub₀ hζ0, zpow_five_mul_eq_one hζ,
        one_div, zpow_one]
    rw [hs, hz, hexp, zpow_add₀ hp0, zpow_add₀ hp0, zpow_one, zpow_mul, zpow_mul,
      zpow_ofNat, zpow_ofNat]; ring
  have hr3 : (∑' m : ℤ, F (m * 5 + 3)) = 0 := by
    let g : ℤ → 𝕜 := fun m ↦ F (m * 5 + 3)
    have hg : Summable g := hF.comp_injective fun _ _ h ↦ by omega
    have hg_nat : Summable fun n : ℕ ↦ g n := hg.comp_injective Nat.cast_injective
    have hg_succ : Summable fun n : ℕ ↦ g ((n : ℤ) + 1) := hg.comp_injective fun _ _ h ↦ by omega
    have hg_neg : Summable fun n : ℕ ↦ g (-((n : ℤ) + 1)) := hg.comp_injective fun _ _ h ↦ by omega
    have hpair : ∀ n : ℕ, g n + g (-((n : ℤ) + 1)) = 0 := fun n ↦ by
      dsimp only [g, F]
      have htri : (-((n : ℤ) + 1) * 5 + 3) * (-((n : ℤ) + 1) * 5 + 3 - 1) =
          ((n : ℤ) * 5 + 3) * ((n : ℤ) * 5 + 3 - 1) := by ring
      have hs : (-1 : 𝕜) ^ (-((n : ℤ) + 1) * 5 + 3) = -((-1 : 𝕜) ^ ((n : ℤ) * 5 + 3)) := by
        have h1 : (-1 : 𝕜) ^ (2 * (-(5 * (n : ℤ) + 3)) + 1) = -1 := by
          rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two]; norm_num
        rw [show -((n : ℤ) + 1) * 5 + 3 =
            (2 * (-(5 * (n : ℤ) + 3)) + 1) + ((n : ℤ) * 5 + 3) by ring,
          zpow_add₀ (by norm_num), h1, neg_one_mul]
      have hz : ζ ^ (-((n : ℤ) + 1) * 5 + 3) = ζ ^ ((n : ℤ) * 5 + 3) := by
        rw [show -((n : ℤ) + 1) * 5 + 3 = 5 * (-(2 * (n : ℤ) + 1)) + ((n : ℤ) * 5 + 3) by ring,
          zpow_add₀ hζ0, zpow_five_mul_eq_one hζ, one_mul]
      rw [htri, hs, hz]; ring
    have hsplit := tsum_of_add_one_of_neg_add_one hg_succ hg_neg
    have h0add : (∑' n : ℕ, g ((n : ℤ) + 1)) + g 0 = ∑' n : ℕ, g n := by
      rw [hg_nat.tsum_eq_zero_add, Nat.cast_zero, add_comm]
      exact congrArg (g 0 + ·) (tsum_congr fun n ↦ by rw [Nat.cast_add, Nat.cast_one])
    change (∑' m : ℤ, g m) = 0
    rw [hsplit, h0add, ← hg_nat.tsum_add hg_neg, tsum_congr hpair, tsum_zero]
  have hp25 : ‖p ^ 25‖ < 1 := norm_pow_lt_one_pos hp (by decide)
  have hj1 := QCalculus.tsum_jacobi_triple_product hp25 (pow_ne_zero 10 hp0)
  have hj2 := QCalculus.tsum_jacobi_triple_product hp25 (pow_ne_zero 5 hp0)
  rw [show p ^ 25 / p ^ 10 = p ^ 15 by
    rw [show (25 : ℕ) = 15 + 10 by decide, pow_add]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 10 hp0)] at hj1
  rw [show p ^ 25 / p ^ 5 = p ^ 20 by
    rw [show (25 : ℕ) = 20 + 5 by decide, pow_add]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 5 hp0)] at hj2
  rw [hLHS, TauCeti.tsum_int_eq_sum_fin_tsum hF 5]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, zero_add]
  rw [show ((1 + 1 : ℤ)) = 2 by ring, show ((2 + 1 : ℤ)) = 3 by ring,
    show ((3 + 1 : ℤ)) = 4 by ring, hr0, hr1, hr2, hr3, hr4,
    show (∑' m : ℤ, J₁ m) = _ from hj1, show (∑' m : ℤ, J₂ m) = _ from hj2]
  ring

end FiveDissection

/-! ### Part 2: Ramanujan's First Theta Identity -/

section FirstThetaComplex

private lemma prod_qPochhammer_zeta_eq {R : Type*} [CommRing R] {ζ : R}
    (hphi : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (u : R) (N : ℕ) :
    (∏ j ∈ Finset.range 5, TauCeti.qPochhammer (ζ ^ j * u) u N) =
      TauCeti.qPochhammer (u ^ 5) (u ^ 5) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [TauCeti.qPochhammer_succ, Finset.prod_mul_distrib, ih]
    congr 1
    have h := prod_one_sub_zeta_pow_mul hphi (u ^ (N + 1))
    rw [← pow_mul, mul_comm (N + 1) 5, pow_mul, pow_succ' (u ^ 5) N] at h
    exact (Finset.prod_congr rfl fun j _ ↦ by rw [mul_assoc, ← pow_succ']).trans h

private lemma prod_qPochhammerInf_zeta_eq {ζ : ℂ}
    (hphi : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) {u : ℂ} (hu : ‖u‖ < 1) :
    (∏ j ∈ Finset.range 5, TauCeti.qPochhammerInf (ζ ^ j * u) u) =
      TauCeti.qPochhammerInf (u ^ 5) (u ^ 5) := by
  have hu5 : ‖u ^ 5‖ < 1 := norm_pow_lt_one_pos hu (by decide)
  exact tendsto_nhds_unique
    (tendsto_prod_range_five fun j ↦ TauCeti.tendsto_qPochhammer hu (ζ ^ j * u))
    ((TauCeti.tendsto_qPochhammer hu5 (u ^ 5)).congr
      fun N ↦ (prod_qPochhammer_zeta_eq hphi u N).symm)

/-- **Ramanujan's First Theta Identity (complex disk form)**: for $u \in \mathbb{C}$ with
$u \ne 0$ and $\lVert u \rVert < 1$, setting $q = u^5$ and
$r = u (q; q^5)_\infty (q^4; q^5)_\infty / ((q^2; q^5)_\infty (q^3; q^5)_\infty)$,
$$r^{-1} - 1 - r = \frac{(u; u)_\infty}{u (q^5; q^5)_\infty}.$$ -/
theorem inv_rogersRamanujan_sub_one_sub {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    let q := u ^ 5
    let r := u * (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)))
    r⁻¹ - 1 - r = TauCeti.qPochhammerInf u u / (u * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) := by
  intro q r
  let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 5)
  obtain ⟨hζ5, hζ1, _, hphi⟩ := fifth_root_unity_props
  have hζ2_5 : (ζ ^ 2) ^ 5 = 1 := by rw [← pow_mul, mul_comm 2 5, pow_mul, hζ5, one_pow]
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := fun h ↦ hζ1 <| by
    calc ζ = ζ ^ 5 * ζ := by rw [hζ5, one_mul]
      _ = (ζ ^ 2) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]
  have hinv1 : ζ⁻¹ = ζ ^ 4 :=
    (eq_inv_of_mul_eq_one_left (a := ζ ^ 4) (b := ζ) (by rw [← pow_succ, hζ5])).symm
  have hinv2 : (ζ ^ 2)⁻¹ = ζ ^ 3 :=
    (eq_inv_of_mul_eq_one_left (a := ζ ^ 3) (b := ζ ^ 2)
      (by rw [← pow_add, show 3 + 2 = 5 by decide, hζ5])).symm
  have hd1 := qPochhammerInf_five_dissection hu1 hζ5
  have hd2 := qPochhammerInf_five_dissection hu1 hζ2_5
  rw [hinv1] at hd1
  rw [hinv2, show (ζ ^ 2) ^ 2 = ζ ^ 4 by ring] at hd2
  let A : ℂ := TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)
  let B : ℂ := u * (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))
  have hq_pow : u ^ 10 = q ^ 2 ∧ u ^ 15 = q ^ 3 ∧ u ^ 20 = q ^ 4 ∧ u ^ 25 = q ^ 5 :=
    ⟨by dsimp [q]; ring, by dsimp [q]; ring, by dsimp [q]; ring, by dsimp [q]; ring⟩
  rcases hq_pow with ⟨hp10, hp15, hp20, hp25⟩
  rw [hp10, hp15, hp20, hp25, show u ^ 5 = q from rfl] at hd1 hd2
  have hprod_five := prod_qPochhammerInf_zeta_eq hphi hu1
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one,
    one_mul] at hprod_five
  have hmul := congrArg₂ (· * ·) hd1 hd2
  have hLHS_simp : ((1 - ζ) * TauCeti.qPochhammerInf (ζ * u) u *
        TauCeti.qPochhammerInf (ζ ^ 4 * u) u * TauCeti.qPochhammerInf u u) *
      ((1 - ζ ^ 2) * TauCeti.qPochhammerInf (ζ ^ 2 * u) u *
        TauCeti.qPochhammerInf (ζ ^ 3 * u) u * TauCeti.qPochhammerInf u u) =
      (1 - ζ) * (1 - ζ ^ 2) * (TauCeti.qPochhammerInf u u * TauCeti.qPochhammerInf q q) := by
    calc _ = (1 - ζ) * (1 - ζ ^ 2) * (TauCeti.qPochhammerInf u u *
            ((((TauCeti.qPochhammerInf u u * TauCeti.qPochhammerInf (ζ * u) u) *
              TauCeti.qPochhammerInf (ζ ^ 2 * u) u) *
              TauCeti.qPochhammerInf (ζ ^ 3 * u) u) *
              TauCeti.qPochhammerInf (ζ ^ 4 * u) u)) := by ring
      _ = _ := by rw [hprod_five]
  have hRHS_simp : (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) *
        ((1 - ζ) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) +
          (ζ ^ 2 - ζ ^ 4) * u * TauCeti.qPochhammerInf q (q ^ 5) *
            TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))) *
      (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) *
        ((1 - ζ ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
            TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) +
          (ζ ^ 4 - ζ ^ 3) * u * TauCeti.qPochhammerInf q (q ^ 5) *
            TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))) =
      (1 - ζ) * (1 - ζ ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 * (A ^ 2 - A * B - B ^ 2)) := by
    have hq_id := five_dissection_quad_identity hζ5 A B
    dsimp only [A, B] at hq_id ⊢
    linear_combination TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 * hq_id
  rw [hLHS_simp, hRHS_simp] at hmul
  have hc_ne : (1 - ζ) * (1 - ζ ^ 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hζ1.symm) (sub_ne_zero.mpr hζ2_ne1.symm)
  have hcore : TauCeti.qPochhammerInf u u * TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 * (A ^ 2 - A * B - B ^ 2) :=
    mul_left_cancel₀ hc_ne hmul
  have hq1 : ‖q‖ < 1 := norm_pow_lt_one_pos hu1 (by decide)
  have hAB : TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) * (A * B) =
      u * TauCeti.qPochhammerInf q q := by
    have hm5 := qPochhammerInf_eq_mul_mod5 q hq1
    rw [← sq, ← pow_succ' q 2, ← pow_succ' q 3, ← pow_succ' q 4] at hm5
    dsimp only [A, B]; rw [hm5]; ring
  have hA_ne : A ≠ 0 := mul_ne_zero (qPochhammerInf_pow_ne_zero hq1 two_pos (by decide))
    (qPochhammerInf_pow_ne_zero hq1 (by decide) (by decide))
  have hB_ne : B ≠ 0 := mul_ne_zero hu0 (mul_ne_zero
    (by simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq1 one_pos (by decide))
    (qPochhammerInf_pow_ne_zero hq1 (by decide) (by decide)))
  have hq5_ne : TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (by decide) (by decide)
  have hqq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have hr_eq : r = B / A := by dsimp only [r, A, B]; ring
  rw [hr_eq]
  have hstep : (B / A)⁻¹ - 1 - B / A = (A ^ 2 - A * B - B ^ 2) / (A * B) := by
    field_simp [hA_ne, hB_ne]
  rw [hstep, eq_div_iff (mul_ne_zero hu0 hq5_ne)]
  apply mul_right_cancel₀ (mul_ne_zero hqq_ne (mul_ne_zero hq5_ne (mul_ne_zero hA_ne hB_ne)))
  calc ((A ^ 2 - A * B - B ^ 2) / (A * B) * (u * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5))) *
          (TauCeti.qPochhammerInf q q *
            (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) * (A * B)))
      = (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 2 * (A ^ 2 - A * B - B ^ 2)) *
          (u * TauCeti.qPochhammerInf q q) := by field_simp [hA_ne, hB_ne]
    _ = (TauCeti.qPochhammerInf u u * TauCeti.qPochhammerInf q q) *
          (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) * (A * B)) := by rw [← hcore, hAB]
    _ = TauCeti.qPochhammerInf u u *
          (TauCeti.qPochhammerInf q q *
            (TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) * (A * B))) := by ring

/-- Exponential parameterization of Ramanujan's First Theta Identity on $\mathrm{Re}(z) < 0$. -/
theorem inv_rogersRamanujan_sub_one_sub_cexp {z : ℂ} (hz : z.re < 0) :
    let u := Complex.exp (z / 5)
    let q := Complex.exp z
    let r := u * (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)))
    r⁻¹ - 1 - r = TauCeti.qPochhammerInf u u / (u * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) := by
  intro u q r
  have hu1 : ‖u‖ < 1 := by
    dsimp only [u]; rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (z / 5).re = z.re / 5 := by simp
    linarith
  have hu5 : u ^ 5 = q := by
    dsimp only [u, q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h := inv_rogersRamanujan_sub_one_sub (Complex.exp_ne_zero (z / 5)) hu1
  dsimp only at h
  rwa [hu5] at h

end FirstThetaComplex

/-! ### Part 3: Ramanujan's Fifth-Power Theta Identity (Complex Form) -/

section FifthPowerThetaComplex

private lemma golden_ratio_quad_factor (X : ℂ) :
    let φ : ℂ := (1 + Real.sqrt 5) / 2
    (1 - φ * X) * (1 + φ⁻¹ * X) = 1 - X - X ^ 2 ∧ φ ≠ 0 ∧ φ ^ 5 - (φ⁻¹) ^ 5 = 11 := by
  intro φ
  have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hφ0 : φ ≠ 0 := by
    have hpos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
    have hc : ((1 + Real.sqrt 5) / 2 : ℂ) = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [show φ = _ from hc]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp only [φ]; linear_combination (1 / 4 : ℂ) * h5
  have hinv : φ⁻¹ = φ - 1 :=
    (eq_inv_of_mul_eq_one_left (a := φ - 1) (b := φ) (by linear_combination hφ_sq)).symm
  refine ⟨by rw [hinv]; linear_combination -X ^ 2 * hφ_sq, hφ0, ?_⟩
  rw [hinv]; linear_combination (5 * φ ^ 2 - 5 * φ + 10) * hφ_sq

private lemma prod_quad_zeta_eq {ζ : ℂ} (hphi : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (X : ℂ) :
    (∏ j ∈ Finset.range 5, (1 - ζ ^ j * X - (ζ ^ j * X) ^ 2)) = 1 - 11 * X ^ 5 - X ^ 10 := by
  let φ : ℂ := (1 + Real.sqrt 5) / 2
  obtain ⟨_, hφ0, h11⟩ := golden_ratio_quad_factor (1 : ℂ)
  have hquad : ∀ y : ℂ, 1 - y - y ^ 2 = (1 - φ * y) * (1 + φ⁻¹ * y) := fun y ↦
    (golden_ratio_quad_factor y).1.symm
  simp_rw [hquad]; rw [Finset.prod_mul_distrib]
  have hp1 : (∏ j ∈ Finset.range 5, (1 - φ * (ζ ^ j * X))) = 1 - (φ * X) ^ 5 := by
    simpa only [mul_left_comm φ] using prod_one_sub_zeta_pow_mul hphi (φ * X)
  have hp2 : (∏ j ∈ Finset.range 5, (1 + φ⁻¹ * (ζ ^ j * X))) = 1 - (-(φ⁻¹ * X)) ^ 5 :=
    (Finset.prod_congr rfl fun j _ ↦ by ring).trans (prod_one_sub_zeta_pow_mul hphi (-(φ⁻¹ * X)))
  rw [hp1, hp2]
  calc (1 - (φ * X) ^ 5) * (1 - (-(φ⁻¹ * X)) ^ 5)
      = 1 - (φ ^ 5 - (φ⁻¹) ^ 5) * X ^ 5 - (φ * φ⁻¹) ^ 5 * X ^ 10 := by ring
    _ = 1 - 11 * X ^ 5 - X ^ 10 := by rw [h11, mul_inv_cancel₀ hφ0, one_pow, one_mul]

private lemma prod_qPochhammer_self_zeta_five {ζ : ℂ} (hζ5 : ζ ^ 5 = 1) (hζ1 : ζ ≠ 1)
    (u : ℂ) (N : ℕ) :
    (∏ j ∈ Finset.range 5, TauCeti.qPochhammer (ζ ^ j * u) (ζ ^ j * u) (5 * N)) *
        TauCeti.qPochhammer (u ^ 25) (u ^ 25) N =
      TauCeti.qPochhammer (u ^ 5) (u ^ 5) (5 * N) *
        TauCeti.qPochhammer (u ^ 5) (u ^ 5) N ^ 5 := by
  have hprim : ∀ s ∈ ({1, 2, 3, 4} : Finset ℕ),
      1 + ζ ^ s + (ζ ^ s) ^ 2 + (ζ ^ s) ^ 3 + (ζ ^ s) ^ 4 = 0 := by
    intro s hs
    have hzs_ne1 : ζ ^ s ≠ 1 := by
      fin_cases hs
      · simpa using hζ1
      · exact fun h ↦ hζ1 (by calc ζ = ζ ^ 5 * ζ := by rw [hζ5, one_mul]
          _ = (ζ ^ 2) ^ 3 := by ring
          _ = 1 := by rw [h, one_pow])
      · exact fun h ↦ hζ1 (by calc ζ = ζ ^ 5 * ζ := by rw [hζ5, one_mul]
          _ = (ζ ^ 3) ^ 2 := by ring
          _ = 1 := by rw [h, one_pow])
      · exact fun h ↦ hζ1 (by calc ζ = (ζ ^ 5) ^ 3 * ζ := by rw [hζ5, one_pow, one_mul]
          _ = (ζ ^ 4) ^ 4 := by ring
          _ = 1 := by rw [h, one_pow])
    refine mul_left_cancel₀ (sub_ne_zero.mpr hzs_ne1.symm) ?_
    rw [mul_zero, show (1 - ζ ^ s) * (1 + ζ ^ s + (ζ ^ s) ^ 2 + (ζ ^ s) ^ 3 + (ζ ^ s) ^ 4) =
      1 - (ζ ^ s) ^ 5 by ring, ← pow_mul, mul_comm s 5, pow_mul, hζ5, one_pow, sub_self]
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : ∀ z : ℂ, TauCeti.qPochhammer z z (5 * (N + 1)) =
        TauCeti.qPochhammer z z (5 * N) *
          ((1 - z ^ (5 * N + 1)) * (1 - z ^ (5 * N + 2)) * (1 - z ^ (5 * N + 3)) *
            (1 - z ^ (5 * N + 4)) * (1 - z ^ (5 * N + 5))) := fun z ↦ by
      rw [show 5 * (N + 1) = ((((5 * N + 1) + 1) + 1) + 1) + 1 by omega]
      simp only [TauCeti.qPochhammer_succ, ← pow_succ']; ring
    have hpow_z : ∀ (s : ℕ) (hs : s ∈ ({1, 2, 3, 4} : Finset ℕ)),
        (∏ j ∈ Finset.range 5, (1 - (ζ ^ j * u) ^ (5 * N + s))) =
          1 - (u ^ 5) ^ (5 * N + s) := fun s hs ↦ by
      have hcongr : (∏ j ∈ Finset.range 5, (1 - (ζ ^ j * u) ^ (5 * N + s))) =
          ∏ j ∈ Finset.range 5, (1 - (ζ ^ s) ^ j * u ^ (5 * N + s)) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [mul_pow, ← pow_mul, mul_add j (5 * N) s, pow_add,
            show j * (5 * N) = 5 * (j * N) by ring, pow_mul ζ 5, hζ5, one_pow, one_mul,
            mul_comm j s, pow_mul]
      rw [hcongr, prod_one_sub_zeta_pow_mul (hprim s hs), ← pow_mul, mul_comm (5 * N + s) 5,
        pow_mul]
    have hpow_5 : (∏ j ∈ Finset.range 5, (1 - (ζ ^ j * u) ^ (5 * N + 5))) =
        (1 - (u ^ 5) ^ (N + 1)) ^ 5 := by
      have hcongr : (∏ j ∈ Finset.range 5, (1 - (ζ ^ j * u) ^ (5 * N + 5))) =
          ∏ _j ∈ Finset.range 5, (1 - (u ^ 5) ^ (N + 1)) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [show 5 * N + 5 = 5 * (N + 1) by omega, mul_pow, ← pow_mul ζ j,
            show j * (5 * (N + 1)) = 5 * (j * (N + 1)) by ring, pow_mul ζ 5, hζ5, one_pow,
            one_mul, pow_mul u 5]
      rw [hcongr, Finset.prod_const, Finset.card_range]
    simp only [hstep (ζ ^ _ * u), Finset.prod_mul_distrib]
    rw [hpow_z 1 (by simp), hpow_z 2 (by simp), hpow_z 3 (by simp), hpow_z 4 (by simp), hpow_5,
      TauCeti.qPochhammer_succ (u ^ 25) (u ^ 25) N,
      show u ^ 25 * (u ^ 25) ^ N = (u ^ 5) ^ (5 * N + 5) by rw [← pow_succ']; ring,
      hstep (u ^ 5), TauCeti.qPochhammer_succ (u ^ 5) (u ^ 5) N,
      show u ^ 5 * (u ^ 5) ^ N = (u ^ 5) ^ (N + 1) by rw [← pow_succ'], mul_pow]
    linear_combination ((1 - (u ^ 5) ^ (5 * N + 1)) * (1 - (u ^ 5) ^ (5 * N + 2)) *
      (1 - (u ^ 5) ^ (5 * N + 3)) * (1 - (u ^ 5) ^ (5 * N + 4)) *
      (1 - (u ^ 5) ^ (5 * N + 5)) * (1 - (u ^ 5) ^ (N + 1)) ^ 5) * ih

private lemma prod_qPochhammerInf_self_zeta_five {ζ : ℂ} (hζ5 : ζ ^ 5 = 1) (hζ1 : ζ ≠ 1)
    {u : ℂ} (hu : ‖u‖ < 1) :
    (∏ j ∈ Finset.range 5, TauCeti.qPochhammerInf (ζ ^ j * u) (ζ ^ j * u)) *
        TauCeti.qPochhammerInf (u ^ 25) (u ^ 25) =
      TauCeti.qPochhammerInf (u ^ 5) (u ^ 5) ^ 6 := by
  have h5 : Filter.Tendsto (fun N : ℕ ↦ 5 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 5 h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b (by decide)⟩
  have hnorm_z : ∀ j : ℕ, ‖ζ ^ j * u‖ < 1 := fun j ↦ by
    have hζ_norm : ‖ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by decide : 5 ≠ 0)).mp
        (by rw [← norm_pow, hζ5, norm_one])
    rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hu
  have hu5 : ‖u ^ 5‖ < 1 := norm_pow_lt_one_pos hu (by decide)
  have hu25 : ‖u ^ 25‖ < 1 := norm_pow_lt_one_pos hu (by decide)
  have hL := (tendsto_prod_range_five fun j ↦
    (TauCeti.tendsto_qPochhammer (hnorm_z j) (ζ ^ j * u)).comp h5).mul
    (TauCeti.tendsto_qPochhammer hu25 (u ^ 25))
  have hR := ((TauCeti.tendsto_qPochhammer hu5 (u ^ 5)).comp h5).mul
    ((TauCeti.tendsto_qPochhammer hu5 (u ^ 5)).pow 5)
  have heq := tendsto_nhds_unique hL (hR.congr fun N ↦
    (prod_qPochhammer_self_zeta_five hζ5 hζ1 u N).symm)
  rwa [← pow_succ' _ 5] at heq

/-- **Ramanujan's Fifth-Power Theta Identity (complex fifth-root form)**: for $u, q \in \mathbb{C}$
with $u^5 = q$, $q \ne 0$, and $\lVert q \rVert < 1$, setting
$r = u (q; q^5)_\infty (q^4; q^5)_\infty / ((q^2; q^5)_\infty (q^3; q^5)_\infty)$,
$$(r^5)^{-1} - 11 - r^5 = \frac{(q; q)_\infty^6}{q (q^5; q^5)_\infty^6}.$$ -/
theorem inv_rogersRamanujan_pow_five_sub {u q : ℂ} (hu : u ^ 5 = q) (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) :
    let r := u * (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)))
    (r ^ 5)⁻¹ - 11 - r ^ 5 =
      TauCeti.qPochhammerInf q q ^ 6 / (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) := by
  intro r
  have hu0 : u ≠ 0 := fun h ↦ hq0 (by rw [← hu, h, zero_pow (by decide)])
  have hu1 : ‖u‖ < 1 := by
    by_contra hge; push Not at hge
    have : 1 ≤ ‖q‖ := by rw [← hu, norm_pow]; exact one_le_pow₀ hge
    linarith
  let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I / 5)
  obtain ⟨hζ5, hζ1, hζ0, hphi⟩ := fifth_root_unity_props
  have hζ_norm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by decide : 5 ≠ 0)).mp
      (by rw [← norm_pow, hζ5, norm_one])
  let c : ℂ := TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
    (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))
  have hc0 : c ≠ 0 := div_ne_zero
    (mul_ne_zero (by simpa only [pow_one] using qPochhammerInf_pow_ne_zero hq1 one_pos (by decide))
      (qPochhammerInf_pow_ne_zero hq1 (by decide) (by decide)))
    (mul_ne_zero (qPochhammerInf_pow_ne_zero hq1 two_pos (by decide))
      (qPochhammerInf_pow_ne_zero hq1 (by decide) (by decide)))
  have hr0 : r ≠ 0 := mul_ne_zero hu0 hc0
  have hterm : ∀ j : ℕ, (1 - (ζ ^ j * r) - (ζ ^ j * r) ^ 2) / (ζ ^ j * r) =
      TauCeti.qPochhammerInf (ζ ^ j * u) (ζ ^ j * u) /
        (ζ ^ j * u * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) := fun j ↦ by
    have huj0 : ζ ^ j * u ≠ 0 := mul_ne_zero (pow_ne_zero j hζ0) hu0
    have huj1 : ‖ζ ^ j * u‖ < 1 := by rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact hu1
    have hqj : (ζ ^ j * u) ^ 5 = q := by
      rw [mul_pow, ← pow_mul, mul_comm j 5, pow_mul, hζ5, one_pow, one_mul, hu]
    have h1 := inv_rogersRamanujan_sub_one_sub huj0 huj1
    dsimp only at h1; rw [hqj, show ζ ^ j * u * c = ζ ^ j * r by dsimp [r, c]; ring] at h1
    have hrew : ∀ w : ℂ, w ≠ 0 → w⁻¹ - 1 - w = (1 - w - w ^ 2) / w := fun w hw ↦ by
      field_simp [hw]
    rwa [← hrew (ζ ^ j * r) (mul_ne_zero (pow_ne_zero j hζ0) hr0)]
  have hprod_eq : (∏ j ∈ Finset.range 5, ((1 - (ζ ^ j * r) - (ζ ^ j * r) ^ 2) / (ζ ^ j * r))) =
      ∏ j ∈ Finset.range 5, (TauCeti.qPochhammerInf (ζ ^ j * u) (ζ ^ j * u) /
        (ζ ^ j * u * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5))) :=
    Finset.prod_congr rfl fun j _ ↦ hterm j
  have hzeta_prod : (∏ j ∈ Finset.range 5, ζ ^ j) = 1 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    rw [show 1 * ζ ^ 0 * ζ ^ 1 * ζ ^ 2 * ζ ^ 3 * ζ ^ 4 = (ζ ^ 5) ^ 2 by ring, hζ5, one_pow]
  have hL : (∏ j ∈ Finset.range 5, ((1 - (ζ ^ j * r) - (ζ ^ j * r) ^ 2) / (ζ ^ j * r))) =
      (r ^ 5)⁻¹ - 11 - r ^ 5 := by
    rw [Finset.prod_div_distrib, prod_quad_zeta_eq hphi r, Finset.prod_mul_distrib, hzeta_prod,
      one_mul, Finset.prod_const, Finset.card_range]
    field_simp [hr0]
  have hq5_ne : TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (by decide) (by decide)
  have hR : (∏ j ∈ Finset.range 5, (TauCeti.qPochhammerInf (ζ ^ j * u) (ζ ^ j * u) /
        (ζ ^ j * u * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)))) =
      TauCeti.qPochhammerInf q q ^ 6 / (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hzeta_prod,
      one_mul, Finset.prod_const, Finset.prod_const, Finset.card_range, hu]
    set P : ℂ := ∏ x ∈ Finset.range 5, TauCeti.qPochhammerInf (ζ ^ x * u) (ζ ^ x * u)
    have hp : P * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) = TauCeti.qPochhammerInf q q ^ 6 := by
      have hp0 := prod_qPochhammerInf_self_zeta_five hζ5 hζ1 hu1
      rwa [show u ^ 25 = q ^ 5 by rw [← hu]; ring, hu] at hp0
    rw [eq_div_iff (mul_ne_zero hq0 (pow_ne_zero 6 hq5_ne))]
    calc P / (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 5) *
            (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6)
        = P * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) := by field_simp [hq0, hq5_ne]
      _ = TauCeti.qPochhammerInf q q ^ 6 := hp
  rw [← hL, hprod_eq, hR]

/-- **Ramanujan's Fifth-Power Theta Identity (direct $q$-form on $\mathbb{C}$)**: for $q \ne 0$
with $\lVert q \rVert < 1$, setting
$R_5 = q ((q; q^5)_\infty (q^4; q^5)_\infty / ((q^2; q^5)_\infty (q^3; q^5)_\infty))^5$,
$$R_5^{-1} - 11 - R_5 = \frac{(q; q)_\infty^6}{q (q^5; q^5)_\infty^6}.$$ -/
theorem inv_rogersRamanujan_pow_five_sub_of_norm_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    let R5 := q * (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) /
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))) ^ 5
    R5⁻¹ - 11 - R5 =
      TauCeti.qPochhammerInf q q ^ 6 / (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) := by
  intro R5
  let u : ℂ := Complex.exp (Complex.log q / 5)
  have hu : u ^ 5 = q := by
    dsimp only [u]; rw [← Complex.exp_nat_mul]
    rw [show ((5 : ℕ) : ℂ) * (Complex.log q / 5) = Complex.log q by push_cast; ring,
      Complex.exp_log hq0]
  have h := inv_rogersRamanujan_pow_five_sub hu hq0 hq1
  dsimp only at h; rwa [mul_pow, hu] at h

end FifthPowerThetaComplex

end QSeries

/-! ### Real Specializations and Yi's Quadratic Formula -/

namespace Real

private lemma qPochhammerInf_ofReal {q : ℝ} (hq : |q| < 1) (a : ℝ) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqr : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq
  exact tendsto_nhds_unique
    ((Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hqr a))
    ((TauCeti.tendsto_qPochhammer hqc (a : ℂ)).congr fun m ↦
      (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm)

private lemma rogersRamanujanCF_ofReal {q : ℝ} (hq : |q| < 1) :
    (rogersRamanujanCF q : ℂ) =
      (fifthRoot q : ℂ) *
        (TauCeti.qPochhammerInf (q : ℂ) ((q : ℂ) ^ 5) *
          TauCeti.qPochhammerInf ((q : ℂ) ^ 4) ((q : ℂ) ^ 5) /
          (TauCeti.qPochhammerInf ((q : ℂ) ^ 2) ((q : ℂ) ^ 5) *
            TauCeti.qPochhammerInf ((q : ℂ) ^ 3) ((q : ℂ) ^ 5))) := by
  have hq5 : |q ^ 5| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by decide)
  rw [rogersRamanujanCF_eq_qPochhammerInf hq]
  push_cast
  simp only [qPochhammerInf_ofReal hq5, Complex.ofReal_pow]

/-- **Ramanujan's First Theta Identity (real disk form)**: for $q \ne 0$ with $|q| < 1$,
$$R(q)^{-1} - 1 - R(q) = \frac{(q^{1/5}; q^{1/5})_\infty}{q^{1/5} (q^5; q^5)_\infty}.$$ -/
theorem inv_rogersRamanujanCF_sub_one_sub {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| < 1) :
    (rogersRamanujanCF q)⁻¹ - 1 - rogersRamanujanCF q =
      TauCeti.qPochhammerInf (fifthRoot q) (fifthRoot q) /
        (fifthRoot q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) := by
  let u : ℝ := fifthRoot q
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fifthRoot_ne_zero hq0)
  have hu_abs : |u| < 1 := abs_fifthRoot_lt_one hq1
  have hu1 : ‖(u : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hu_abs
  have hu5 : (u : ℂ) ^ 5 = (q : ℂ) := by rw [← Complex.ofReal_pow, fifthRoot_pow_five]
  have hq5_abs : |q ^ 5| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq1 (by decide)
  have hc := QSeries.inv_rogersRamanujan_sub_one_sub hu0 hu1
  dsimp only at hc
  rw [hu5, ← rogersRamanujanCF_ofReal hq1] at hc
  apply Complex.ofReal_injective
  push_cast
  rw [qPochhammerInf_ofReal hu_abs u, qPochhammerInf_ofReal hq5_abs (q ^ 5)]
  simpa only [Complex.ofReal_pow] using hc

/-- Specialization of `Real.inv_rogersRamanujanCF_sub_one_sub` to $0 < q < 1$ in terms of
`q ^ ((1 : ℝ) / 5)`. -/
theorem inv_rogersRamanujanCF_sub_one_sub_of_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (rogersRamanujanCF q)⁻¹ - 1 - rogersRamanujanCF q =
      TauCeti.qPochhammerInf (q ^ ((1 : ℝ) / 5)) (q ^ ((1 : ℝ) / 5)) /
        (q ^ ((1 : ℝ) / 5) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) := by
  rw [← fifthRoot_of_nonneg hq0.le]
  exact inv_rogersRamanujanCF_sub_one_sub hq0.ne' (by rwa [abs_of_pos hq0])

/-- **Ramanujan's Fifth-Power Theta Identity (real disk form)**: for $q \ne 0$ with $|q| < 1$,
$$(R(q)^5)^{-1} - 11 - R(q)^5 = \frac{(q; q)_\infty^6}{q (q^5; q^5)_\infty^6}.$$ -/
theorem inv_rogersRamanujanCF_pow_five_sub {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| < 1) :
    (rogersRamanujanCF q ^ 5)⁻¹ - 11 - rogersRamanujanCF q ^ 5 =
      TauCeti.qPochhammerInf q q ^ 6 / (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) := by
  have hu5 : (fifthRoot q : ℂ) ^ 5 = (q : ℂ) := by rw [← Complex.ofReal_pow, fifthRoot_pow_five]
  have hqc1 : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hq1
  have hq5_abs : |q ^ 5| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq1 (by decide)
  have hc := QSeries.inv_rogersRamanujan_pow_five_sub hu5 (Complex.ofReal_ne_zero.mpr hq0) hqc1
  dsimp only at hc; rw [← rogersRamanujanCF_ofReal hq1] at hc
  apply Complex.ofReal_injective
  push_cast
  rw [qPochhammerInf_ofReal hq1 q, qPochhammerInf_ofReal hq5_abs (q ^ 5)]
  simpa only [Complex.ofReal_pow] using hc

/-- **Yi's Quadratic Formula**: for $0 < q < 1$, setting
$a = ((q; q)_\infty^6 / (q (q^5; q^5)_\infty^6) + 11) / 2$,
$$R(q)^5 = \sqrt{a^2 + 1} - a.$$ -/
theorem rogersRamanujanCF_pow_five_eq_sqrt_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let a := (TauCeti.qPochhammerInf q q ^ 6 /
      (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) + 11) / 2
    rogersRamanujanCF q ^ 5 = Real.sqrt (a ^ 2 + 1) - a := by
  intro a
  set X : ℝ := rogersRamanujanCF q ^ 5
  have hX : 0 < X := pow_pos (rogersRamanujanCF_pos hq0 hq1) 5
  have habs : |q| < 1 := by rwa [abs_of_pos hq0]
  have h5 := inv_rogersRamanujanCF_pow_five_sub hq0.ne' habs
  have ha_pos : 0 < X + a := by
    have hnn : 0 ≤ TauCeti.qPochhammerInf q q ^ 6 /
        (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) :=
      div_nonneg ((even_iff_two_dvd.mpr ⟨3, rfl⟩).pow_nonneg _)
        (mul_nonneg hq0.le ((even_iff_two_dvd.mpr ⟨3, rfl⟩).pow_nonneg _))
    dsimp only [a]; linarith
  have hquad : (X + a) ^ 2 = a ^ 2 + 1 := by
    have hXa : X⁻¹ - 11 - X = 2 * a - 11 := by rw [show X = _ from rfl, h5]; dsimp only [a]; ring
    have hmul := congrArg (· * X) hXa
    rw [sub_mul, sub_mul, inv_mul_cancel₀ hX.ne'] at hmul; nlinarith
  have hsqrt : Real.sqrt (a ^ 2 + 1) = X + a := by rw [← hquad, Real.sqrt_sq ha_pos.le]
  linarith

/-- **Yi's Parameterized Evaluation**: for $n > 0$, setting $q = e^{-2\pi \sqrt{n / 5}}$,
$s = (q; q)_\infty^6 / (5 \sqrt{5} q (q^5; q^5)_\infty^6)$, and $a = (5 \sqrt{5} s + 11) / 2$,
$$R(q)^5 = \sqrt{a^2 + 1} - a.$$ -/
theorem rogersRamanujanCF_pow_five_exp_neg_two_pi_sqrt_div_five {n : ℝ} (hn : 0 < n) :
    let q := Real.exp (-2 * Real.pi * Real.sqrt (n / 5))
    let s := TauCeti.qPochhammerInf q q ^ 6 /
      (5 * Real.sqrt 5 * q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6)
    let a := (5 * Real.sqrt 5 * s + 11) / 2
    rogersRamanujanCF q ^ 5 = Real.sqrt (a ^ 2 + 1) - a := by
  intro q s a
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp only [q]
    have hs : 0 < Real.sqrt (n / 5) := Real.sqrt_pos.mpr (by positivity)
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h5ne : (5 : ℝ) * Real.sqrt 5 ≠ 0 := by positivity
  have ha_eq : a = (TauCeti.qPochhammerInf q q ^ 6 /
      (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) + 11) / 2 := by
    dsimp only [a, s]; field_simp [h5ne]
  rw [ha_eq]; exact rogersRamanujanCF_pow_five_eq_sqrt_sub hq0 hq1

end Real

/-! ### Part 4: Upper-Half-Plane Eta Identities and Modular Transformations -/

namespace ModularForm

open Complex
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

private lemma eta_eq_cexp_mul_qPochhammerInf {z : ℂ} (hz : 0 < z.im) :
    eta z = cexp (2 * π * I * z / 24) *
      TauCeti.qPochhammerInf (cexp (2 * π * I * z)) (cexp (2 * π * I * z)) := by
  have hq : ‖cexp (2 * π * I * z)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z, hz⟩
  have ht := TauCeti.tprod_one_sub_pow_mul_eq hq 1
  simp only [mul_one] at ht
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.qPochhammerInf_def, ht]

/-- `qPochhammerInf` form of Ramanujan's First Theta Identity on `UpperHalfPlane`. -/
theorem inv_rogersRamanujan_sub_one_sub_qPochhammerInf (τ : UpperHalfPlane) :
    (rogersRamanujan τ)⁻¹ - 1 - rogersRamanujan τ =
      TauCeti.qPochhammerInf (cexp (2 * π * I * (τ : ℂ) / 5))
          (cexp (2 * π * I * (τ : ℂ) / 5)) /
        (cexp (2 * π * I * (τ : ℂ) / 5) *
          TauCeti.qPochhammerInf (cexp (2 * π * I * (5 * (τ : ℂ))))
            (cexp (2 * π * I * (5 * (τ : ℂ))))) := by
  let u : ℂ := cexp (2 * π * I * (τ : ℂ) / 5)
  have hu1 : ‖u‖ < 1 := by
    have him : 0 < ((τ : ℂ) / 5).im := by simpa using div_pos τ.im_pos (by norm_num : (0 : ℝ) < 5)
    simpa only [u, mul_div_assoc] using UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨(τ : ℂ) / 5, him⟩
  have hu5 : u ^ 5 = cexp (2 * π * I * (τ : ℂ)) := by
    dsimp only [u]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu25 : (cexp (2 * π * I * (τ : ℂ))) ^ 5 = cexp (2 * π * I * (5 * (τ : ℂ))) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h := QSeries.inv_rogersRamanujan_sub_one_sub (Complex.exp_ne_zero _) hu1
  dsimp only at h
  rwa [hu5, ← rogersRamanujan_eq_qPochhammerInf τ, hu25] at h

/-- **Ramanujan's First Theta Identity (Dedekind eta form on `UpperHalfPlane`)**:
$$r(\tau)^{-1} - 1 - r(\tau) = \frac{\eta(\tau / 5)}{\eta(5 \tau)}.$$ -/
theorem inv_rogersRamanujan_sub_one_sub (τ : UpperHalfPlane) :
    (rogersRamanujan τ)⁻¹ - 1 - rogersRamanujan τ =
      eta ((τ : ℂ) / 5) / eta (5 * (τ : ℂ)) := by
  have h1 : 0 < ((τ : ℂ) / 5).im := by simpa using div_pos τ.im_pos (by norm_num : (0 : ℝ) < 5)
  have h5 : 0 < (5 * (τ : ℂ)).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 5) τ.im_pos
  rw [inv_rogersRamanujan_sub_one_sub_qPochhammerInf τ, eta_eq_cexp_mul_qPochhammerInf h1,
    eta_eq_cexp_mul_qPochhammerInf h5, show 2 * π * I * ((τ : ℂ) / 5) = 2 * π * I * (τ : ℂ) / 5
      by ring]
  have hphase : cexp (2 * π * I * (τ : ℂ) / 5 / 24) / cexp (2 * π * I * (5 * (τ : ℂ)) / 24) =
      (cexp (2 * π * I * (τ : ℂ) / 5))⁻¹ := by
    rw [← Complex.exp_sub, ← Complex.exp_neg]; congr 1; ring
  have hq5_ne : TauCeti.qPochhammerInf (cexp (2 * π * I * (5 * (τ : ℂ))))
      (cexp (2 * π * I * (5 * (τ : ℂ)))) ≠ 0 := by
    have h := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨5 * (τ : ℂ), h5⟩
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h h
  rw [mul_div_mul_comm, hphase]; field_simp [Complex.exp_ne_zero _, hq5_ne]

/-- `qPochhammerInf` form of Ramanujan's Fifth-Power Theta Identity on `UpperHalfPlane`. -/
theorem inv_rogersRamanujan_pow_five_sub_qPochhammerInf (τ : UpperHalfPlane) :
    (rogersRamanujan τ ^ 5)⁻¹ - 11 - rogersRamanujan τ ^ 5 =
      TauCeti.qPochhammerInf (cexp (2 * π * I * (τ : ℂ))) (cexp (2 * π * I * (τ : ℂ))) ^ 6 /
        (cexp (2 * π * I * (τ : ℂ)) *
          TauCeti.qPochhammerInf (cexp (2 * π * I * (5 * (τ : ℂ))))
            (cexp (2 * π * I * (5 * (τ : ℂ)))) ^ 6) := by
  have hu5 : cexp (2 * π * I * (τ : ℂ) / 5) ^ 5 = cexp (2 * π * I * (τ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq5 : cexp (2 * π * I * (τ : ℂ)) ^ 5 = cexp (2 * π * I * (5 * (τ : ℂ))) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h := QSeries.inv_rogersRamanujan_pow_five_sub hu5 (Complex.exp_ne_zero _)
    (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  dsimp only at h
  rwa [← rogersRamanujan_eq_qPochhammerInf τ, hq5] at h

/-- **Ramanujan's Fifth-Power Theta Identity (Dedekind eta form on `UpperHalfPlane`)**:
$$(r(\tau)^5)^{-1} - 11 - r(\tau)^5 = \left(\frac{\eta(\tau)}{\eta(5 \tau)}\right)^6.$$ -/
theorem inv_rogersRamanujan_pow_five_sub (τ : UpperHalfPlane) :
    (rogersRamanujan τ ^ 5)⁻¹ - 11 - rogersRamanujan τ ^ 5 =
      (eta (τ : ℂ) / eta (5 * (τ : ℂ))) ^ 6 := by
  have h5 : 0 < (5 * (τ : ℂ)).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 5) τ.im_pos
  rw [inv_rogersRamanujan_pow_five_sub_qPochhammerInf τ, eta_eq_cexp_mul_qPochhammerInf τ.im_pos,
    eta_eq_cexp_mul_qPochhammerInf h5, mul_div_mul_comm, mul_pow]
  have hphase : (cexp (2 * π * I * (τ : ℂ) / 24) / cexp (2 * π * I * (5 * (τ : ℂ)) / 24)) ^ 6 =
      (cexp (2 * π * I * (τ : ℂ)))⁻¹ := by
    rw [← Complex.exp_sub, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hq5_ne : TauCeti.qPochhammerInf (cexp (2 * π * I * (5 * (τ : ℂ))))
      (cexp (2 * π * I * (5 * (τ : ℂ)))) ^ 6 ≠ 0 := by
    have h := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨5 * (τ : ℂ), h5⟩
    exact pow_ne_zero 6 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h h)
  rw [hphase, div_pow]; field_simp [Complex.exp_ne_zero _, hq5_ne]

/-- Nonvanishing of the icosahedral denominator $r(\tau)^{10} + 11 r(\tau)^5 - 1$ on
`UpperHalfPlane`. -/
theorem rogersRamanujan_pow_ten_add_eleven_ne_zero (τ : UpperHalfPlane) :
    rogersRamanujan τ ^ 10 + 11 * rogersRamanujan τ ^ 5 - 1 ≠ 0 := by
  intro h0
  have hzero : (rogersRamanujan τ ^ 5)⁻¹ - 11 - rogersRamanujan τ ^ 5 = 0 := by
    have hrew : (rogersRamanujan τ ^ 5)⁻¹ - 11 - rogersRamanujan τ ^ 5 =
        -(rogersRamanujan τ ^ 10 + 11 * rogersRamanujan τ ^ 5 - 1) / rogersRamanujan τ ^ 5 := by
      field_simp [rogersRamanujan_ne_zero τ]; ring
    rw [hrew, h0, neg_zero, zero_div]
  rw [inv_rogersRamanujan_pow_five_sub τ] at hzero
  have h5 : 0 < (5 * (τ : ℂ)).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 5) τ.im_pos
  exact pow_ne_zero 6 (div_ne_zero (eta_ne_zero τ.im_pos) (eta_ne_zero h5)) hzero

/-- Modular $T$-transformation of `ModularForm.rogersRamanujan`:
$r(T \cdot \tau) = e^{2\pi i / 5} r(\tau)$. -/
theorem rogersRamanujan_T_smul (τ : UpperHalfPlane) :
    rogersRamanujan (ModularGroup.T • τ) =
      cexp (2 * π * I / 5) * rogersRamanujan τ := by
  have hq : cexp (2 * π * I * (((ModularGroup.T • τ : UpperHalfPlane) : ℂ))) =
      cexp (2 * π * I * (τ : ℂ)) := by
    rw [ModularGroup.coe_T_smul, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I,
      mul_one]
  have hu : cexp (2 * π * I * (((ModularGroup.T • τ : UpperHalfPlane) : ℂ)) / 5) =
      cexp (2 * π * I / 5) * cexp (2 * π * I * (τ : ℂ) / 5) := by
    rw [ModularGroup.coe_T_smul, ← Complex.exp_add]; congr 1; ring
  rw [rogersRamanujan_eq_qPochhammerInf (ModularGroup.T • τ), rogersRamanujan_eq_qPochhammerInf τ,
    hq, hu, mul_assoc]

/-- Translation law $r(\tau + 1) = e^{2\pi i / 5} r(\tau)$ on `UpperHalfPlane`. -/
theorem rogersRamanujan_add_one (τ : UpperHalfPlane) :
    rogersRamanujan ⟨(τ : ℂ) + 1, by simp [τ.im_pos]⟩ =
      cexp (2 * π * I / 5) * rogersRamanujan τ := by
  have heq : (⟨(τ : ℂ) + 1, by simp [τ.im_pos]⟩ : UpperHalfPlane) = ModularGroup.T • τ :=
    UpperHalfPlane.ext (ModularGroup.coe_T_smul τ).symm
  rw [heq, rogersRamanujan_T_smul]

private lemma two_cos_pi_div_five_eq_golden :
    cexp (π * I / 5) + (cexp (π * I / 5))⁻¹ = ((1 + Real.sqrt 5) / 2 : ℂ) := by
  let ω : ℂ := cexp (π * I / 5)
  have hω5 : ω ^ 5 = -1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    rw [show ((5 : ℕ) : ℂ) * (π * I / 5) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_ne_neg1 : ω + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hrew : (π : ℂ) * I / 5 = ((π / 5 : ℝ) : ℂ) * I := by push_cast; ring
    dsimp only [ω] at him
    rw [hrew, Complex.exp_mul_I, Complex.add_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_I_im, Complex.sin_ofReal_re, Complex.one_im, Complex.zero_im] at him
    have hsin : 0 < Real.sin (π / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hcyclo : ω ^ 4 - ω ^ 3 + ω ^ 2 - ω + 1 = 0 := by
    refine mul_left_cancel₀ hω_ne_neg1 ?_
    rw [mul_zero, show (ω + 1) * (ω ^ 4 - ω ^ 3 + ω ^ 2 - ω + 1) = ω ^ 5 + 1 by ring, hω5]
    ring
  let c_real : ℝ := 2 * Real.cos (π / 5)
  have hc_eq : ω + ω⁻¹ = (c_real : ℂ) := by
    dsimp only [ω, c_real]
    rw [← Complex.exp_neg, show (π : ℂ) * I / 5 = ((π / 5 : ℝ) : ℂ) * I by push_cast; ring,
      show -(((π / 5 : ℝ) : ℂ) * I) = ((-(π / 5) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hquad_c : (c_real : ℂ) ^ 2 - (c_real : ℂ) - 1 = 0 := by
    rw [← hc_eq]
    have hmul : ω ^ 2 * ((ω + ω⁻¹) ^ 2 - (ω + ω⁻¹) - 1) = ω ^ 4 - ω ^ 3 + ω ^ 2 - ω + 1 := by
      field_simp [hω0]; ring
    exact (mul_eq_zero.mp (hmul.trans hcyclo)).resolve_left (pow_ne_zero 2 hω0)
  have hquad_r : c_real ^ 2 - c_real - 1 = 0 := by exact_mod_cast hquad_c
  have hc_pos : 0 < c_real := by
    dsimp only [c_real]
    have hcos : 0 < Real.cos (π / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  have h2c : (2 * c_real - 1) ^ 2 = 5 := by nlinarith
  have h2c_pos : 0 < 2 * c_real - 1 := by nlinarith
  have hc_val : c_real = (1 + Real.sqrt 5) / 2 := by
    have hsq : Real.sqrt 5 = 2 * c_real - 1 := by rw [← h2c, Real.sqrt_sq h2c_pos.le]
    linarith
  rw [hc_eq, hc_val]; push_cast; rfl

private lemma omega_coeff_identities :
    let ω : ℂ := cexp (π * I / 5)
    let ζ : ℂ := cexp (-2 * π * I / 5)
    let φ : ℂ := (1 + Real.sqrt 5) / 2
    ω⁻¹ * (1 - ζ) = ω ^ (-2 : ℤ) * (ω - ω⁻¹) ∧
      ω⁻¹ * (ζ ^ 2 - ζ⁻¹) = -(ω ^ (-2 : ℤ) * (ω - ω⁻¹)) * φ ∧
      1 - ζ ^ 2 = ω ^ (-2 : ℤ) * (ω - ω⁻¹) * φ ∧
      (ζ ^ 2) ^ 2 - (ζ ^ 2)⁻¹ = ω ^ (-2 : ℤ) * (ω - ω⁻¹) ∧
      ω ^ (-2 : ℤ) * (ω - ω⁻¹) ≠ 0 := by
  intro ω ζ φ
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hω5 : ω ^ 5 = -1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    rw [show ((5 : ℕ) : ℂ) * (π * I / 5) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  have hζ_eq : ζ = (ω ^ 2)⁻¹ := by
    dsimp only [ζ, ω]; rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hφ_eq : ω + ω⁻¹ = φ := two_cos_pi_div_five_eq_golden
  have hw_m2 : ω ^ (-2 : ℤ) = (ω ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hdiff_ne : ω - ω⁻¹ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    dsimp only [ω] at him
    rw [← Complex.exp_neg, show (π : ℂ) * I / 5 = ((π / 5 : ℝ) : ℂ) * I by push_cast; ring,
      show -(((π / 5 : ℝ) : ℂ) * I) = ((-(π / 5) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg] at him
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_neg, Complex.neg_re, zero_add, Complex.zero_im] at him
    have hsin : 0 < Real.sin (π / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  refine ⟨?_, ?_, ?_, ?_, mul_ne_zero (zpow_ne_zero _ hω0) hdiff_ne⟩
  · rw [hζ_eq, hw_m2]; field_simp [hω0]
  · refine mul_left_cancel₀ (pow_ne_zero 5 hω0) ?_
    rw [hζ_eq, hw_m2, ← hφ_eq]; field_simp [hω0]
    linear_combination (1 - ω) * hω5
  · rw [hζ_eq, hw_m2, ← hφ_eq]; field_simp [hω0]; ring
  · refine mul_left_cancel₀ (pow_ne_zero 8 hω0) ?_
    rw [hζ_eq, hw_m2]; field_simp [hω0]
    linear_combination (1 - ω ^ 7) * hω5

private lemma siegel_S_dissection_aux (τ : UpperHalfPlane) :
    let φ : ℂ := (1 + Real.sqrt 5) / 2
    φ + rogersRamanujan τ ≠ 0 ∧
      rogersRamanujan (ModularGroup.S • τ) =
        (1 - φ * rogersRamanujan τ) / (φ + rogersRamanujan τ) := by
  intro φ
  let z : ℂ := (τ : ℂ) / 5
  have hz : 0 < z.im := by simpa [z] using div_pos τ.im_pos (by norm_num : (0 : ℝ) < 5)
  have hscale : 5 * (((ModularGroup.S • τ : UpperHalfPlane) : ℂ)) = -1 / z := by
    rw [ModularGroup.coe_S_smul]; dsimp only [z]; field_simp [UpperHalfPlane.ne_zero τ]
  let p : ℂ := cexp (2 * π * I * z)
  let q : ℂ := cexp (2 * π * I * (τ : ℂ))
  have hp : ‖p‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z, hz⟩
  have hp5 : p ^ 5 = q := by
    dsimp only [p, q, z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  let ω : ℂ := cexp (π * I / 5)
  let ζ : ℂ := cexp (-2 * π * I / 5)
  obtain ⟨hζ5, _, hζ0, _⟩ := fifth_root_unity_props
  have hζ2_5 : (ζ ^ 2) ^ 5 = 1 := by rw [← pow_mul, mul_comm 2 5, pow_mul, hζ5, one_pow]
  obtain ⟨hc1, hc2, hc3, hc4, hK_ne⟩ := omega_coeff_identities
  let K : ℂ := ω ^ (-2 : ℤ) * (ω - ω⁻¹)
  let A : ℂ := TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5)
  let B : ℂ := p * (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hA_ne : A ≠ 0 := mul_ne_zero (qPochhammerInf_pow_ne_zero hq1 two_pos (by decide))
    (qPochhammerInf_pow_ne_zero hq1 (by decide) (by decide))
  have hpp_ne : TauCeti.qPochhammerInf p p ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hp hp
  have hq5_ne : TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
    qPochhammerInf_pow_ne_zero hq1 (by decide) (by decide)
  have hr_BA : B / A = rogersRamanujan τ := by
    rw [rogersRamanujan_eq_qPochhammerInf τ]
    dsimp only [B, A, p, z, q]; rw [mul_div_assoc (2 * π * I)]; ring
  have hsiegel : ∀ (m : ℕ) (w : ℂ), w ≠ 0 →
      cexp (2 * π * I * (-(m / 5 : ℝ))) = w →
      TauCeti.ModularForm.siegelFunction ![0, -(m / 5 : ℝ)] z * TauCeti.qPochhammerInf p p =
        -cexp (π * I * bernoulliFun 2 0 * z) * cexp (π * I * (m / 5 : ℝ)) *
          ((1 - w) * TauCeti.qPochhammerInf (w * p) p *
            TauCeti.qPochhammerInf (w⁻¹ * p) p * TauCeti.qPochhammerInf p p) := by
    intro m w hw0 hw
    rw [TauCeti.ModularForm.siegelFunction_eq_qTheta]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_zero, zero_mul, zero_add, zero_sub, Complex.ofReal_neg]
    rw [show π * I * -((m / 5 : ℝ) : ℂ) * -1 = π * I * (m / 5 : ℝ) by push_cast; ring,
      show cexp (2 * π * I * -((m / 5 : ℝ) : ℂ)) = w by simpa using hw,
      TauCeti.qTheta_eq_qPochhammerInf_mul hp w, TauCeti.qPochhammerInf_eq_mul_shift hp w,
      mul_comm p w⁻¹]; ring
  have hp_pows : p ^ 10 = q ^ 2 ∧ p ^ 15 = q ^ 3 ∧ p ^ 20 = q ^ 4 ∧ p ^ 25 = q ^ 5 :=
    ⟨by rw [← hp5]; ring, by rw [← hp5]; ring, by rw [← hp5]; ring, by rw [← hp5]; ring⟩
  rcases hp_pows with ⟨hp10, hp15, hp20, hp25⟩
  have hg1 := hsiegel 1 ζ hζ0 (by dsimp [ζ]; congr 1; push_cast; ring)
  have hg2 := hsiegel 2 (ζ ^ 2) (pow_ne_zero 2 hζ0)
    (by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring)
  rw [QSeries.qPochhammerInf_five_dissection hp hζ5, hp5, hp10, hp15, hp20, hp25] at hg1
  rw [QSeries.qPochhammerInf_five_dissection hp hζ2_5, hp5, hp10, hp15, hp20, hp25] at hg2
  simp only [Nat.cast_one] at hg1
  simp only [Nat.cast_ofNat] at hg2
  have hexp_ω1 : cexp (π * I * ((1 / 5 : ℝ) : ℂ)) = ω := by dsimp [ω]; congr 1; push_cast; ring
  have hexp_ω2 : cexp (π * I * ((2 / 5 : ℝ) : ℂ)) = ω ^ 2 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hg2_ne : TauCeti.ModularForm.siegelFunction ![0, -(2 / 5 : ℝ)] z ≠ 0 := by
    refine TauCeti.ModularForm.siegelFunction_ne_zero (fun s hs ↦ ?_) hz
    have h1 : -(2 / 5 : ℝ) = (s 1 : ℝ) := by simpa using congr_fun hs 1
    have h5 : (-2 : ℤ) = 5 * s 1 := by exact_mod_cast (by linarith : (-2 : ℝ) = 5 * (s 1 : ℝ))
    omega
  let Phase : ℂ := -cexp (π * I * bernoulliFun 2 0 * z) * ω ^ 2 *
    TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) * K * A
  have hPhase_ne : Phase ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
      (pow_ne_zero 2 (Complex.exp_ne_zero _))) hq5_ne) hK_ne) hA_ne
  have hg2_fac : TauCeti.ModularForm.siegelFunction ![0, -(2 / 5 : ℝ)] z *
      TauCeti.qPochhammerInf p p = Phase * (φ + rogersRamanujan τ) := by
    rw [hg2, hexp_ω2, ← hr_BA]
    have hlin : (1 - ζ ^ 2) * A + ((ζ ^ 2) ^ 2 - (ζ ^ 2)⁻¹) * B = K * A * (φ + B / A) := by
      rw [show 1 - ζ ^ 2 = K * φ from hc3, show (ζ ^ 2) ^ 2 - (ζ ^ 2)⁻¹ = K from hc4]
      field_simp [hA_ne]
    dsimp only [Phase, A, B] at hlin ⊢
    linear_combination (-cexp (π * I * bernoulliFun 2 0 * z) * ω ^ 2 *
      TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) * hlin
  have hden_ne : φ + rogersRamanujan τ ≠ 0 :=
    right_ne_zero_of_mul (hg2_fac ▸ mul_ne_zero hg2_ne hpp_ne)
  have hg1_fac : TauCeti.ModularForm.siegelFunction ![0, -(1 / 5 : ℝ)] z *
      TauCeti.qPochhammerInf p p = Phase * (1 - φ * rogersRamanujan τ) := by
    rw [hg1, hexp_ω1, ← hr_BA]
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hlin : ω * ((1 - ζ) * A + (ζ ^ 2 - ζ⁻¹) * B) = ω ^ 2 * K * A * (1 - φ * (B / A)) := by
      have hm1 := congrArg (ω ^ 2 * ·) hc1
      have hm2 := congrArg (ω ^ 2 * ·) hc2
      dsimp only [K] at hm1 hm2 ⊢
      have hm1' : ω * (1 - ζ) = ω ^ 2 * K := by
        calc ω * (1 - ζ) = ω ^ 2 * (ω⁻¹ * (1 - ζ)) := by field_simp [hω0]
          _ = ω ^ 2 * K := hm1
      have hm2' : ω * (ζ ^ 2 - ζ⁻¹) = -(ω ^ 2 * K * φ) := by
        calc ω * (ζ ^ 2 - ζ⁻¹) = ω ^ 2 * (ω⁻¹ * (ζ ^ 2 - ζ⁻¹)) := by field_simp [hω0]
          _ = ω ^ 2 * (-K * φ) := hm2
          _ = -(ω ^ 2 * K * φ) := by ring
      calc ω * ((1 - ζ) * A + (ζ ^ 2 - ζ⁻¹) * B)
          = (ω * (1 - ζ)) * A + (ω * (ζ ^ 2 - ζ⁻¹)) * B := by ring
        _ = (ω ^ 2 * K) * A + (-(ω ^ 2 * K * φ)) * B := by rw [hm1', hm2']
        _ = ω ^ 2 * K * A * (1 - φ * (B / A)) := by field_simp [hA_ne]; ring
    dsimp only [Phase, A, B] at hlin ⊢
    linear_combination (-cexp (π * I * bernoulliFun 2 0 * z) *
      TauCeti.qPochhammerInf (q ^ 5) (q ^ 5)) * hlin
  refine ⟨hden_ne, ?_⟩
  rw [rogersRamanujan_eq_siegelFunction_div (ModularGroup.S • τ), hscale,
    TauCeti.ModularForm.siegelFunction_apply_neg_one_div ![1 / 5, 0] hz,
    TauCeti.ModularForm.siegelFunction_apply_neg_one_div ![2 / 5, 0] hz]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [mul_div_mul_left _ _ (neg_ne_zero.mpr Complex.I_ne_zero),
    ← mul_div_mul_right _ _ hpp_ne, hg1_fac, hg2_fac, mul_div_mul_left _ _ hPhase_ne]

/-- Nonvanishing of $\varphi + r(\tau)$ across the upper half-plane, where
$\varphi = (1 + \sqrt{5}) / 2$. -/
theorem goldenRatio_add_rogersRamanujan_ne_zero (τ : UpperHalfPlane) :
    (((1 + Real.sqrt 5) / 2 : ℂ) + rogersRamanujan τ) ≠ 0 :=
  (siegel_S_dissection_aux τ).1

/-- **Modular $S$-transformation of `ModularForm.rogersRamanujan`**:
$$r(S \cdot \tau) = \frac{1 - \varphi \, r(\tau)}{\varphi + r(\tau)}, \qquad
  \varphi = \frac{1 + \sqrt{5}}{2}.$$ -/
theorem rogersRamanujan_S_smul (τ : UpperHalfPlane) :
    rogersRamanujan (ModularGroup.S • τ) =
      (1 - ((1 + Real.sqrt 5) / 2 : ℂ) * rogersRamanujan τ) /
        (((1 + Real.sqrt 5) / 2 : ℂ) + rogersRamanujan τ) :=
  (siegel_S_dissection_aux τ).2

/-- Explicit inversion law $r(-1 / \tau) = (1 - \varphi r(\tau)) / (\varphi + r(\tau))$ on
`UpperHalfPlane`. -/
theorem rogersRamanujan_neg_one_div (τ : UpperHalfPlane) :
    rogersRamanujan
        ⟨-1 / (τ : ℂ), by simpa only [neg_div, one_div, inv_neg] using im_inv_neg_coe_pos τ⟩ =
      (1 - ((1 + Real.sqrt 5) / 2 : ℂ) * rogersRamanujan τ) /
        (((1 + Real.sqrt 5) / 2 : ℂ) + rogersRamanujan τ) := by
  have heq :
      (⟨-1 / (τ : ℂ), by simpa only [neg_div, one_div, inv_neg] using im_inv_neg_coe_pos τ⟩ :
        UpperHalfPlane) = ModularGroup.S • τ :=
    UpperHalfPlane.ext (ModularGroup.coe_S_smul τ).symm
  rw [heq, rogersRamanujan_S_smul]

end ModularForm

namespace Real

/-- **Ramanujan's Evaluation of $R(e^{-2\pi})$**:
$$R(e^{-2\pi}) = \sqrt{\frac{5 + \sqrt{5}}{2}} - \frac{\sqrt{5} + 1}{2}.$$ -/
theorem rogersRamanujanCF_exp_neg_two_pi :
    rogersRamanujanCF (Real.exp (-2 * Real.pi)) =
      Real.sqrt ((5 + Real.sqrt 5) / 2) - (Real.sqrt 5 + 1) / 2 := by
  have hI_S : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [ModularGroup.coe_S_smul, UpperHalfPlane.coe_I]
    exact mul_right_cancel₀ Complex.I_ne_zero
      (by rw [div_mul_cancel₀ _ Complex.I_ne_zero, Complex.I_mul_I])
  have hI_im : ModularForm.rogersRamanujan UpperHalfPlane.I =
      (rogersRamanujanCF (Real.exp (-2 * Real.pi)) : ℂ) := by
    have heq : UpperHalfPlane.I = ⟨Complex.I * (1 : ℝ), by simp⟩ :=
      UpperHalfPlane.ext (by simp)
    rw [heq, ModularForm.rogersRamanujan_imagAxis one_pos, mul_one]
  have hS := ModularForm.rogersRamanujan_S_smul UpperHalfPlane.I
  rw [hI_S, hI_im] at hS
  set R : ℝ := rogersRamanujanCF (Real.exp (-2 * Real.pi))
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hR_pos : 0 < R := rogersRamanujanCF_pos (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
  have hden_c : (((1 + Real.sqrt 5) / 2 : ℂ) + (R : ℂ)) = ((φ + R : ℝ) : ℂ) := by
    dsimp only [φ]; push_cast; rfl
  have hnum_c : (1 - ((1 + Real.sqrt 5) / 2 : ℂ) * (R : ℂ)) = ((1 - φ * R : ℝ) : ℂ) := by
    dsimp only [φ]; push_cast; rfl
  rw [hden_c, hnum_c, ← Complex.ofReal_div] at hS
  have hreal : R = (1 - φ * R) / (φ + R) := Complex.ofReal_injective hS
  have hmul : R * (φ + R) = 1 - φ * R := by
    rw [eq_div_iff (by linarith : φ + R ≠ 0)] at hreal; exact hreal
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : (R + φ) ^ 2 = (5 + Real.sqrt 5) / 2 := by
    dsimp only [φ] at hmul ⊢; nlinarith
  have hsqrt : Real.sqrt ((5 + Real.sqrt 5) / 2) = R + φ := by
    rw [← hsq, Real.sqrt_sq (by linarith : 0 ≤ R + φ)]
  dsimp only [φ] at hsqrt; linarith

end Real
