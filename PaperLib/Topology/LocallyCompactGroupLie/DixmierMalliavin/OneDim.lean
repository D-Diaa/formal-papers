module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin.Lacunary
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# One-Dimensional Dixmier–Malliavin Kernel and Factorization Identity

This module establishes the one-dimensional analytic core of the Dixmier–Malliavin smooth
factorization theorem (`TopologicalGroup.exists_dixmierMalliavin_oneDim`). Given a radius
$\varepsilon > 0$ and a growth sequence $M : \mathbb{N} \to \mathbb{R}$ with $M_k \ge 1$, it
constructs a rapidly growing sequence $(a_n)$ with elementary symmetric coefficients $(c_k)$
satisfying $c_0 = 1$ and $c_k M_k \le 2^{-k}$ for $k \ge 1$, together with compactly supported
smooth kernels $\psi_0, \psi_1 \in C_c^\infty([-\varepsilon, \varepsilon], \mathbb{C})$ such that
every $u \in C^\infty(\mathbb{R}, \mathbb{C})$ with
$\|u^{(2k)}(t)\| \le M_k$ satisfies
$$
  u(0) = \int_{\mathbb{R}} \psi_0(t) \left(\sum_{k=0}^\infty c_k (-1)^k u^{(2k)}(t)\right) dt
    + \int_{\mathbb{R}} \psi_1(t)\,u(t)\,dt.
$$

## Main declarations

- `TopologicalGroup.exists_dixmierMalliavin_oneDim`: one-dimensional Dixmier–Malliavin
  factorization identity with prescribed support radius $\varepsilon > 0$ and derivative-growth
  envelope $M$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform Nat Real

namespace TopologicalGroup

section OneDimHelpers

/-! ### Elementary calculus helpers -/

private lemma iteratedDeriv_iteratedDeriv_eq (f : ℝ → ℂ) (k j : ℕ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (k + j) f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.add_assoc]

private lemma natCast_lt_infty (m : ℕ) : (m : WithTop ℕ∞) < ∞ :=
  WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)

private lemma natCast_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  (natCast_lt_infty m).le

private lemma contDiff_iteratedDeriv_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  rw [contDiff_iff_iteratedDeriv]
  refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩
  · rw [iteratedDeriv_iteratedDeriv_eq]
    exact hf.continuous_iteratedDeriv (m + j) (natCast_le_infty _)
  · rw [iteratedDeriv_iteratedDeriv_eq]
    exact hf.differentiable_iteratedDeriv (m + j) (natCast_lt_infty _)

private lemma iteratedDeriv_add_of_contDiff {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    iteratedDeriv m (fun t ↦ f t + g t) = fun t ↦ iteratedDeriv m f t + iteratedDeriv m g t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext t
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ, iteratedDeriv_succ]
    exact deriv_add (hf.differentiable_iteratedDeriv m (natCast_lt_infty m) t)
      (hg.differentiable_iteratedDeriv m (natCast_lt_infty m) t)

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hf : HasCompactSupport f) (m : ℕ) :
    HasCompactSupport (iteratedDeriv m f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma integrable_exp_neg_half_abs : Integrable (fun t : ℝ ↦ Real.exp (-|t| / 2)) := by
  have h := (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs
    (by norm_num : (0 : ℝ) < 1 / 2) 0).norm
  refine h.congr (.of_forall fun t ↦ ?_)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  congr 1; ring

private lemma summable_of_le_half_pow {f : ℕ → ℝ} {C : ℝ} (hnn : ∀ k, 0 ≤ f k)
    (h1 : ∀ k, 1 ≤ k → f k ≤ C * (1 / 2 : ℝ) ^ k) : Summable f := by
  rw [← summable_nat_add_iff 1]
  have hgeo : Summable fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ (k + 1) := by
    have h := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (C * (1 / 2 : ℝ))
    refine h.congr fun k ↦ ?_
    rw [pow_succ']; ring
  exact hgeo.of_nonneg_of_le (fun k ↦ hnn (k + 1)) fun k ↦ h1 (k + 1) (Nat.succ_pos k)

private lemma summable_exp_dom_integral {c B : ℕ → ℝ} {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hcB : ∀ k, 1 ≤ k → c k * B k ≤ (1 / 2 : ℝ) ^ k)
    {F : ℕ → ℝ → ℂ} (hF_int : ∀ k, Integrable (F k))
    (hF_bd : ∀ k t, ‖F k t‖ ≤ c k * B k * M0 * Real.exp (-|t| / 2)) :
    Summable fun k : ℕ ↦ ∫ t : ℝ, ‖F k t‖ := by
  refine summable_of_le_half_pow (C := M0 * ∫ t : ℝ, Real.exp (-|t| / 2))
    (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k hk ↦ ?_
  calc (∫ t : ℝ, ‖F k t‖)
      ≤ ∫ t : ℝ, (c k * B k * M0) * Real.exp (-|t| / 2) :=
        integral_mono (hF_int k).norm (integrable_exp_neg_half_abs.const_mul _) (hF_bd k)
    _ = (c k * B k * M0) * ∫ t : ℝ, Real.exp (-|t| / 2) := integral_const_mul _ _
    _ ≤ ((1 / 2 : ℝ) ^ k * M0) * ∫ t : ℝ, Real.exp (-|t| / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hcB k hk) hM0)
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    _ = (M0 * ∫ t : ℝ, Real.exp (-|t| / 2)) * (1 / 2 : ℝ) ^ k := by ring

private lemma summable_exp_dom_coeff_integral {c B : ℕ → ℝ} {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hc_nn : ∀ k, 0 ≤ c k) (hcB : ∀ k, 1 ≤ k → c k * B k ≤ (1 / 2 : ℝ) ^ k)
    {F : ℕ → ℝ → ℂ} (hF_int : ∀ k, Integrable (F k))
    (hF_bd : ∀ k t, ‖F k t‖ ≤ B k * M0 * Real.exp (-|t| / 2)) :
    Summable fun k : ℕ ↦ (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, F k t := by
  refine Summable.of_norm ?_
  refine summable_of_le_half_pow (C := M0 * ∫ t : ℝ, Real.exp (-|t| / 2))
    (fun _ ↦ norm_nonneg _) fun k hk ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nn k),
    norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have hint_le : ‖∫ t : ℝ, F k t‖ ≤ B k * M0 * ∫ t : ℝ, Real.exp (-|t| / 2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono (hF_int k).norm (integrable_exp_neg_half_abs.const_mul _) (hF_bd k)
  calc c k * ‖∫ t : ℝ, F k t‖
      ≤ c k * (B k * M0 * ∫ t : ℝ, Real.exp (-|t| / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (hc_nn k)
    _ = (c k * B k) * (M0 * ∫ t : ℝ, Real.exp (-|t| / 2)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ k * (M0 * ∫ t : ℝ, Real.exp (-|t| / 2)) :=
        mul_le_mul_of_nonneg_right (hcB k hk)
          (mul_nonneg hM0 (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    _ = (M0 * ∫ t : ℝ, Real.exp (-|t| / 2)) * (1 / 2 : ℝ) ^ k := by ring

/-! ### The infinite product multiplier `P` and its Fourier kernel `φ₀` -/

private noncomputable def multP (a : ℕ → ℝ) (ξ : ℝ) : ℝ :=
  ∑' k : ℕ, symCoeff a k * ((2 * π * ξ) ^ 2) ^ k

private lemma tendsto_prod_multP {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, (1 + (2 * π * ξ) ^ 2 / a m ^ 2)) atTop
      (𝓝 (multP a ξ)) :=
  tendsto_prod_one_add_div_sq ha0 ha2 ((2 * π * ξ) ^ 2)

private lemma prod_le_multP {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (N : ℕ) (ξ : ℝ) :
    (∏ m ∈ Finset.range N, (1 + (2 * π * ξ) ^ 2 / a m ^ 2)) ≤ multP a ξ := by
  have hmono : Monotone fun M : ℕ ↦ ∏ m ∈ Finset.range M, (1 + (2 * π * ξ) ^ 2 / a m ^ 2) := by
    intro M₁ M₂ hM
    dsimp only
    have hsub := Finset.range_mono hM
    have hsplit := Finset.prod_sdiff (f := fun m ↦ 1 + (2 * π * ξ) ^ 2 / a m ^ 2) hsub
    have h1 : 1 ≤ ∏ m ∈ Finset.range M₂ \ Finset.range M₁, (1 + (2 * π * ξ) ^ 2 / a m ^ 2) := by
      calc (1 : ℝ) = ∏ _m ∈ Finset.range M₂ \ Finset.range M₁, 1 := by simp
        _ ≤ ∏ m ∈ Finset.range M₂ \ Finset.range M₁, (1 + (2 * π * ξ) ^ 2 / a m ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun m _ ↦ by
            linarith [show (0 : ℝ) ≤ (2 * π * ξ) ^ 2 / a m ^ 2 by positivity]
    have hnn : 0 ≤ ∏ m ∈ Finset.range M₁, (1 + (2 * π * ξ) ^ 2 / a m ^ 2) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    nlinarith
  exact ge_of_tendsto (tendsto_prod_multP ha0 ha2 ξ)
    (eventually_atTop.mpr ⟨N, fun M hM ↦ hmono hM⟩)

private lemma one_le_multP {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (ξ : ℝ) : 1 ≤ multP a ξ := by
  simpa using prod_le_multP ha0 ha2 0 ξ

private lemma multP_even (a : ℕ → ℝ) (ξ : ℝ) : multP a (-ξ) = multP a ξ := by
  simp [multP]

private lemma continuous_multP {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) :
    Continuous (multP a) := by
  refine continuous_iff_continuousAt.mpr fun ξ₀ ↦ ?_
  let R : ℝ := |ξ₀| + 1
  have hsum_R : Summable fun k : ℕ ↦ symCoeff a k * ((2 * π * R) ^ 2) ^ k := by
    have h := summable_symCoeff_mul_pow ha0 ha2 ((2 * π * R) ^ 2)
    rwa [abs_of_nonneg (sq_nonneg (2 * π * R))] at h
  have hcont_on : ContinuousOn (multP a) (Metric.ball ξ₀ 1) := by
    refine ContinuousOn.congr (f := fun ξ ↦ ∑' k : ℕ, symCoeff a k * ((2 * π * ξ) ^ 2) ^ k) ?_
      (fun _ _ ↦ rfl)
    refine continuousOn_tsum (u := fun k ↦ symCoeff a k * ((2 * π * R) ^ 2) ^ k)
      (fun k ↦ (continuous_const.mul
        (((continuous_const.mul continuous_id).pow 2).pow k)).continuousOn)
      hsum_R fun k ξ hξ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (symCoeff_nonneg ha0 ha2 k),
      abs_of_nonneg (by positivity)]
    have hξ_le : |ξ| ≤ R := by
      have hd : |ξ - ξ₀| < 1 := by simpa [Real.dist_eq] using hξ
      have htri := abs_add_le (ξ - ξ₀) ξ₀
      rw [sub_add_cancel] at htri
      linarith
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k)
      (symCoeff_nonneg ha0 ha2 k)
    have h2π : 0 ≤ 2 * π := by positivity
    have h1 : |2 * π * ξ| ≤ 2 * π * R := by
      rw [abs_mul, abs_of_nonneg h2π]; exact mul_le_mul_of_nonneg_left hξ_le h2π
    rw [← sq_abs (2 * π * ξ)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

private lemma integrable_pow_mul_inv_multP {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (n : ℕ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ n • (((multP a ξ)⁻¹ : ℝ) : ℂ)) := by
  have hbase : Integrable (fun ξ : ℝ ↦ (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹) := by
    have hscale : Integrable (fun ξ : ℝ ↦ (1 + (2 * π / a 0 * ξ) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' (by have := lacunary_pos ha0 ha2 0; positivity)
    exact hscale.congr (.of_forall fun ξ ↦ by dsimp only; congr 1; ring)
  let K : ℝ := 1 + (∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2) / (2 * π) ^ (2 * n)
  refine (hbase.const_mul K).mono' ?_ (.of_forall fun ξ ↦ ?_)
  · have hcont : Continuous (fun ξ : ℝ ↦ ξ ^ n • (((multP a ξ)⁻¹ : ℝ) : ℂ)) :=
      (continuous_pow n).smul (Complex.continuous_ofReal.comp ((continuous_multP ha0 ha2).inv₀
        fun x ↦ (lt_of_lt_of_le zero_lt_one (one_le_multP ha0 ha2 x)).ne'))
    exact hcont.aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_multP ha0 ha2 ξ)))]
    have hP0 : (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2) ≤ multP a ξ := by
      simpa using prod_le_multP ha0 ha2 1 ξ
    have hP_pos : 0 < multP a ξ := lt_of_lt_of_le zero_lt_one (one_le_multP ha0 ha2 ξ)
    have hpos0 : 0 < 1 + (2 * π * ξ) ^ 2 / a 0 ^ 2 := by
      have := lacunary_pos ha0 ha2 0; positivity
    by_cases hξ1 : |ξ| ≤ 1
    · have hpow1 : |ξ| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg ξ) hξ1
      have hK1 : 1 ≤ K := by
        dsimp only [K]
        linarith [show (0 : ℝ) ≤ (∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2) / (2 * π) ^ (2 * n) by
          positivity]
      calc |ξ| ^ n * (multP a ξ)⁻¹
          ≤ 1 * (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹ :=
            mul_le_mul hpow1 (inv_anti₀ hpos0 hP0) (by positivity) zero_le_one
        _ ≤ K * (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hK1 (by positivity)
    · push Not at hξ1
      have hPn : (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2) *
          (∏ m ∈ Finset.Ico 1 (n + 1), (1 + (2 * π * ξ) ^ 2 / a m ^ 2)) ≤ multP a ξ := by
        have h := prod_le_multP ha0 ha2 (n + 1) ξ
        have hrng : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrng, Finset.prod_insert (by simp)] at h
        exact h
      have htail_ge : (2 * π * ξ) ^ (2 * n) / (∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2) ≤
          ∏ m ∈ Finset.Ico 1 (n + 1), (1 + (2 * π * ξ) ^ 2 / a m ^ 2) := by
        calc (2 * π * ξ) ^ (2 * n) / (∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2)
            = ∏ m ∈ Finset.Ico 1 (n + 1), ((2 * π * ξ) ^ 2 / a m ^ 2) := by
              rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
              simp [pow_mul]
          _ ≤ ∏ m ∈ Finset.Ico 1 (n + 1), (1 + (2 * π * ξ) ^ 2 / a m ^ 2) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ by linarith
      have hprod_a_pos : 0 < ∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2 :=
        Finset.prod_pos fun m _ ↦ pow_pos (lacunary_pos ha0 ha2 m) 2
      have hξ_pow : |ξ| ^ n ≤ |ξ| ^ (2 * n) := pow_le_pow_right₀ hξ1.le (by omega)
      have h2n_eq : (2 * π * ξ) ^ (2 * n) = (2 * π) ^ (2 * n) * |ξ| ^ (2 * n) := by
        rw [mul_pow, pow_mul, pow_mul, ← sq_abs ξ, ← pow_mul, ← pow_mul]
      have hP_lb : (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2) *
          ((2 * π) ^ (2 * n) * |ξ| ^ (2 * n) / (∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2)) ≤
            multP a ξ := by
        rw [← h2n_eq]
        exact (mul_le_mul_of_nonneg_left htail_ge hpos0.le).trans hPn
      have hinv_le : |ξ| ^ (2 * n) * (multP a ξ)⁻¹ ≤
          ((∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2) / (2 * π) ^ (2 * n)) *
            (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹ := by
        rw [mul_comm, inv_mul_le_iff₀ hP_pos]
        have hre : |ξ| ^ (2 * n) =
            ((∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2) / (2 * π) ^ (2 * n)) *
              (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹ *
              ((1 + (2 * π * ξ) ^ 2 / a 0 ^ 2) *
                ((2 * π) ^ (2 * n) * |ξ| ^ (2 * n) / (∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2))) := by
          have h1 : (2 * π) ^ (2 * n) ≠ 0 := by positivity
          have h2 : (∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2) ≠ 0 := hprod_a_pos.ne'
          have h3 : 1 + (2 * π * ξ) ^ 2 / a 0 ^ 2 ≠ 0 := hpos0.ne'
          field_simp
        rw [hre, mul_comm (multP a ξ)]
        exact mul_le_mul_of_nonneg_left hP_lb (by positivity)
      have hK2 : (∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2) / (2 * π) ^ (2 * n) ≤ K := by
        dsimp only [K]; linarith
      calc |ξ| ^ n * (multP a ξ)⁻¹
          ≤ |ξ| ^ (2 * n) * (multP a ξ)⁻¹ :=
            mul_le_mul_of_nonneg_right hξ_pow (by positivity)
        _ ≤ ((∏ m ∈ Finset.Ico 1 (n + 1), a m ^ 2) / (2 * π) ^ (2 * n)) *
              (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹ := hinv_le
        _ ≤ K * (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hK2 (by positivity)

private noncomputable def kernelPhi (a : ℕ → ℝ) : ℝ → ℂ :=
  𝓕 (fun ξ : ℝ ↦ (((multP a ξ)⁻¹ : ℝ) : ℂ))

private lemma contDiff_kernelPhi {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) :
    ContDiff ℝ ∞ (kernelPhi a) := by
  refine Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun n _ ↦ ?_
  refine (integrable_pow_mul_inv_multP ha0 ha2 n).norm.congr (.of_forall fun ξ ↦ ?_)
  simp

private lemma kernelPhi_even (a : ℕ → ℝ) (t : ℝ) : kernelPhi a (-t) = kernelPhi a t := by
  unfold kernelPhi
  rw [Real.fourier_eq', Real.fourier_eq']
  rw [← MeasureTheory.integral_neg_eq_self (fun ξ : ℝ ↦
    Complex.exp (↑(-2 * π * inner ℝ ξ t) * Complex.I) • (((multP a ξ)⁻¹ : ℝ) : ℂ)) volume]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp [multP_even]

private lemma neg_one_pow_mul_iteratedDeriv_two_mul_kernelPhi {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (k : ℕ) (t : ℝ) :
    (-1 : ℂ) ^ k * iteratedDeriv (2 * k) (kernelPhi a) t =
      𝓕 (fun ξ : ℝ ↦ (((2 * π * ξ) ^ (2 * k) / multP a ξ : ℝ) : ℂ)) t := by
  have hit := congrFun (Real.iteratedDeriv_fourier (N := (⊤ : ℕ∞)) (n := 2 * k)
    (f := fun ξ : ℝ ↦ (((multP a ξ)⁻¹ : ℝ) : ℂ))
    (fun m _ ↦ integrable_pow_mul_inv_multP ha0 ha2 m) le_top) t
  change (-1 : ℂ) ^ k * iteratedDeriv (2 * k) (𝓕 (fun ξ : ℝ ↦ (((multP a ξ)⁻¹ : ℝ) : ℂ))) t = _
  rw [hit, Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hpow : (-2 * (π : ℂ) * Complex.I * (ξ : ℂ)) ^ (2 * k) =
      (-1 : ℂ) ^ k * (2 * (π : ℂ) * (ξ : ℂ)) ^ (2 * k) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    congr 1
    calc (-2 * (π : ℂ) * Complex.I * (ξ : ℂ)) ^ 2
        = (2 * (π : ℂ) * (ξ : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = (2 * (π : ℂ) * (ξ : ℂ)) ^ 2 * (-1) := by rw [Complex.I_sq]
      _ = -1 * (2 * (π : ℂ) * (ξ : ℂ)) ^ 2 := by ring
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hpow, div_eq_mul_inv]
  calc (-1 : ℂ) ^ k *
        (Complex.exp (↑(-2 : ℝ) * (π : ℂ) * (inner ℝ ξ t : ℂ) * Complex.I) *
          ((-1 : ℂ) ^ k * (2 * (π : ℂ) * (ξ : ℂ)) ^ (2 * k) * (multP a ξ : ℂ)⁻¹))
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
          (Complex.exp (↑(-2 : ℝ) * (π : ℂ) * (inner ℝ ξ t : ℂ) * Complex.I) *
            ((2 * (π : ℂ) * (ξ : ℂ)) ^ (2 * k) * (multP a ξ : ℂ)⁻¹)) := by ring
    _ = _ := by rw [hsign, one_mul]

private lemma fourier_inv_lorentzian {r : ℝ} (hr : 0 < r) (t : ℝ) :
    𝓕 (fun ξ : ℝ ↦ (((1 + (2 * π * ξ) ^ 2 / r ^ 2)⁻¹ : ℝ) : ℂ)) t =
      ((r / 2 * Real.exp (-(r * |t|)) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun x ↦ ((r / 2 * Real.exp (-(r * |x|)) : ℝ) : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f := by
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(r * |x|))) := by
      have h := (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs hr 0).norm
      refine h.congr (.of_forall fun x ↦ ?_)
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (h1.const_mul (r / 2)).ofReal
  have hF : 𝓕 f = fun ξ : ℝ ↦ (((1 + (2 * π * ξ) ^ 2 / r ^ 2)⁻¹ : ℝ) : ℂ) := by
    ext ξ
    have h1 := TauCeti.fourier_exp_neg_mul_abs hr ξ
    have hsmul : f = fun x : ℝ ↦ ((r / 2 : ℝ) : ℂ) * (Real.exp (-(r * |x|)) : ℂ) := by
      ext x; simp [f]
    have hlin : 𝓕 (fun x : ℝ ↦ ((r / 2 : ℝ) : ℂ) * (Real.exp (-(r * |x|)) : ℂ)) ξ =
        ((r / 2 : ℝ) : ℂ) * 𝓕 (fun x : ℝ ↦ (Real.exp (-(r * |x|)) : ℂ)) ξ := by
      simp_rw [Real.fourier_eq', smul_eq_mul, mul_left_comm, integral_const_mul]
    rw [hsmul, hlin, h1]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hden0 : (r : ℂ) ^ 2 + (2 * (π : ℂ) * (ξ : ℂ)) ^ 2 ≠ 0 := by
      have hpos : (0 : ℝ) < r ^ 2 + (2 * π * ξ) ^ 2 := by positivity
      exact_mod_cast hpos.ne'
    have hden1 : (1 : ℂ) + (2 * (π : ℂ) * (ξ : ℂ)) ^ 2 / (r : ℂ) ^ 2 ≠ 0 := by
      have hpos : (0 : ℝ) < 1 + (2 * π * ξ) ^ 2 / r ^ 2 := by positivity
      exact_mod_cast hpos.ne'
    push_cast
    field_simp
  have hF_int : Integrable (𝓕 f) := by
    rw [hF]
    have hscale : Integrable (fun ξ : ℝ ↦ (1 + (2 * π / r * ξ) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' (by positivity)
    have hreal : Integrable (fun ξ : ℝ ↦ (1 + (2 * π * ξ) ^ 2 / r ^ 2)⁻¹) :=
      hscale.congr (.of_forall fun ξ ↦ by dsimp only; congr 1; ring)
    exact hreal.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) t
  rw [hF] at hinv
  have heven : 𝓕 (fun ξ : ℝ ↦ (((1 + (2 * π * ξ) ^ 2 / r ^ 2)⁻¹ : ℝ) : ℂ)) t =
      𝓕⁻ (fun ξ : ℝ ↦ (((1 + (2 * π * ξ) ^ 2 / r ^ 2)⁻¹ : ℝ) : ℂ)) t := by
    rw [Real.fourier_eq', Real.fourierInv_eq']
    rw [← MeasureTheory.integral_neg_eq_self (fun ξ : ℝ ↦
      Complex.exp (↑(2 * π * inner ℝ ξ t) * Complex.I) •
        (((1 + (2 * π * ξ) ^ 2 / r ^ 2)⁻¹ : ℝ) : ℂ)) volume]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp
  rw [heven]
  exact hinv

private lemma kernelPhi_eq_tsum_exp {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    {t : ℝ} (ht : t ≠ 0) :
    kernelPhi a t = ∑' n : ℕ, ((pfCoeff a n * (a n / 2) * Real.exp (-(a n * |t|)) : ℝ) : ℂ) := by
  let gN : ℕ → ℝ → ℂ := fun N ξ ↦
    (((∏ m ∈ Finset.range N, (1 + (2 * π * ξ) ^ 2 / a m ^ 2)⁻¹ : ℝ) : ℂ))
  have hgN_lim : Tendsto (fun N : ℕ ↦ 𝓕 (gN N) t) atTop (𝓝 (kernelPhi a t)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    unfold kernelPhi
    simp_rw [Real.fourier_eq']
    have hbase : Integrable (fun ξ : ℝ ↦ (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹) := by
      have hscale : Integrable (fun ξ : ℝ ↦ (1 + (2 * π / a 0 * ξ) ^ 2)⁻¹) :=
        integrable_inv_one_add_sq.comp_mul_left' (by have := lacunary_pos ha0 ha2 0; positivity)
      exact hscale.congr (.of_forall fun ξ ↦ by dsimp only; congr 1; ring)
    refine tendsto_integral_of_dominated_convergence (fun ξ ↦ (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2)⁻¹)
      (fun N ↦ by
        refine Continuous.aestronglyMeasurable ?_
        have hg_cont : Continuous (gN (N + 1)) := by
          dsimp only [gN]
          refine Complex.continuous_ofReal.comp (continuous_finsetProd _ fun m _ ↦ ?_)
          exact (continuous_const.add
            (((continuous_const.mul continuous_id).pow 2).div_const _)).inv₀ fun ξ ↦
              (by have := lacunary_pos ha0 ha2 m; positivity :
                0 < 1 + (2 * π * ξ) ^ 2 / a m ^ 2).ne'
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul
            continuous_const)).smul hg_cont)
      hbase (fun N ↦ Filter.Eventually.of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      dsimp only [gN]
      rw [Complex.norm_real, Real.norm_eq_abs, Finset.prod_inv_distrib,
        abs_of_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ by positivity))]
      have h1 : (1 + (2 * π * ξ) ^ 2 / a 0 ^ 2) ≤
          ∏ m ∈ Finset.range (N + 1), (1 + (2 * π * ξ) ^ 2 / a m ^ 2) := by
        have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
        rw [← Finset.mul_prod_erase (Finset.range (N + 1)) _ h0mem]
        have hge1 : 1 ≤
            ∏ m ∈ (Finset.range (N + 1)).erase 0, (1 + (2 * π * ξ) ^ 2 / a m ^ 2) := by
          calc (1 : ℝ) = ∏ _m ∈ (Finset.range (N + 1)).erase 0, 1 := by simp
            _ ≤ ∏ m ∈ (Finset.range (N + 1)).erase 0, (1 + (2 * π * ξ) ^ 2 / a m ^ 2) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun m _ ↦ by
                linarith [show (0 : ℝ) ≤ (2 * π * ξ) ^ 2 / a m ^ 2 by positivity]
        have hpos0 : 0 < 1 + (2 * π * ξ) ^ 2 / a 0 ^ 2 := by
          have := lacunary_pos ha0 ha2 0; positivity
        nlinarith
      exact inv_anti₀ (by have := lacunary_pos ha0 ha2 0; positivity) h1
    · refine tendsto_const_nhds.smul (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
      have hpos : multP a ξ ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_multP ha0 ha2 ξ)).ne'
      have hlim := ((tendsto_prod_multP ha0 ha2 ξ).inv₀ hpos).comp (tendsto_add_atTop_nat 1)
      refine hlim.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Finset.prod_inv_distrib]
  have hgN_pf : ∀ N : ℕ, 1 ≤ N →
      𝓕 (gN N) t = ∑' n : ℕ,
        if n < N then ((pfCoeffFin a N n * (a n / 2) * Real.exp (-(a n * |t|)) : ℝ) : ℂ)
        else 0 := by
    intro N hN
    have hfun : gN N = fun ξ : ℝ ↦
        ∑ n ∈ Finset.range N,
          (pfCoeffFin a N n : ℂ) * (((1 + (2 * π * ξ) ^ 2 / a n ^ 2)⁻¹ : ℝ) : ℂ) := by
      ext ξ
      dsimp only [gN]
      rw [prod_inv_one_add_div_sq_eq_sum_pfCoeffFin ha0 ha2 hN (sq_nonneg (2 * π * ξ))]
      push_cast
      rfl
    have hterm_int : ∀ n ∈ Finset.range N,
        Integrable (fun ξ : ℝ ↦
          Complex.exp (↑(-2 * π * inner ℝ ξ t) * Complex.I) •
            ((pfCoeffFin a N n : ℂ) * (((1 + (2 * π * ξ) ^ 2 / a n ^ 2)⁻¹ : ℝ) : ℂ))) := by
      intro n _
      have hscale : Integrable (fun ξ : ℝ ↦ (1 + (2 * π / a n * ξ) ^ 2)⁻¹) :=
        integrable_inv_one_add_sq.comp_mul_left' (by have := lacunary_pos ha0 ha2 n; positivity)
      have hbase : Integrable (fun ξ : ℝ ↦ (1 + (2 * π * ξ) ^ 2 / a n ^ 2)⁻¹) :=
        hscale.congr (.of_forall fun ξ ↦ by dsimp only; congr 1; ring)
      refine (hbase.const_mul |pfCoeffFin a N n|).mono' ?_ (.of_forall fun ξ ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        have hinv : Continuous (fun ξ : ℝ ↦ (((1 + (2 * π * ξ) ^ 2 / a n ^ 2)⁻¹ : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            ((continuous_const.add
              (((continuous_const.mul continuous_id).pow 2).div_const _)).inv₀ fun ξ ↦
                (by have := lacunary_pos ha0 ha2 n; positivity :
                  0 < 1 + (2 * π * ξ) ^ 2 / a n ^ 2).ne')
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul
            continuous_const)).smul (continuous_const.mul hinv)
      · have hpos_den : 0 < 1 + (2 * π * ξ) ^ 2 / a n ^ 2 := by
          have := lacunary_pos ha0 ha2 n; positivity
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hpos_den.le)]
    rw [hfun, Real.fourier_eq']
    simp_rw [Finset.smul_sum]
    rw [integral_finsetSum _ hterm_int]
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn; simp [not_lt.mpr hn])]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt : n < N := Finset.mem_range.mp hn
    simp only [hn_lt, ↓reduceIte]
    have hsm : (∫ ξ : ℝ, Complex.exp (↑(-2 * π * inner ℝ ξ t) * Complex.I) •
          ((pfCoeffFin a N n : ℂ) * (((1 + (2 * π * ξ) ^ 2 / a n ^ 2)⁻¹ : ℝ) : ℂ))) =
        (pfCoeffFin a N n : ℂ) *
          𝓕 (fun ξ : ℝ ↦ (((1 + (2 * π * ξ) ^ 2 / a n ^ 2)⁻¹ : ℝ) : ℂ)) t := by
      rw [Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [smul_eq_mul]; ring
    rw [hsm, fourier_inv_lorentzian (lacunary_pos ha0 ha2 n) t]
    push_cast; ring
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ,
        if n < N then ((pfCoeffFin a N n * (a n / 2) * Real.exp (-(a n * |t|)) : ℝ) : ℂ) else 0)
      atTop
      (𝓝 (∑' n : ℕ, ((pfCoeff a n * (a n / 2) * Real.exp (-(a n * |t|)) : ℝ) : ℂ))) := by
    have htabs : 0 < |t| := abs_pos.mpr ht
    have hdom : Summable fun n : ℕ ↦ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n * (1 / (2 * |t|)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left
        (3 / 2 : ℝ)).mul_right (1 / (2 * |t|))
    refine tendsto_tsum_of_dominated_convergence hdom (fun n ↦ ?_) ?_
    · have ht1 : Tendsto (fun N : ℕ ↦
          ((pfCoeffFin a N n * (a n / 2) * Real.exp (-(a n * |t|)) : ℝ) : ℂ)) atTop
          (𝓝 ((pfCoeff a n * (a n / 2) * Real.exp (-(a n * |t|)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (((tendsto_pfCoeffFin ha0 ha2 n).mul tendsto_const_nhds).mul tendsto_const_nhds)
      refine ht1.congr' ?_
      filter_upwards [eventually_gt_atTop n] with N hN
      simp [hN]
    · filter_upwards with N
      intro n
      by_cases hn : n < N
      · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hpos_n : 0 < a n := lacunary_pos ha0 ha2 n
        rw [abs_of_pos (half_pos hpos_n), abs_of_pos (Real.exp_pos _), mul_assoc]
        have hxe : a n / 2 * Real.exp (-(a n * |t|)) ≤ 1 / (2 * |t|) := by
          have h1 := pow_mul_exp_neg_le_factorial (x := a n * |t|)
            (mul_nonneg hpos_n.le htabs.le) 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact mul_le_mul (abs_pfCoeffFin_le ha0 ha2 hn) hxe (by positivity) (by positivity)
      · simp only [hn, ↓reduceIte, norm_zero]
        positivity
  exact tendsto_nhds_unique hgN_lim
    (hrhs_lim.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN; exact (hgN_pf N hN).symm))

/-! ### Derivatives of `kernelPhi` away from zero and vanishing of `P(-d²/dt²) φ₀` -/

private lemma norm_exp_term_le_of_gt {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    {δ y : ℝ} (hδ : 0 < δ) (hy : δ < y) (k n : ℕ) :
    ‖((pfCoeff a n * (a n / 2) * (-a n) ^ k * Real.exp (-(a n * y)) : ℝ) : ℂ)‖ ≤
      (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n * ((1 / 2 : ℝ) * ((k + 1)! : ℝ) / δ ^ (k + 1)) := by
  have hpos_n : 0 < a n := lacunary_pos ha0 ha2 n
  have hexp_le : Real.exp (-(a n * y)) ≤ Real.exp (-(a n * δ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpow_le : a n ^ (k + 1) * Real.exp (-(a n * δ)) ≤ ((k + 1)! : ℝ) / δ ^ (k + 1) := by
    have h1 := pow_mul_exp_neg_le_factorial (x := a n * δ) (by positivity) (k + 1)
    rw [mul_pow] at h1
    rw [le_div_iff₀ (pow_pos hδ (k + 1))]
    linarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_of_pos hpos_n, abs_of_pos (half_pos hpos_n), abs_of_pos (Real.exp_pos _)]
  have h2 : a n ^ (k + 1) * Real.exp (-(a n * y)) ≤ ((k + 1)! : ℝ) / δ ^ (k + 1) :=
    (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hpow_le
  calc |pfCoeff a n| * (a n / 2) * a n ^ k * Real.exp (-(a n * y))
      = |pfCoeff a n| * ((1 / 2 : ℝ) * (a n ^ (k + 1) * Real.exp (-(a n * y)))) := by
        rw [pow_succ]; ring
    _ ≤ ((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n) * ((1 / 2 : ℝ) * (((k + 1)! : ℝ) / δ ^ (k + 1))) :=
        mul_le_mul (abs_pfCoeff_le ha0 ha2 n) (mul_le_mul_of_nonneg_left h2 (by norm_num))
          (by positivity) (by positivity)
    _ = _ := by ring

private lemma iteratedDeriv_kernelPhi_of_pos {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv q (kernelPhi a) t =
      ∑' n : ℕ, ((pfCoeff a n * (a n / 2) * (-a n) ^ q * Real.exp (-(a n * t)) : ℝ) : ℂ) := by
  have hmain : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∀ s ∈ Set.Ioi δ,
      iteratedDeriv m (kernelPhi a) s =
        ∑' n : ℕ, ((pfCoeff a n * (a n / 2) * (-a n) ^ m * Real.exp (-(a n * s)) : ℝ) : ℂ) := by
    intro m
    induction m with
    | zero =>
      intro δ hδ s hs
      have hs0 : 0 < s := hδ.trans hs
      rw [iteratedDeriv_zero, kernelPhi_eq_tsum_exp ha0 ha2 hs0.ne']
      congr 1; ext n; rw [pow_zero, mul_one, abs_of_pos hs0]
    | succ m ih =>
      intro δ hδ s hs
      have hopen : IsOpen (Set.Ioi δ) := isOpen_Ioi
      have hev : iteratedDeriv m (kernelPhi a) =ᶠ[𝓝 s]
          fun y ↦ ∑' n : ℕ, ((pfCoeff a n * (a n / 2) * (-a n) ^ m *
            Real.exp (-(a n * y)) : ℝ) : ℂ) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun y hy ↦ ih δ hδ y hy
      rw [iteratedDeriv_succ, hev.deriv_eq]
      let g : ℕ → ℝ → ℂ := fun n y ↦
        ((pfCoeff a n * (a n / 2) * (-a n) ^ m * Real.exp (-(a n * y)) : ℝ) : ℂ)
      let g' : ℕ → ℝ → ℂ := fun n y ↦
        ((pfCoeff a n * (a n / 2) * (-a n) ^ (m + 1) * Real.exp (-(a n * y)) : ℝ) : ℂ)
      let u : ℕ → ℝ := fun n ↦
        (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n * ((1 / 2 : ℝ) * ((m + 2)! : ℝ) / δ ^ (m + 2))
      have hu : Summable u :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left
          (3 / 2 : ℝ)).mul_right ((1 / 2 : ℝ) * ((m + 2)! : ℝ) / δ ^ (m + 2))
      have hg_deriv : ∀ n y, y ∈ Set.Ioi δ → HasDerivAt (g n) (g' n y) y := by
        intro n y _
        have hlin : HasDerivAt (fun z : ℝ ↦ -(a n * z)) (-a n) y := by
          simpa [neg_mul] using (hasDerivAt_id y).const_mul (-a n)
        have hreal : HasDerivAt
            (fun z : ℝ ↦ pfCoeff a n * (a n / 2) * (-a n) ^ m * Real.exp (-(a n * z)))
            (pfCoeff a n * (a n / 2) * (-a n) ^ (m + 1) * Real.exp (-(a n * y))) y := by
          convert hlin.exp.const_mul (pfCoeff a n * (a n / 2) * (-a n) ^ m) using 1
          rw [pow_succ]; ring
        exact hreal.ofReal_comp
      have hg'_bound : ∀ n y, y ∈ Set.Ioi δ → ‖g' n y‖ ≤ u n :=
        fun n y hy ↦ norm_exp_term_le_of_gt ha0 ha2 hδ hy (m + 1) n
      have hg0 : Summable fun n ↦ g n s := by
        have hdom : Summable fun n : ℕ ↦
            (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n * ((1 / 2 : ℝ) * ((m + 1)! : ℝ) / δ ^ (m + 1)) :=
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left
            (3 / 2 : ℝ)).mul_right ((1 / 2 : ℝ) * ((m + 1)! : ℝ) / δ ^ (m + 1))
        exact hdom.of_norm_bounded fun n ↦ norm_exp_term_le_of_gt ha0 ha2 hδ hs m n
      exact (hasDerivAt_tsum_of_isPreconnected hu hopen isPreconnected_Ioi hg_deriv hg'_bound hs
        hg0 hs).deriv
  exact hmain q (t / 2) (half_pos ht) t (Set.mem_Ioi.mpr (by linarith))

private lemma norm_iteratedDeriv_kernelPhi_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) {ε : ℝ} (hε : 0 < ε) (q : ℕ) {t : ℝ} (ht : ε / 2 ≤ |t|) :
    ‖iteratedDeriv q (kernelPhi a) t‖ ≤
      2 * (4 / ε) ^ (q + 1) * ((q + 1)! : ℝ) * Real.exp (-|t| / 2) := by
  have hpos_case : ∀ s : ℝ, ε / 2 ≤ s →
      ‖iteratedDeriv q (kernelPhi a) s‖ ≤
        2 * (4 / ε) ^ (q + 1) * ((q + 1)! : ℝ) * Real.exp (-s / 2) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le (half_pos hε) hs
    rw [iteratedDeriv_kernelPhi_of_pos ha0 ha2 q hs0]
    let bound : ℕ → ℝ := fun n ↦
      (3 / 4 : ℝ) * (1 / 3 : ℝ) ^ n * ((4 / ε) ^ (q + 1) * ((q + 1)! : ℝ) * Real.exp (-s / 2))
    have hbd_sum : Summable bound :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left
        (3 / 4 : ℝ)).mul_right ((4 / ε) ^ (q + 1) * ((q + 1)! : ℝ) * Real.exp (-s / 2))
    have hterm : ∀ n : ℕ,
        ‖((pfCoeff a n * (a n / 2) * (-a n) ^ q * Real.exp (-(a n * s)) : ℝ) : ℂ)‖ ≤ bound n := by
      intro n
      have hpos_n : 0 < a n := lacunary_pos ha0 ha2 n
      have ha1 : 1 ≤ a n :=
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (lacunary_ge_two_pow ha0 ha2 n)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_of_pos hpos_n, abs_of_pos (half_pos hpos_n), abs_of_pos (Real.exp_pos _)]
      have hexp_split : Real.exp (-(a n * s)) =
          Real.exp (-(a n * s / 2)) * Real.exp (-(a n * s / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hhalf1 : Real.exp (-(a n * s / 2)) ≤ Real.exp (-(a n * (ε / 4))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hhalf2 : Real.exp (-(a n * s / 2)) ≤ Real.exp (-s / 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hfac := pow_mul_exp_neg_le_factorial (x := a n * (ε / 4)) (by positivity) (q + 1)
      have hpow_fac : a n ^ (q + 1) * Real.exp (-(a n * (ε / 4))) ≤
          (4 / ε) ^ (q + 1) * ((q + 1)! : ℝ) := by
        rw [mul_pow] at hfac
        have hpos_e : 0 < (ε / 4) ^ (q + 1) := by positivity
        rw [div_pow, mul_comm ((4 : ℝ) ^ (q + 1) / ε ^ (q + 1))]
        have hrew : ((4 : ℝ) ^ (q + 1) / ε ^ (q + 1)) = ((ε / 4) ^ (q + 1))⁻¹ := by
          rw [div_pow, inv_div]
        rw [hrew, ← div_eq_mul_inv, le_div_iff₀ hpos_e]
        linarith
      have hinner : (a n ^ (q + 1) * Real.exp (-(a n * s / 2))) * Real.exp (-(a n * s / 2)) ≤
          ((4 / ε) ^ (q + 1) * ((q + 1)! : ℝ)) * Real.exp (-s / 2) :=
        mul_le_mul ((mul_le_mul_of_nonneg_left hhalf1 (by positivity)).trans hpow_fac) hhalf2
          (Real.exp_pos _).le (by positivity)
      calc |pfCoeff a n| * (a n / 2) * a n ^ q * Real.exp (-(a n * s))
          = |pfCoeff a n| * ((1 / 2 : ℝ) *
              ((a n ^ (q + 1) * Real.exp (-(a n * s / 2))) * Real.exp (-(a n * s / 2)))) := by
            rw [hexp_split, pow_succ]; ring
        _ ≤ ((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n) *
              ((1 / 2 : ℝ) * (((4 / ε) ^ (q + 1) * ((q + 1)! : ℝ)) * Real.exp (-s / 2))) :=
            mul_le_mul (abs_pfCoeff_le ha0 ha2 n)
              (mul_le_mul_of_nonneg_left hinner (by norm_num)) (by positivity) (by positivity)
        _ = bound n := by dsimp only [bound]; ring
    have htsum_bd : (∑' n : ℕ, bound n) ≤
        2 * (4 / ε) ^ (q + 1) * ((q + 1)! : ℝ) * Real.exp (-s / 2) := by
      dsimp only [bound]
      rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have hpos_r : 0 ≤ (4 / ε) ^ (q + 1) * ((q + 1)! : ℝ) * Real.exp (-s / 2) := by positivity
      nlinarith
    exact (norm_tsum_le_tsum_norm (hbd_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
      ((Summable.tsum_le_tsum hterm (hbd_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
        hbd_sum).trans htsum_bd)
  by_cases ht0 : 0 ≤ t
  · rw [abs_of_nonneg ht0] at ht ⊢
    exact hpos_case t ht
  · push Not at ht0
    have hneg_eq : iteratedDeriv q (kernelPhi a) t =
        (-1 : ℂ) ^ q * iteratedDeriv q (kernelPhi a) (-t) := by
      have hcomp : kernelPhi a = fun s ↦ kernelPhi a (-s) :=
        funext fun s ↦ (kernelPhi_even a s).symm
      have hiter : iteratedDeriv q (fun s ↦ kernelPhi a (-s)) t =
          (-1 : ℝ) ^ q • iteratedDeriv q (kernelPhi a) (-t) := by
        simpa using iteratedDeriv_comp_neg q (kernelPhi a) t
      conv_lhs => rw [hcomp]
      rw [hiter]
      simp [Complex.real_smul]
    rw [hneg_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, abs_of_neg ht0]
    rw [abs_of_neg ht0] at ht
    exact hpos_case (-t) ht

private lemma tsum_symCoeff_iteratedDeriv_kernelPhi_eq_zero {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) {t : ℝ} (ht : t ≠ 0) :
    (∑' k : ℕ, (symCoeff a k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) (kernelPhi a) t) = 0 := by
  have hpos_case : ∀ s : ℝ, 0 < s →
      (∑' k : ℕ, (symCoeff a k : ℂ) * (-1 : ℂ) ^ k *
        iteratedDeriv (2 * k) (kernelPhi a) s) = 0 := by
    intro s hs
    have hiter : ∀ k : ℕ,
        (symCoeff a k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) (kernelPhi a) s =
        ∑' n : ℕ, ((symCoeff a k * (-(a n ^ 2)) ^ k *
          (pfCoeff a n * (a n / 2) * Real.exp (-(a n * s))) : ℝ) : ℂ) := by
      intro k
      rw [iteratedDeriv_kernelPhi_of_pos ha0 ha2 (2 * k) hs, ← tsum_mul_left]
      congr 1; ext n
      have hpow : (-1 : ℝ) ^ k * (-a n) ^ (2 * k) = (-(a n ^ 2)) ^ k := by
        rw [pow_mul, neg_sq, ← mul_pow]; congr 1; ring
      have hreal : symCoeff a k * (-1 : ℝ) ^ k *
            (pfCoeff a n * (a n / 2) * (-a n) ^ (2 * k) * Real.exp (-(a n * s))) =
          symCoeff a k * (-(a n ^ 2)) ^ k *
            (pfCoeff a n * (a n / 2) * Real.exp (-(a n * s))) := by
        rw [← hpow]; ring
      exact_mod_cast hreal
    simp_rw [hiter]
    let F : ℕ → ℕ → ℂ := fun k n ↦
      ((symCoeff a k * (-(a n ^ 2)) ^ k *
        (pfCoeff a n * (a n / 2) * Real.exp (-(a n * s))) : ℝ) : ℂ)
    have hnorm : ∀ k n : ℕ, ‖F k n‖ =
        (symCoeff a k * (a n ^ 2) ^ k) *
          (|pfCoeff a n| * (a n / 2) * Real.exp (-(a n * s))) := by
      intro k n
      dsimp only [F]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (symCoeff_nonneg ha0 ha2 k), abs_pow, abs_neg,
        abs_of_nonneg (sq_nonneg (a n)),
        abs_of_pos (half_pos (lacunary_pos ha0 ha2 n)), abs_of_pos (Real.exp_pos _)]
    have hsum_swap : Summable fun q : ℕ × ℕ ↦ ‖F q.2 q.1‖ := by
      rw [summable_prod_of_nonneg fun ⟨n, k⟩ ↦ norm_nonneg _]
      refine ⟨fun n ↦ ?_, ?_⟩
      · simp_rw [hnorm]
        have hk := summable_symCoeff_mul_pow ha0 ha2 (a n ^ 2)
        simp only [abs_of_nonneg (sq_nonneg (a n))] at hk
        exact hk.mul_right (|pfCoeff a n| * (a n / 2) * Real.exp (-(a n * s)))
      · have hdom : Summable fun n : ℕ ↦ (18 / s ^ 2) * (1 / 2 : ℝ) ^ n :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
            (18 / s ^ 2)
        refine hdom.of_nonneg_of_le (fun n ↦ tsum_nonneg fun k ↦ norm_nonneg _) fun n ↦ ?_
        simp_rw [hnorm]
        rw [tsum_mul_right]
        have hpos_n : 0 < a n := lacunary_pos ha0 ha2 n
        have h2n : (2 : ℝ) ^ n ≤ a n := lacunary_ge_two_pow ha0 ha2 n
        have hfac := pow_mul_exp_neg_le_factorial (x := a n * s) (by positivity) 2
        have hpow_le : a n * Real.exp (-(a n * s)) ≤ (2 / s ^ 2) * (1 / 2 : ℝ) ^ n := by
          have h1 : a n ^ 2 * Real.exp (-(a n * s)) ≤ 2 / s ^ 2 := by
            rw [mul_pow] at hfac
            have h2fac : ((2 ! : ℕ) : ℝ) = 2 := by norm_num
            rw [h2fac] at hfac
            rw [le_div_iff₀ (pow_pos hs 2)]
            linarith
          have hinv_le : (a n)⁻¹ ≤ (1 / 2 : ℝ) ^ n := by
            rw [one_div, inv_pow]
            exact inv_anti₀ (by positivity) h2n
          have hre : a n * Real.exp (-(a n * s)) = (a n ^ 2 * Real.exp (-(a n * s))) * (a n)⁻¹ := by
            field_simp
          rw [hre]
          exact mul_le_mul h1 hinv_le (by positivity) (by positivity)
        calc (∑' k : ℕ, symCoeff a k * (a n ^ 2) ^ k) *
              (|pfCoeff a n| * (a n / 2) * Real.exp (-(a n * s)))
            = (|pfCoeff a n| * ∑' k : ℕ, symCoeff a k * (a n ^ 2) ^ k) *
                ((1 / 2 : ℝ) * (a n * Real.exp (-(a n * s)))) := by ring
          _ ≤ 18 * ((1 / 2 : ℝ) * ((2 / s ^ 2) * (1 / 2 : ℝ) ^ n)) :=
              mul_le_mul (abs_pfCoeff_mul_tsum_le ha0 ha2 n)
                (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity) (by norm_num)
          _ = (18 / s ^ 2) * (1 / 2 : ℝ) ^ n := by ring
    have hsum_F : Summable (Function.uncurry F) := by
      rw [← summable_norm_iff]
      exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hsum_swap
    change (∑' k : ℕ, ∑' n : ℕ, F k n) = 0
    rw [← Summable.tsum_comm hsum_F]
    have hzero : (fun n : ℕ ↦ ∑' k : ℕ, F k n) = fun _ ↦ 0 := by
      ext n
      have hfac_n : (fun k : ℕ ↦ F k n) = fun k ↦
          ((symCoeff a k * (-(a n ^ 2)) ^ k : ℝ) : ℂ) *
            ((pfCoeff a n * (a n / 2) * Real.exp (-(a n * s)) : ℝ) : ℂ) := by
        ext k; dsimp only [F]; push_cast; rfl
      rw [hfac_n, tsum_mul_right, ← Complex.ofReal_tsum, tsum_symCoeff_neg_sq_eq_zero ha0 ha2 n,
        Complex.ofReal_zero, zero_mul]
    rw [hzero, tsum_zero]
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have heven_2k : ∀ k : ℕ,
        iteratedDeriv (2 * k) (kernelPhi a) t = iteratedDeriv (2 * k) (kernelPhi a) (-t) := by
      intro k
      have hcomp : kernelPhi a = fun s ↦ kernelPhi a (-s) :=
        funext fun s ↦ (kernelPhi_even a s).symm
      have hiter : iteratedDeriv (2 * k) (fun s ↦ kernelPhi a (-s)) t =
          (-1 : ℝ) ^ (2 * k) • iteratedDeriv (2 * k) (kernelPhi a) (-t) := by
        simpa using iteratedDeriv_comp_neg (2 * k) (kernelPhi a) t
      conv_lhs => rw [hcomp]
      rw [hiter, pow_mul]
      norm_num
    simp_rw [heven_2k]
    exact hpos_case (-t) (neg_pos.mpr ht_neg)
  · exact hpos_case t ht_pos

/-! ### Integration by parts and Fourier pairing for compactly supported smooth functions -/

private lemma integral_mul_deriv_eq_neg_integral_deriv_mul {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport f) :
    (∫ t : ℝ, f t * deriv g t) = -(∫ t : ℝ, deriv f t * g t) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let B : ℝ := max R 0 + 1
  have hB : 0 < B := by dsimp only [B]; linarith [le_max_right R 0]
  have hf_zero : ∀ t, t ∉ Set.Ioc (-B) B → f t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport f hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
    have hle : R ≤ max R 0 := le_max_left R 0
    exact ht ⟨by dsimp only [B]; linarith, by dsimp only [B]; linarith⟩
  have hdf_zero : ∀ t, t ∉ Set.Ioc (-B) B → deriv f t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R :=
      hR (tsupport_deriv_subset (subset_tsupport _ hne))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
    have hle : R ≤ max R 0 := le_max_left R 0
    exact ht ⟨by dsimp only [B]; linarith, by dsimp only [B]; linarith⟩
  have hB_out : B ∉ Set.Ioo (-B) B := by simp
  have hprod_deriv :
      ∀ t : ℝ, HasDerivAt (fun s ↦ f s * g s) (deriv f t * g t + f t * deriv g t) t :=
    fun t ↦
      (hf.differentiable (by simp) t).hasDerivAt.mul (hg.differentiable (by simp) t).hasDerivAt
  have hftc :
      (∫ t in (-B)..B, (deriv f t * g t + f t * deriv g t)) = f B * g B - f (-B) * g (-B) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprod_deriv t) ?_
    have hcont : Continuous (fun t ↦ deriv f t * g t + f t * deriv g t) :=
      ((hf.continuous_deriv (by simp)).mul hg.continuous).add
        (hf.continuous.mul (hg.continuous_deriv (by simp)))
    exact hcont.intervalIntegrable (-B) B
  have hfB : f B = 0 := by
    by_contra hne
    have hmem : B ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport f hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
    linarith [le_max_left R 0]
  have hfnegB : f (-B) = 0 := hf_zero (-B) (by simp)
  have hsum_zero : (∫ t : ℝ, (deriv f t * g t + f t * deriv g t)) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-B) B)
      (fun t ht ↦ by simp [hf_zero t ht, hdf_zero t ht]),
      ← intervalIntegral.integral_of_le (by linarith : -B ≤ B), hftc, hfB, hfnegB]
    simp
  have hint1 : Integrable (fun t : ℝ ↦ deriv f t * g t) :=
    ((hf.continuous_deriv (by simp)).mul hg.continuous).integrable_of_hasCompactSupport
      (hsupp.deriv.mul_right)
  have hint2 : Integrable (fun t : ℝ ↦ f t * deriv g t) :=
    (hf.continuous.mul (hg.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      (hsupp.mul_right)
  rw [integral_add hint1 hint2] at hsum_zero
  exact eq_neg_of_add_eq_zero_right hsum_zero

private lemma integral_mul_iteratedDeriv_eq {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport f) (m : ℕ) :
    (∫ t : ℝ, f t * iteratedDeriv m g t) = (-1 : ℂ) ^ m * ∫ t : ℝ, iteratedDeriv m f t * g t := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have hdf : ContDiff ℝ ∞ (deriv f) := by
      simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_of_contDiff hf 1
    rw [iteratedDeriv_succ,
      integral_mul_deriv_eq_neg_integral_deriv_mul hf
        (contDiff_iteratedDeriv_of_contDiff hg m) hsupp,
      ih hdf hsupp.deriv]
    simp_rw [← iteratedDeriv_succ']
    rw [pow_succ']
    ring

private lemma integrable_fourier_of_contDiff_compactSupport {v : ℝ → ℂ}
    (hv : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v) :
    Integrable (𝓕 v) := by
  have h2 : ContDiff ℝ (2 : ℕ) v := hv.of_le (by simp)
  have hint_d : ∀ k ≤ 2, Integrable (iteratedDeriv k v) := fun k _ ↦
    (hv.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hv_supp k)
  let C : ℝ := (∫ x : ℝ, ‖v x‖) + (4 * π ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 v x‖
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂
      (hv.continuous.integrable_of_hasCompactSupport hv_supp)).aestronglyMeasurable
  · have hbd := Real.one_add_sq_mul_norm_fourier_le h2 hint_d ξ
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hbd

private lemma integral_neg_one_pow_iteratedDeriv_kernelPhi_mul {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) {v : ℝ → ℂ}
    (hv : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v) (k : ℕ) :
    (-1 : ℂ) ^ k * (∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v t) =
      ∫ ξ : ℝ, (((2 * π * ξ) ^ (2 * k) / multP a ξ : ℝ) : ℂ) * 𝓕 v ξ := by
  rw [← integral_const_mul]
  have hlhs : (∫ t : ℝ, (-1 : ℂ) ^ k * (iteratedDeriv (2 * k) (kernelPhi a) t * v t)) =
      ∫ t : ℝ, ∫ ξ : ℝ,
        (Complex.exp (↑(-2 * π * inner ℝ ξ t) * Complex.I) *
          (((2 * π * ξ) ^ (2 * k) / multP a ξ : ℝ) : ℂ)) * v t := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [← mul_assoc, neg_one_pow_mul_iteratedDeriv_two_mul_kernelPhi ha0 ha2 k t, Real.fourier_eq',
      ← integral_mul_const]
    rfl
  rw [hlhs]
  have hint_ξ : Integrable (fun ξ : ℝ ↦ (((2 * π * ξ) ^ (2 * k) / multP a ξ : ℝ) : ℂ)) := by
    have h := (integrable_pow_mul_inv_multP ha0 ha2 (2 * k)).const_mul (((2 * π) ^ (2 * k) : ℝ) : ℂ)
    refine h.congr (.of_forall fun ξ ↦ ?_)
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat, div_eq_mul_inv]
    ring
  have hint_t : Integrable v := hv.continuous.integrable_of_hasCompactSupport hv_supp
  have hjoint : Integrable (Function.uncurry fun t ξ : ℝ ↦
      (Complex.exp (↑(-2 * π * inner ℝ ξ t) * Complex.I) *
        (((2 * π * ξ) ^ (2 * k) / multP a ξ : ℝ) : ℂ)) * v t) (volume.prod volume) := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        ‖v p.1‖ * ‖(((2 * π * p.2) ^ (2 * k) / multP a p.2 : ℝ) : ℂ)‖) (volume.prod volume) :=
      hint_t.norm.mul_prod hint_ξ.norm
    refine hprod_int.mono' ?_ (.of_forall fun ⟨t, ξ⟩ ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (↑(-2 * π * inner ℝ p.2 p.1) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)
      have hc2 : Continuous (fun p : ℝ × ℝ ↦
          (((2 * π * p.2) ^ (2 * k) / multP a p.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_snd).pow (2 * k)).div
            ((continuous_multP ha0 ha2).comp continuous_snd) fun p ↦
              (lt_of_lt_of_le zero_lt_one (one_le_multP ha0 ha2 p.2)).ne')
      exact (hc1.mul hc2).mul (hv.continuous.comp continuous_fst)
    · rw [Function.uncurry_apply_pair, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        mul_comm]
  rw [MeasureTheory.integral_integral_swap hjoint]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul, real_inner_comm t ξ]
  ring

private lemma tsum_symCoeff_integral_iteratedDeriv_kernelPhi_mul {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) {v : ℝ → ℂ}
    (hv : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v) :
    (∑' k : ℕ, (symCoeff a k : ℂ) * (-1 : ℂ) ^ k *
      ∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v t) = v 0 := by
  let F : ℕ → ℝ → ℂ := fun k ξ ↦
    (((symCoeff a k * ((2 * π * ξ) ^ 2) ^ k / multP a ξ : ℝ) : ℂ)) * 𝓕 v ξ
  have hterm : ∀ k : ℕ, (symCoeff a k : ℂ) * (-1 : ℂ) ^ k *
      (∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v t) = ∫ ξ : ℝ, F k ξ := by
    intro k
    rw [mul_assoc, integral_neg_one_pow_iteratedDeriv_kernelPhi_mul ha0 ha2 hv hv_supp k,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    rw [← pow_mul, mul_div_assoc]
    push_cast; ring
  simp_rw [hterm]
  have hFv_int : Integrable (𝓕 v) := integrable_fourier_of_contDiff_compactSupport hv hv_supp
  have hF_norm : ∀ k ξ, ‖F k ξ‖ =
      (symCoeff a k * ((2 * π * ξ) ^ 2) ^ k / multP a ξ) * ‖𝓕 v ξ‖ := by
    intro k ξ
    dsimp only [F]
    have hnn : 0 ≤ symCoeff a k * ((2 * π * ξ) ^ 2) ^ k / multP a ξ :=
      div_nonneg (mul_nonneg (symCoeff_nonneg ha0 ha2 k) (by positivity))
        (zero_le_one.trans (one_le_multP ha0 ha2 ξ))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  have hF_int : ∀ k : ℕ, Integrable (F k) := by
    intro k
    refine hFv_int.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · have hc : Continuous (fun ξ : ℝ ↦
          (((symCoeff a k * ((2 * π * ξ) ^ 2) ^ k / multP a ξ : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.comp
          ((continuous_const.mul (((continuous_const.mul continuous_id).pow 2).pow k)).div
            (continuous_multP ha0 ha2) fun x ↦
              (lt_of_lt_of_le zero_lt_one (one_le_multP ha0 ha2 x)).ne')
      exact hc.aestronglyMeasurable.mul hFv_int.aestronglyMeasurable
    · rw [hF_norm]
      have hterm_le : symCoeff a k * ((2 * π * ξ) ^ 2) ^ k ≤ multP a ξ := by
        have hsum := summable_symCoeff_mul_pow ha0 ha2 ((2 * π * ξ) ^ 2)
        simp only [abs_of_nonneg (sq_nonneg (2 * π * ξ))] at hsum
        exact hsum.le_tsum k fun j _ ↦ mul_nonneg (symCoeff_nonneg ha0 ha2 j) (by positivity)
      have hdiv_le : symCoeff a k * ((2 * π * ξ) ^ 2) ^ k / multP a ξ ≤ 1 :=
        (div_le_one (lt_of_lt_of_le zero_lt_one (one_le_multP ha0 ha2 ξ))).mpr hterm_le
      calc (symCoeff a k * ((2 * π * ξ) ^ 2) ^ k / multP a ξ) * ‖𝓕 v ξ‖
          ≤ 1 * ‖𝓕 v ξ‖ := mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
        _ = ‖𝓕 v ξ‖ := one_mul _
  have hF_sum : Summable fun k : ℕ ↦ ∫ ξ : ℝ, ‖F k ξ‖ := by
    refine summable_of_sum_le (c := ∫ ξ : ℝ, ‖𝓕 v ξ‖)
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun s ↦ ?_
    rw [← integral_finsetSum s fun k _ ↦ (hF_int k).norm]
    refine integral_mono (integrable_finsetSum s fun k _ ↦ (hF_int k).norm)
      hFv_int.norm fun ξ ↦ ?_
    simp_rw [hF_norm, ← Finset.sum_mul, ← Finset.sum_div]
    have hsum_le : ∑ k ∈ s, symCoeff a k * ((2 * π * ξ) ^ 2) ^ k ≤ multP a ξ := by
      have hsum := summable_symCoeff_mul_pow ha0 ha2 ((2 * π * ξ) ^ 2)
      simp only [abs_of_nonneg (sq_nonneg (2 * π * ξ))] at hsum
      exact hsum.sum_le_tsum s fun j _ ↦ mul_nonneg (symCoeff_nonneg ha0 ha2 j) (by positivity)
    have hdiv_le : (∑ k ∈ s, symCoeff a k * ((2 * π * ξ) ^ 2) ^ k) / multP a ξ ≤ 1 :=
      (div_le_one (lt_of_lt_of_le zero_lt_one (one_le_multP ha0 ha2 ξ))).mpr hsum_le
    calc ((∑ k ∈ s, symCoeff a k * ((2 * π * ξ) ^ 2) ^ k) / multP a ξ) * ‖𝓕 v ξ‖
        ≤ 1 * ‖𝓕 v ξ‖ := mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
      _ = ‖𝓕 v ξ‖ := one_mul _
  rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hsum_eq : (fun ξ : ℝ ↦ ∑' k : ℕ, F k ξ) = 𝓕 v := by
    ext ξ
    dsimp only [F]
    rw [tsum_mul_right, ← Complex.ofReal_tsum]
    have hdiv_sum : (∑' k : ℕ, symCoeff a k * ((2 * π * ξ) ^ 2) ^ k / multP a ξ) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [tsum_mul_right]
      exact mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (one_le_multP ha0 ha2 ξ)).ne'
    rw [hdiv_sum, Complex.ofReal_one, one_mul]
  rw [hsum_eq]
  have hinv := congrFun (hv.continuous.fourierInv_fourier_eq
    (hv.continuous.integrable_of_hasCompactSupport hv_supp) hFv_int) 0
  rw [Real.fourierInv_eq'] at hinv
  simpa using hinv

/-! ### Main one-dimensional Dixmier–Malliavin theorem -/

private lemma exists_seq_lacunary_dominating (M' : ℕ → ℝ) (hM' : ∀ k, 1 ≤ M' k) :
    ∃ a : ℕ → ℝ, 1 ≤ a 0 ∧ (∀ n, 2 * a n ≤ a (n + 1)) ∧
      ∀ k, 1 ≤ k → symCoeff a k * M' k ≤ (1 / 2 : ℝ) ^ k := by
  let a : ℕ → ℝ := Nat.rec
    (max 1 (Real.sqrt (12 * M' 1)))
    (fun n prev ↦ max (2 * prev) (Real.sqrt (6 * (2 : ℝ) ^ (n + 2) * M' (n + 2))))
  have ha0 : 1 ≤ a 0 := le_max_left _ _
  have ha2 : ∀ n, 2 * a n ≤ a (n + 1) := fun n ↦ le_max_left _ _
  refine ⟨a, ha0, ha2, fun k hk ↦ ?_⟩
  have hsq_ge : 6 * (2 : ℝ) ^ k * M' k ≤ a (k - 1) ^ 2 := by
    rcases k with _ | m
    · omega
    · rcases m with _ | m
      · have hge : Real.sqrt (12 * M' 1) ≤ a 0 := le_max_right _ _
        have hnn : 0 ≤ 12 * M' 1 := by linarith [hM' 1]
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hge
        rw [Real.mul_self_sqrt hnn, ← sq] at hsq
        simp only [zero_add, pow_one]
        linarith
      · have hge : Real.sqrt (6 * (2 : ℝ) ^ (m + 2) * M' (m + 2)) ≤ a (m + 1) := le_max_right _ _
        have hnn : 0 ≤ 6 * (2 : ℝ) ^ (m + 2) * M' (m + 2) := by
          have := hM' (m + 2); positivity
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hge
        rw [Real.mul_self_sqrt hnn, ← sq] at hsq
        exact hsq
  have hM_nn : 0 ≤ M' k := (zero_le_one).trans (hM' k)
  have ha_pos : 0 < a (k - 1) ^ 2 := pow_pos (lacunary_pos ha0 ha2 (k - 1)) 2
  calc symCoeff a k * M' k
      ≤ (6 / a (k - 1) ^ 2) * M' k :=
        mul_le_mul_of_nonneg_right (symCoeff_le_six_div_sq ha0 ha2 hk) hM_nn
    _ = (6 * M' k) / a (k - 1) ^ 2 := by ring
    _ ≤ (6 * M' k) / (6 * (2 : ℝ) ^ k * M' k) :=
        div_le_div_of_nonneg_left (by positivity) (by have := hM' k; positivity) hsq_ge
    _ = (1 / 2 : ℝ) ^ k := by
        have hM_ne : M' k ≠ 0 := (lt_of_lt_of_le zero_lt_one (hM' k)).ne'
        rw [one_div, inv_pow]
        field_simp

/-- **One-dimensional Dixmier–Malliavin factorization lemma**: for any radius $\varepsilon > 0$
and any growth envelope $M : \mathbb{N} \to \mathbb{R}$ with $M_k \ge 1$, there exist
nonnegative coefficients $c : \mathbb{N} \to \mathbb{R}$ ($c_0 = 1$, $c_k M_k \le 2^{-k}$ for
$k \ge 1$) and smooth compactly supported kernels $\psi_0, \psi_1 \in C_c^\infty([-\varepsilon,
\varepsilon], \mathbb{C})$ reproducing $u(0)$ from $u$ and $\sum_k c_k (-1)^k u^{(2k)}$ for
every smooth function $u : \mathbb{R} \to \mathbb{C}$ satisfying $\|u^{(2k)}(t)\| \le M_k$. -/
theorem exists_dixmierMalliavin_oneDim {ε : ℝ} (hε : 0 < ε) (M : ℕ → ℝ) (hM : ∀ k, 1 ≤ M k) :
    ∃ (c : ℕ → ℝ) (ψ₀ ψ₁ : ℝ → ℂ),
      (∀ k, 0 ≤ c k) ∧ c 0 = 1 ∧ (∀ k, 1 ≤ k → c k * M k ≤ (1 / 2 : ℝ) ^ k) ∧
      ContDiff ℝ ∞ ψ₀ ∧ ContDiff ℝ ∞ ψ₁ ∧
      tsupport ψ₀ ⊆ Set.Icc (-ε) ε ∧ tsupport ψ₁ ⊆ Set.Icc (-ε) ε ∧
      ∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → (∀ k t, ‖iteratedDeriv (2 * k) u t‖ ≤ M k) →
        u 0 =
          (∫ t : ℝ, ψ₀ t * ∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) u t) +
          ∫ t : ℝ, ψ₁ t * u t := by
  have hsub : Set.Icc (-(ε / 2)) (ε / 2) ⊆ Set.Ioo (-ε) ε := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, hχ_supp, hχ_tsupp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hsub
  let η : ℝ → ℂ := fun t ↦ ((1 - χ t : ℝ) : ℂ)
  have hη_smooth : ContDiff ℝ ∞ η :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hχ_smooth)
  have hη_bdd : ∀ r : ℕ, ∃ B : ℝ, ∀ t : ℝ, ‖iteratedDeriv r η t‖ ≤ B := by
    intro r
    rcases r with _ | r
    · refine ⟨1, fun t ↦ ?_⟩
      simp only [iteratedDeriv_zero, η, Complex.norm_real, Real.norm_eq_abs]
      have hrng := hχ_range (Set.mem_range_self t)
      rw [abs_le]; constructor <;> linarith [hrng.1, hrng.2]
    · have hsupp_r : HasCompactSupport (iteratedDeriv (r + 1) η) := by
        have hsub_r : Function.support (iteratedDeriv (r + 1) η) ⊆ Set.Icc (-ε) ε := by
          intro t ht
          by_contra hnot
          have hnot_tsupp : t ∉ tsupport χ := fun h ↦ hnot (Set.Ioo_subset_Icc_self (hχ_tsupp h))
          have hχ0 : χ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
          have hη1 : η =ᶠ[𝓝 t] fun _ ↦ (1 : ℂ) := hχ0.mono fun s hs ↦ by simp [η, hs]
          have h0 : iteratedDeriv (r + 1) η t = 0 := by
            rw [hη1.iteratedDeriv_eq (r + 1), iteratedDeriv_const]
            simp
          exact ht h0
        exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub_r
      exact (hη_smooth.continuous_iteratedDeriv (r + 1)
        (natCast_le_infty _)).bounded_above_of_compact_support hsupp_r
  let B_chi : ℕ → ℝ := fun r ↦ max 1 (Classical.choose (hη_bdd r))
  have hB1 : ∀ r, 1 ≤ B_chi r := fun r ↦ le_max_left _ _
  have hB_le : ∀ r t, ‖iteratedDeriv r η t‖ ≤ B_chi r := fun r t ↦
    (Classical.choose_spec (hη_bdd r) t).trans (le_max_right _ _)
  let C_w : ℕ → ℝ := fun m ↦
    ∑ r ∈ Finset.range (m + 1),
      (m.choose r : ℝ) * B_chi r * (2 * (4 / ε) ^ (m - r + 1) * ((m - r + 1)! : ℝ))
  have hCw_ge_raw : ∀ m : ℕ, 2 * (4 / ε) ^ (m + 1) * ((m + 1)! : ℝ) ≤ C_w m := by
    intro m
    have h0mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
    have hterm_nn : ∀ r ∈ Finset.range (m + 1),
        0 ≤ (m.choose r : ℝ) * B_chi r * (2 * (4 / ε) ^ (m - r + 1) * ((m - r + 1)! : ℝ)) :=
      fun r _ ↦ by have := (zero_le_one).trans (hB1 r); positivity
    have hsingle := Finset.single_le_sum hterm_nn h0mem
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hsingle
    have h1 := mul_le_mul_of_nonneg_right (hB1 0)
      (show (0 : ℝ) ≤ 2 * (4 / ε) ^ (m + 1) * ((m + 1)! : ℝ) by positivity)
    linarith
  have hCw_nn : ∀ m : ℕ, 0 ≤ C_w m := fun m ↦
    (by positivity : (0 : ℝ) ≤ 2 * (4 / ε) ^ (m + 1) * ((m + 1)! : ℝ)).trans (hCw_ge_raw m)
  let M' : ℕ → ℝ := fun k ↦
    max (M k) (1 + Finset.sup' (Finset.range (k + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j ↦ C_w (2 * k + j)))
  have hM'_ge_M : ∀ k, M k ≤ M' k := fun k ↦ le_max_left _ _
  have hM'_ge_1 : ∀ k, 1 ≤ M' k := fun k ↦ (hM k).trans (hM'_ge_M k)
  have hM'_ge_Cw : ∀ k j, j ≤ k → C_w (2 * k + j) ≤ M' k := by
    intro k j hjk
    have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)
    have hsup := Finset.le_sup' (f := fun j ↦ C_w (2 * k + j)) hmem
    exact (by linarith : C_w (2 * k + j) ≤ 1 + _).trans (le_max_right _ _)
  obtain ⟨a, ha0, ha2, ha_dom⟩ := exists_seq_lacunary_dominating M' hM'_ge_1
  let w : ℝ → ℂ := fun t ↦ η t * kernelPhi a t
  have hw_smooth : ContDiff ℝ ∞ w := hη_smooth.mul (contDiff_kernelPhi ha0 ha2)
  have hw_bound : ∀ m : ℕ, ∀ t : ℝ, ‖iteratedDeriv m w t‖ ≤ C_w m * Real.exp (-|t| / 2) := by
    intro m t
    by_cases ht : |t| < ε / 2
    · have ht_mem : t ∈ interior (χ ⁻¹' {1}) :=
        hχ_one ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
      have hχ1 : χ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds ht_mem)
          fun s hs ↦ Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset hs))
      have hw0 : w =ᶠ[𝓝 t] 0 := hχ1.mono fun s hs ↦ by simp [w, η, hs]
      rw [hw0.iteratedDeriv_eq m, iteratedDeriv_const_zero, norm_zero]
      have hC := hCw_nn m
      positivity
    · push Not at ht
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_mul_le hη_smooth (contDiff_kernelPhi ha0 ha2) t
        (by simp)).trans ?_
      simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, C_w, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have h1 := hB_le r t
      have h2 := norm_iteratedDeriv_kernelPhi_le ha0 ha2 hε (m - r) ht
      have hBnn : 0 ≤ B_chi r := (zero_le_one).trans (hB1 r)
      calc (m.choose r : ℝ) * ‖iteratedDeriv r η t‖ * ‖iteratedDeriv (m - r) (kernelPhi a) t‖
          ≤ (m.choose r : ℝ) * B_chi r *
              (2 * (4 / ε) ^ (m - r + 1) * ((m - r + 1)! : ℝ) * Real.exp (-|t| / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
              (by positivity)
        _ = (m.choose r : ℝ) * B_chi r *
              (2 * (4 / ε) ^ (m - r + 1) * ((m - r + 1)! : ℝ)) * Real.exp (-|t| / 2) := by ring
  let c : ℕ → ℝ := symCoeff a
  let ψ₀ : ℝ → ℂ := fun t ↦ (χ t : ℂ) * kernelPhi a t
  let ψ₁ : ℝ → ℂ := fun t ↦ ∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) w t
  have hψ₀_smooth : ContDiff ℝ ∞ ψ₀ :=
    (Complex.ofRealCLM.contDiff.comp hχ_smooth).mul (contDiff_kernelPhi ha0 ha2)
  have hψ₀_tsupp : tsupport ψ₀ ⊆ Set.Icc (-ε) ε := by
    refine (tsupport_mul_subset_left (f := fun t ↦ (χ t : ℂ)) (g := kernelPhi a)).trans ?_
    have hsupp_eq : tsupport (fun t : ℝ ↦ (χ t : ℂ)) = tsupport χ := by
      unfold tsupport
      congr 1
      ext t
      simp [Complex.ofReal_eq_zero]
    rw [hsupp_eq]
    exact hχ_tsupp.trans Set.Ioo_subset_Icc_self
  have hψ₁_smooth : ContDiff ℝ ∞ ψ₁ := by
    refine contDiff_tsum_of_eventually (N := (⊤ : ℕ∞))
      (f := fun k t ↦ (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) w t)
      (v := fun _ k ↦ (1 / 2 : ℝ) ^ k)
      (fun k ↦ contDiff_const.mul (contDiff_iteratedDeriv_of_contDiff hw_smooth (2 * k)))
      (fun _ _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun j _ ↦ ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_lt_nat (max j 1)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hk
    obtain ⟨t, ht⟩ := hk
    by_contra hge
    simp only [Set.mem_ofPred_eq, not_lt, max_le_iff] at hge
    have hle : ‖iteratedFDeriv ℝ j (fun s ↦ (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) w s)
        t‖ ≤ (1 / 2 : ℝ) ^ k := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_const_mul_field, iteratedDeriv_iteratedDeriv_eq, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (symCoeff_nonneg ha0 ha2 k),
        norm_pow, norm_neg, norm_one, one_pow, mul_one]
      have hexp1 : Real.exp (-|t| / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
      calc symCoeff a k * ‖iteratedDeriv (2 * k + j) w t‖
          ≤ symCoeff a k * (C_w (2 * k + j) * Real.exp (-|t| / 2)) :=
            mul_le_mul_of_nonneg_left (hw_bound (2 * k + j) t) (symCoeff_nonneg ha0 ha2 k)
        _ ≤ symCoeff a k * (M' k * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hM'_ge_Cw k j hge.1) hexp1 (Real.exp_pos _).le
                ((zero_le_one).trans (hM'_ge_1 k)))
              (symCoeff_nonneg ha0 ha2 k)
        _ = symCoeff a k * M' k := by ring
        _ ≤ (1 / 2 : ℝ) ^ k := ha_dom k hge.2
    exact not_lt_of_ge hle ht
  have hψ₁_tsupp : tsupport ψ₁ ⊆ Set.Icc (-ε) ε := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    by_contra hnot
    have hnot_tsupp : t ∉ tsupport χ := fun h ↦ hnot (Set.Ioo_subset_Icc_self (hχ_tsupp h))
    have hχ0 : χ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
    have hw_eq : w =ᶠ[𝓝 t] kernelPhi a := hχ0.mono fun s hs ↦ by simp [w, η, hs]
    have ht0 : t ≠ 0 := fun h0 ↦ hnot (h0 ▸ ⟨by linarith, by linarith⟩)
    have hzero : ψ₁ t = 0 := by
      dsimp only [ψ₁]
      simp_rw [hw_eq.iteratedDeriv_eq]
      exact tsum_symCoeff_iteratedDeriv_kernelPhi_eq_zero ha0 ha2 ht0
    exact ht hzero
  have hcCw : ∀ k, 1 ≤ k → c k * C_w (2 * k) ≤ (1 / 2 : ℝ) ^ k := fun k hk ↦
    (mul_le_mul_of_nonneg_left (by simpa using hM'_ge_Cw k 0 (Nat.zero_le k))
      (symCoeff_nonneg ha0 ha2 k)).trans (ha_dom k hk)
  refine ⟨c, ψ₀, ψ₁, fun k ↦ symCoeff_nonneg ha0 ha2 k, symCoeff_zero ha0 ha2,
    fun k hk ↦ (mul_le_mul_of_nonneg_left (hM'_ge_M k) (symCoeff_nonneg ha0 ha2 k)).trans
      (ha_dom k hk),
    hψ₀_smooth, hψ₁_smooth, hψ₀_tsupp, hψ₁_tsupp, fun u hu hu_bd ↦ ?_⟩
  have hψ₀_supp : HasCompactSupport ψ₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_tsupport ψ₀ |>.trans hψ₀_tsupp)
  have hψ₀_int_norm : Integrable (fun t : ℝ ↦ ‖ψ₀ t‖) :=
    hψ₀_smooth.continuous.norm.integrable_of_hasCompactSupport hψ₀_supp.norm
  have hM0_nn : 0 ≤ M 0 := zero_le_one.trans (hM 0)
  have hwu_bd : ∀ k t, ‖iteratedDeriv (2 * k) w t * u t‖ ≤
      C_w (2 * k) * M 0 * Real.exp (-|t| / 2) := fun k t ↦ by
    rw [norm_mul]
    have hu0 : ‖u t‖ ≤ M 0 := by simpa using hu_bd 0 t
    have h1 := mul_le_mul (hw_bound (2 * k) t) hu0 (norm_nonneg _)
      (mul_nonneg (hCw_nn (2 * k)) (Real.exp_pos _).le)
    linarith
  have hwu_int : ∀ k, Integrable (fun t : ℝ ↦ iteratedDeriv (2 * k) w t * u t) := fun k ↦
    (integrable_exp_neg_half_abs.const_mul (C_w (2 * k) * M 0)).mono'
      (((hw_smooth.continuous_iteratedDeriv (2 * k) (natCast_le_infty _)).mul
        hu.continuous).aestronglyMeasurable)
      (.of_forall fun t ↦ hwu_bd k t)
  -- Term 1: swap `∫` and `∑'`, then integrate by parts `2k` times.
  have hterm1 : (∫ t : ℝ, ψ₀ t * ∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) u t) =
      ∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) ψ₀ t * u t := by
    let F1 : ℕ → ℝ → ℂ := fun k t ↦ ψ₀ t * ((c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) u t)
    have hF1_bd : ∀ k t, ‖F1 k t‖ ≤ ‖ψ₀ t‖ * (c k * M k) := by
      intro k t
      have hrf : ‖(c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) u t‖ ≤ c k * M k := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (symCoeff_nonneg ha0 ha2 k), norm_pow, norm_neg, norm_one, one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (hu_bd k t) (symCoeff_nonneg ha0 ha2 k)
      calc ‖F1 k t‖ = ‖ψ₀ t‖ * ‖(c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) u t‖ :=
            norm_mul _ _
        _ ≤ ‖ψ₀ t‖ * (c k * M k) := mul_le_mul_of_nonneg_left hrf (norm_nonneg _)
    have hF1_int : ∀ k : ℕ, Integrable (F1 k) := fun k ↦
      (hψ₀_int_norm.mul_const (c k * M k)).mono'
        ((hψ₀_smooth.continuous.mul (continuous_const.mul
          (hu.continuous_iteratedDeriv (2 * k) (natCast_le_infty _)))).aestronglyMeasurable)
        (.of_forall fun t ↦ hF1_bd k t)
    have hF1_sum : Summable fun k : ℕ ↦ ∫ t : ℝ, ‖F1 k t‖ := by
      refine summable_of_le_half_pow (C := ∫ t : ℝ, ‖ψ₀ t‖)
        (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k hk ↦ ?_
      have hcM : c k * M k ≤ (1 / 2 : ℝ) ^ k :=
        (mul_le_mul_of_nonneg_left (hM'_ge_M k) (symCoeff_nonneg ha0 ha2 k)).trans (ha_dom k hk)
      calc (∫ t : ℝ, ‖F1 k t‖) ≤ ∫ t : ℝ, ‖ψ₀ t‖ * (c k * M k) :=
            integral_mono (hF1_int k).norm (hψ₀_int_norm.mul_const _) (hF1_bd k)
        _ = (∫ t : ℝ, ‖ψ₀ t‖) * (c k * M k) := integral_mul_const _ _
        _ ≤ (∫ t : ℝ, ‖ψ₀ t‖) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hcM (integral_nonneg fun _ ↦ norm_nonneg _)
    have htsum_eq : (fun t : ℝ ↦ ψ₀ t * ∑' k : ℕ,
          (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) u t) =
        fun t ↦ ∑' k : ℕ, F1 k t := by
      ext t; rw [tsum_mul_left]
    rw [htsum_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF1_int hF1_sum]
    refine tsum_congr fun k ↦ ?_
    have hmove : (∫ t : ℝ, F1 k t) =
        (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, ψ₀ t * iteratedDeriv (2 * k) u t := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [F1]; ring
    rw [hmove, integral_mul_iteratedDeriv_eq hψ₀_smooth hu hψ₀_supp (2 * k), pow_mul]
    norm_num
  -- Term 2: swap `∫` and `∑'`.
  have hterm2 : (∫ t : ℝ, ψ₁ t * u t) =
      ∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) w t * u t := by
    let F2 : ℕ → ℝ → ℂ := fun k t ↦ (c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) w t * u t
    have hF2_bd : ∀ k t, ‖F2 k t‖ ≤ c k * C_w (2 * k) * M 0 * Real.exp (-|t| / 2) := by
      intro k t
      dsimp only [F2, c]
      rw [mul_assoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (symCoeff_nonneg ha0 ha2 k), norm_pow, norm_neg, norm_one, one_pow, mul_one]
      calc symCoeff a k * ‖iteratedDeriv (2 * k) w t * u t‖
          ≤ symCoeff a k * (C_w (2 * k) * M 0 * Real.exp (-|t| / 2)) :=
            mul_le_mul_of_nonneg_left (hwu_bd k t) (symCoeff_nonneg ha0 ha2 k)
        _ = symCoeff a k * C_w (2 * k) * M 0 * Real.exp (-|t| / 2) := by ring
    have hF2_int : ∀ k : ℕ, Integrable (F2 k) := fun k ↦
      (integrable_exp_neg_half_abs.const_mul (c k * C_w (2 * k) * M 0)).mono'
        (((continuous_const.mul (hw_smooth.continuous_iteratedDeriv (2 * k)
          (natCast_le_infty _))).mul hu.continuous).aestronglyMeasurable)
        (.of_forall fun t ↦ hF2_bd k t)
    have hF2_sum : Summable fun k : ℕ ↦ ∫ t : ℝ, ‖F2 k t‖ :=
      summable_exp_dom_integral hM0_nn hcCw hF2_int hF2_bd
    have htsum_eq : (fun t : ℝ ↦ ψ₁ t * u t) = fun t ↦ ∑' k : ℕ, F2 k t := by
      ext t; dsimp only [ψ₁, F2]; rw [tsum_mul_right]
    rw [htsum_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF2_int hF2_sum]
    refine tsum_congr fun k ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [F2]; ring
  -- Combine Term 1 + Term 2 into `∑' k, c_k (-1)^k ∫ φ₀^{(2k)} u`.
  have hsum1 : Summable fun k : ℕ ↦
      (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) ψ₀ t * u t := by
    have hrew : ∀ k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) ψ₀ t * u t =
        (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, ψ₀ t * iteratedDeriv (2 * k) u t := fun k ↦ by
      rw [integral_mul_iteratedDeriv_eq hψ₀_smooth hu hψ₀_supp (2 * k), pow_mul]; norm_num
    simp_rw [hrew]
    refine Summable.of_norm ?_
    refine summable_of_le_half_pow (C := ∫ t : ℝ, ‖ψ₀ t‖) (fun _ ↦ norm_nonneg _) fun k hk ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (symCoeff_nonneg ha0 ha2 k), norm_pow, norm_neg, norm_one, one_pow, mul_one]
    have hcM : c k * M k ≤ (1 / 2 : ℝ) ^ k :=
      (mul_le_mul_of_nonneg_left (hM'_ge_M k) (symCoeff_nonneg ha0 ha2 k)).trans (ha_dom k hk)
    have hint_le : ‖∫ t : ℝ, ψ₀ t * iteratedDeriv (2 * k) u t‖ ≤ (∫ t : ℝ, ‖ψ₀ t‖) * M k := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      refine integral_mono
        ((hψ₀_smooth.continuous.mul (hu.continuous_iteratedDeriv (2 * k)
          (natCast_le_infty _))).norm.integrable_of_hasCompactSupport (hψ₀_supp.mul_right.norm))
        (hψ₀_int_norm.mul_const (M k)) fun t ↦ ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hu_bd k t) (norm_nonneg _)
    calc c k * ‖∫ t : ℝ, ψ₀ t * iteratedDeriv (2 * k) u t‖
        ≤ c k * ((∫ t : ℝ, ‖ψ₀ t‖) * M k) :=
          mul_le_mul_of_nonneg_left hint_le (symCoeff_nonneg ha0 ha2 k)
      _ = (∫ t : ℝ, ‖ψ₀ t‖) * (c k * M k) := by ring
      _ ≤ (∫ t : ℝ, ‖ψ₀ t‖) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hcM (integral_nonneg fun _ ↦ norm_nonneg _)
  have hsum2 : Summable fun k : ℕ ↦
      (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) w t * u t :=
    summable_exp_dom_coeff_integral hM0_nn (fun k ↦ symCoeff_nonneg ha0 ha2 k) hcCw hwu_int hwu_bd
  rw [hterm1, hterm2, ← hsum1.tsum_add hsum2]
  -- Now split `u = v₀ + v₁` where `v₀ = χ * u` (compactly supported) and `v₁ = (1 - χ) * u`.
  let v₀ : ℝ → ℂ := fun t ↦ (χ t : ℂ) * u t
  let v₁ : ℝ → ℂ := fun t ↦ η t * u t
  have hv₀_smooth : ContDiff ℝ ∞ v₀ := (Complex.ofRealCLM.contDiff.comp hχ_smooth).mul hu
  have hv₀_supp : HasCompactSupport v₀ := hχ_supp.comp_left Complex.ofReal_zero |>.mul_right
  have hv₁_bd : ∀ k t, ‖iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t‖ ≤
      C_w (2 * k) * M 0 * Real.exp (-|t| / 2) := by
    intro k t
    by_cases ht : |t| < ε / 2
    · have ht_mem : t ∈ χ ⁻¹' {1} :=
        interior_subset (hχ_one ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩)
      have hχ1 : χ t = 1 := Set.mem_singleton_iff.mp ht_mem
      simp only [v₁, η, hχ1, sub_self, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero]
      have hC := hCw_nn (2 * k)
      positivity
    · push Not at ht
      have hη1 : ‖η t‖ ≤ 1 := by
        simp only [η, Complex.norm_real, Real.norm_eq_abs]
        have hrng := hχ_range (Set.mem_range_self t)
        rw [abs_le]; constructor <;> linarith [hrng.1, hrng.2]
      have hu0 : ‖u t‖ ≤ M 0 := by simpa using hu_bd 0 t
      have hv1_le : ‖v₁ t‖ ≤ M 0 := by
        dsimp only [v₁]; rw [norm_mul]
        calc ‖η t‖ * ‖u t‖ ≤ 1 * M 0 := mul_le_mul hη1 hu0 (norm_nonneg _) zero_le_one
          _ = M 0 := one_mul _
      have hphi := norm_iteratedDeriv_kernelPhi_le ha0 ha2 hε (2 * k) ht
      have hraw := hCw_ge_raw (2 * k)
      rw [norm_mul]
      calc ‖iteratedDeriv (2 * k) (kernelPhi a) t‖ * ‖v₁ t‖
          ≤ (2 * (4 / ε) ^ (2 * k + 1) * ((2 * k + 1)! : ℝ) * Real.exp (-|t| / 2)) * M 0 :=
            mul_le_mul hphi hv1_le (norm_nonneg _) (by positivity)
        _ ≤ (C_w (2 * k) * Real.exp (-|t| / 2)) * M 0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hraw (Real.exp_pos _).le) hM0_nn
        _ = C_w (2 * k) * M 0 * Real.exp (-|t| / 2) := by ring
  have hv₁_int : ∀ k, Integrable (fun t : ℝ ↦ iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t) :=
    fun k ↦ (integrable_exp_neg_half_abs.const_mul (C_w (2 * k) * M 0)).mono'
      ((((contDiff_kernelPhi ha0 ha2).continuous_iteratedDeriv (2 * k) (natCast_le_infty _)).mul
        (hη_smooth.continuous.mul hu.continuous)).aestronglyMeasurable)
      (.of_forall fun t ↦ hv₁_bd k t)
  have hcombine : ∀ k : ℕ,
      (c k : ℂ) * (-1 : ℂ) ^ k * (∫ t : ℝ, iteratedDeriv (2 * k) ψ₀ t * u t) +
        (c k : ℂ) * (-1 : ℂ) ^ k * (∫ t : ℝ, iteratedDeriv (2 * k) w t * u t) =
      (c k : ℂ) * (-1 : ℂ) ^ k * (∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₀ t) +
        (c k : ℂ) * (-1 : ℂ) ^ k * (∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t) := by
    intro k
    rw [← mul_add, ← mul_add]
    congr 1
    have hint_a : Integrable (fun t : ℝ ↦ iteratedDeriv (2 * k) ψ₀ t * u t) :=
      ((hψ₀_smooth.continuous_iteratedDeriv (2 * k) (natCast_le_infty _)).mul
        hu.continuous).integrable_of_hasCompactSupport
        ((hasCompactSupport_iteratedDeriv hψ₀_supp (2 * k)).mul_right)
    have hint_c : Integrable (fun t : ℝ ↦ iteratedDeriv (2 * k) (kernelPhi a) t * v₀ t) :=
      (((contDiff_kernelPhi ha0 ha2).continuous_iteratedDeriv (2 * k) (natCast_le_infty _)).mul
        hv₀_smooth.continuous).integrable_of_hasCompactSupport (hv₀_supp.mul_left)
    rw [← integral_add hint_a (hwu_int k), ← integral_add hint_c (hv₁_int k)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hphi_split : kernelPhi a = fun s ↦ ψ₀ s + w s := by
      ext s; dsimp only [ψ₀, w, η]; push_cast; ring
    have hd_split : iteratedDeriv (2 * k) (kernelPhi a) t =
        iteratedDeriv (2 * k) ψ₀ t + iteratedDeriv (2 * k) w t := by
      conv_lhs => rw [hphi_split]
      exact congrFun (iteratedDeriv_add_of_contDiff hψ₀_smooth hw_smooth (2 * k)) t
    have hu_split : u t = v₀ t + v₁ t := by
      dsimp only [v₀, v₁, η]; push_cast; ring
    rw [hd_split, ← add_mul, ← mul_add, ← hu_split]
  simp_rw [hcombine]
  have hsum_v1 : Summable fun k : ℕ ↦
      (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t :=
    summable_exp_dom_coeff_integral hM0_nn (fun k ↦ symCoeff_nonneg ha0 ha2 k) hcCw hv₁_int hv₁_bd
  have hsum_v0 : Summable fun k : ℕ ↦
      (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₀ t := by
    have hdiff : (fun k : ℕ ↦
        (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₀ t) =
        fun k ↦
          ((c k : ℂ) * (-1 : ℂ) ^ k * (∫ t : ℝ, iteratedDeriv (2 * k) ψ₀ t * u t) +
            (c k : ℂ) * (-1 : ℂ) ^ k * (∫ t : ℝ, iteratedDeriv (2 * k) w t * u t)) -
          (c k : ℂ) * (-1 : ℂ) ^ k * ∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t := by
      ext k; rw [hcombine k]; ring
    rw [hdiff]
    exact (hsum1.add hsum2).sub hsum_v1
  rw [hsum_v0.tsum_add hsum_v1]
  have hpart0 : (∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k *
      ∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₀ t) = u 0 := by
    rw [tsum_symCoeff_integral_iteratedDeriv_kernelPhi_mul ha0 ha2 hv₀_smooth hv₀_supp]
    have h0mem : (0 : ℝ) ∈ χ ⁻¹' {1} :=
      interior_subset (hχ_one ⟨by linarith, by linarith⟩)
    simp [v₀, Set.mem_singleton_iff.mp h0mem]
  have hpart1 : (∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k *
      ∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t) = 0 := by
    let G : ℕ → ℝ → ℂ := fun k t ↦
      (c k : ℂ) * (-1 : ℂ) ^ k * (iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t)
    have hG_bd : ∀ k t, ‖G k t‖ ≤ c k * C_w (2 * k) * M 0 * Real.exp (-|t| / 2) := by
      intro k t
      dsimp only [G, c]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (symCoeff_nonneg ha0 ha2 k), norm_pow, norm_neg, norm_one, one_pow, mul_one]
      calc symCoeff a k * ‖iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t‖
          ≤ symCoeff a k * (C_w (2 * k) * M 0 * Real.exp (-|t| / 2)) :=
            mul_le_mul_of_nonneg_left (hv₁_bd k t) (symCoeff_nonneg ha0 ha2 k)
        _ = symCoeff a k * C_w (2 * k) * M 0 * Real.exp (-|t| / 2) := by ring
    have hG_int : ∀ k : ℕ, Integrable (G k) := fun k ↦
      (integrable_exp_neg_half_abs.const_mul (c k * C_w (2 * k) * M 0)).mono'
        ((continuous_const.mul (((contDiff_kernelPhi ha0 ha2).continuous_iteratedDeriv (2 * k)
          (natCast_le_infty _)).mul (hη_smooth.continuous.mul hu.continuous))).aestronglyMeasurable)
        (.of_forall fun t ↦ hG_bd k t)
    have hG_sum : Summable fun k : ℕ ↦ ∫ t : ℝ, ‖G k t‖ :=
      summable_exp_dom_integral hM0_nn hcCw hG_int hG_bd
    have hrew_G : (∑' k : ℕ, (c k : ℂ) * (-1 : ℂ) ^ k *
          ∫ t : ℝ, iteratedDeriv (2 * k) (kernelPhi a) t * v₁ t) =
        ∑' k : ℕ, ∫ t : ℝ, G k t :=
      tsum_congr fun k ↦ (integral_const_mul _ _).symm
    rw [hrew_G, MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum]
    refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
    simp only [Pi.zero_apply]
    have hfac_t : (fun k : ℕ ↦ G k t) = fun k ↦
        ((c k : ℂ) * (-1 : ℂ) ^ k * iteratedDeriv (2 * k) (kernelPhi a) t) * v₁ t := by
      ext k; dsimp only [G]; ring
    rw [hfac_t, tsum_mul_right]
    by_cases ht : t = 0
    · subst ht
      have h0mem : (0 : ℝ) ∈ χ ⁻¹' {1} :=
        interior_subset (hχ_one ⟨by linarith, by linarith⟩)
      simp [v₁, η, Set.mem_singleton_iff.mp h0mem]
    · rw [tsum_symCoeff_iteratedDeriv_kernelPhi_eq_zero ha0 ha2 ht, zero_mul]
  rw [hpart0, hpart1, add_zero]

end OneDimHelpers

end TopologicalGroup
