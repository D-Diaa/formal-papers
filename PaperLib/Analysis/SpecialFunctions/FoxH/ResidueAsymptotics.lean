module

public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Residue Asymptotics for the Meijer $G$-Function

Right-half-plane Cauchy residue contour shifting and large-argument ($z \to \infty$) Slater
asymptotic theory for `Real.meijerG`: Slater residue expansions, kernel analyticity and vertical
Stirling integrability, contour shifts with $O(z^{-\sigma_2})$ remainders, big-$O$ and asymptotic
equivalences as $z \to \infty$, and concrete non-vacuity and sharpness witnesses.

## Main declarations

* `Real.meijerGSlaterCoeff`, `Real.meijerGSlaterCoeff_def`, `Real.meijerGSlaterCoeff_apply`,
  `Real.meijerGSlaterCoeff_ne_zero`, `Real.meijerGSlaterTerm`, `Real.meijerGSlaterTerm_def`,
  `Real.meijerGSlaterTerm_apply`, `Real.meijerGSlaterSum`, `Real.meijerGSlaterSum_def`,
  `Real.meijerGSlaterSum_apply`
* `Complex.differentiableAt_meijerGKernel`, `Complex.exists_vertical_strip_meijerGKernel_bound`,
  `Complex.verticalIntegrable_meijerGKernel`
* `Real.meijerG_shift_right_simple_poles`, `Real.norm_re_mellinInv_meijerGKernel_le`,
  `Real.exists_norm_re_mellinInv_meijerGKernel_le`
* `Real.meijerG_sub_slaterSum_isBigO`, `Real.meijerG_sub_leading_slaterTerm_isBigO`,
  `Real.meijerG_isEquivalent_leading_slaterTerm_atTop`,
  `Real.meijerG_isEquivalent_slaterSum_atTop`
* `Real.meijerGSlaterCoeff_one_add_inv`, `Real.meijerG_one_add_inv_shift_eq`,
  `Real.meijerG_one_add_inv_sub_inv_isBigO`, `Real.meijerG_one_add_inv_isEquivalent_inv`,
  `Real.meijerG_one_neg_one_witness`, `Real.not_meijerG_one_neg_one_isEquivalent_slaterSum`,
  `Real.meijerGSlaterCoeff_colliding_poles_zero`
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (u : ℂ) (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) u) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∏ i ∈ S, f i s) u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert i₀ S hi₀ ih =>
    rw [show (fun s : ℂ ↦ ∏ i ∈ insert i₀ S, f i s) = fun s ↦ f i₀ s * ∏ i ∈ S, f i s from
      funext fun s ↦ Finset.prod_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ S)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Slater Residue Coefficients, Terms, and Finite Sums -/

namespace Real

/-- The Slater simple-pole residue coefficient of `Real.meijerG m n a b` at $u = 1 - a_j$
($j < n$). -/
def meijerGSlaterCoeff (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (j : Fin p) : ℝ :=
  ((∏ k : Fin q with k.1 < m, Gamma (b k + 1 - a j)) *
    ∏ l : Fin p with l.1 < n ∧ l ≠ j, Gamma (a j - a l)) /
  ((∏ k : Fin q with m ≤ k.1, Gamma (a j - b k)) *
    ∏ l : Fin p with n ≤ l.1, Gamma (1 + a l - a j))

/-- Function-level unfolding lemma for `Real.meijerGSlaterCoeff`. -/
theorem meijerGSlaterCoeff_def (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) :
    meijerGSlaterCoeff m n a b = fun j ↦
      ((∏ k : Fin q with k.1 < m, Gamma (b k + 1 - a j)) *
        ∏ l : Fin p with l.1 < n ∧ l ≠ j, Gamma (a j - a l)) /
      ((∏ k : Fin q with m ≤ k.1, Gamma (a j - b k)) *
        ∏ l : Fin p with n ≤ l.1, Gamma (1 + a l - a j)) := by rfl

/-- Pointwise evaluation of `Real.meijerGSlaterCoeff`. -/
@[simp, grind =]
theorem meijerGSlaterCoeff_apply (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (j : Fin p) :
    meijerGSlaterCoeff m n a b j =
      ((∏ k : Fin q with k.1 < m, Gamma (b k + 1 - a j)) *
        ∏ l : Fin p with l.1 < n ∧ l ≠ j, Gamma (a j - a l)) /
      ((∏ k : Fin q with m ≤ k.1, Gamma (a j - b k)) *
        ∏ l : Fin p with n ≤ l.1, Gamma (1 + a l - a j)) := by rfl

/-- Nonvanishing criterion for `Real.meijerGSlaterCoeff` when none of the four Gamma product
arguments equals a nonpositive integer. -/
theorem meijerGSlaterCoeff_ne_zero {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ} {j : Fin p}
    (hb_num : ∀ k : Fin q, k.1 < m → ∀ r : ℕ, b k + 1 - a j ≠ -(r : ℝ))
    (ha_num : ∀ l : Fin p, l.1 < n → l ≠ j → ∀ r : ℕ, a j - a l ≠ -(r : ℝ))
    (hb_den : ∀ k : Fin q, m ≤ k.1 → ∀ r : ℕ, a j - b k ≠ -(r : ℝ))
    (ha_den : ∀ l : Fin p, n ≤ l.1 → ∀ r : ℕ, 1 + a l - a j ≠ -(r : ℝ)) :
    meijerGSlaterCoeff m n a b j ≠ 0 := by
  rw [meijerGSlaterCoeff_apply]
  refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_) <;>
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ Real.Gamma_ne_zero ?_
  · exact hb_num i (Finset.mem_filter.mp hi).2
  · exact ha_num i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
  · exact hb_den i (Finset.mem_filter.mp hi).2
  · exact ha_den i (Finset.mem_filter.mp hi).2

/-- The $j$-th Slater residue term `meijerGSlaterCoeff m n a b j * z ^ (a j - 1)`. -/
def meijerGSlaterTerm (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (j : Fin p) (z : ℝ) : ℝ :=
  meijerGSlaterCoeff m n a b j * z ^ (a j - 1)

/-- Function-level unfolding lemma for `Real.meijerGSlaterTerm`. -/
theorem meijerGSlaterTerm_def (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (j : Fin p) :
    meijerGSlaterTerm m n a b j = fun z ↦ meijerGSlaterCoeff m n a b j * z ^ (a j - 1) := by rfl

/-- Pointwise evaluation of `Real.meijerGSlaterTerm`. -/
@[simp, grind =]
theorem meijerGSlaterTerm_apply (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (j : Fin p) (z : ℝ) :
    meijerGSlaterTerm m n a b j z = meijerGSlaterCoeff m n a b j * z ^ (a j - 1) := by rfl

/-- The finite Slater residue sum over all leading simple $k = 0$ poles $u = 1 - a_j$ ($j < n$).
-/
def meijerGSlaterSum (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) : ℝ :=
  ∑ j : Fin p with j.1 < n, meijerGSlaterTerm m n a b j z

/-- Function-level unfolding lemma for `Real.meijerGSlaterSum`. -/
theorem meijerGSlaterSum_def (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) :
    meijerGSlaterSum m n a b = fun z ↦
      ∑ j : Fin p with j.1 < n, meijerGSlaterTerm m n a b j z := by rfl

/-- Pointwise evaluation of `Real.meijerGSlaterSum`. -/
@[simp, grind =]
theorem meijerGSlaterSum_apply (m n : ℕ) {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (z : ℝ) :
    meijerGSlaterSum m n a b z =
      ∑ j : Fin p with j.1 < n, meijerGSlaterTerm m n a b j z := by rfl

end Real

/-! ### 2. Kernel Holomorphicity, Vertical Strip Bounds, and Vertical Integrability -/

namespace Complex

/-- Holomorphicity criterion for `Complex.meijerGKernel`: since `(Gamma _)⁻¹` is entire,
`meijerGKernel m n a b` is complex-differentiable at `u` whenever none of the numerator Gamma
arguments `b k + u` ($k < m$) or `1 - a j - u` ($j < n$) equals a nonpositive integer. -/
theorem differentiableAt_meijerGKernel {m n p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) {u : ℂ}
    (hb_num : ∀ k : Fin q, k.1 < m → ∀ r : ℕ, b k + u ≠ -(r : ℂ))
    (ha_num : ∀ j : Fin p, j.1 < n → ∀ r : ℕ, 1 - a j - u ≠ -(r : ℂ)) :
    DifferentiableAt ℂ (meijerGKernel m n a b) u := by
  rw [show meijerGKernel m n a b = fun s : ℂ ↦
      (∏ k : Fin q, if k.1 < m then Gamma (b k + s) else (Gamma (1 - b k - s))⁻¹) *
        (∏ j : Fin p, if j.1 < n then Gamma (1 - a j - s) else (Gamma (a j + s))⁻¹) from
    funext fun s ↦ meijerGKernel_def m n a b s]
  refine (differentiableAt_finset_prod Finset.univ _ u fun k _ ↦ ?_).mul
    (differentiableAt_finset_prod Finset.univ _ u fun j _ ↦ ?_)
  · by_cases hk : k.1 < m <;> simp only [hk, ↓reduceIte]
    · exact (differentiableAt_Gamma _ (hb_num k hk)).comp u (by fun_prop)
    · exact (differentiable_one_div_Gamma _).comp u (by fun_prop)
  · by_cases hj : j.1 < n <;> simp only [hj, ↓reduceIte]
    · exact (differentiableAt_Gamma _ (ha_num j hj)).comp u (by fun_prop)
    · exact (differentiable_one_div_Gamma _).comp u (by fun_prop)

private lemma rpow_bounds_of_half_le_le_two {y t μ : ℝ} (ht : 0 < |t|)
    (hlo : 1 / 2 * |t| ≤ |y|) (hhi : |y| ≤ 2 * |t|) :
    min ((1 / 2 : ℝ) ^ μ) ((2 : ℝ) ^ μ) * |t| ^ μ ≤ |y| ^ μ ∧
    |y| ^ μ ≤ max ((1 / 2 : ℝ) ^ μ) ((2 : ℝ) ^ μ) * |t| ^ μ := by
  have hy : 0 < |y| := by linarith
  rcases le_total 0 μ with hμ | hμ
  · exact ⟨(by rw [Real.mul_rpow (by positivity) ht.le]; gcongr; exact min_le_left _ _ :
      _ ≤ (1 / 2 * |t|) ^ μ).trans (Real.rpow_le_rpow (by positivity) hlo hμ),
      (Real.rpow_le_rpow hy.le hhi hμ).trans (by
        rw [Real.mul_rpow (by positivity) ht.le]; gcongr; exact le_max_right _ _)⟩
  · exact ⟨(by rw [Real.mul_rpow (by positivity) ht.le]; gcongr; exact min_le_right _ _ :
      _ ≤ (2 * |t|) ^ μ).trans (Real.rpow_le_rpow_of_nonpos hy hhi hμ),
      (Real.rpow_le_rpow_of_nonpos (by positivity) hlo hμ).trans (by
        rw [Real.mul_rpow (by positivity) ht.le]; gcongr; exact le_max_left _ _)⟩

private lemma exists_vertical_strip_Gamma_shift_bounds (u : ℂ) {σ₁ σ₂ : ℝ} (_hσ : σ₁ ≤ σ₂) :
    ∃ c₁ c₂ μ₁ μ₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        c₁ * |t| ^ μ₁ * Real.exp (-Real.pi / 2 * |t|) ≤
          ‖Gamma (u + ((σ : ℂ) + (t : ℂ) * I))‖ ∧
        ‖Gamma (u + ((σ : ℂ) + (t : ℂ) * I))‖ ≤
          c₂ * |t| ^ μ₂ * Real.exp (-Real.pi / 2 * |t|) := by
  obtain ⟨l₀, u₀, hl₀, hu₀, hG⟩ := exists_vertical_strip_Gamma_bounds (u.re + σ₁) (u.re + σ₂)
  let μ₁ := u.re + σ₁ - 1 / 2; let μ₂ := u.re + σ₂ - 1 / 2
  let K₁ := min ((1 / 2 : ℝ) ^ μ₁) ((2 : ℝ) ^ μ₁)
  let K₂ := max ((1 / 2 : ℝ) ^ μ₂) ((2 : ℝ) ^ μ₂)
  let E := Real.pi * |u.im| / 2
  have hK₁ : 0 < K₁ := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hK₂ : 0 < K₂ := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨l₀ * K₁ * Real.exp (-E), u₀ * K₂ * Real.exp E, μ₁, μ₂, max 1 (2 * (|u.im| + 1)),
    by positivity, by positivity, le_max_left 1 _, fun σ hσm t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ((le_max_left 1 _).trans ht)
  have hT_bd : 2 * (|u.im| + 1) ≤ |t| := (le_max_right 1 _).trans ht
  let x := u.re + σ; let y := u.im + t
  have hx_mem : x ∈ Icc (u.re + σ₁) (u.re + σ₂) := ⟨by linarith [hσm.1], by linarith [hσm.2]⟩
  have htri : |t| ≤ |y| + |u.im| := by
    simpa only [show t = y + (-u.im) by dsimp [y]; ring, abs_neg] using abs_add_le y (-u.im)
  have hy_lo : (1 / 2 : ℝ) * |t| ≤ |y| := by linarith [abs_nonneg u.im]
  have hy_hi : |y| ≤ 2 * |t| := by
    have := abs_add_le u.im t; dsimp [y]; linarith [abs_nonneg u.im]
  have hy1 : 1 ≤ |y| := by linarith [abs_nonneg u.im]
  obtain ⟨hGlo, hGhi⟩ := hG x hx_mem y hy1
  rw [show u + ((σ : ℂ) + (t : ℂ) * I) = (x : ℂ) + (y : ℂ) * I from by
    apply Complex.ext <;> simp [x, y]]
  have hexp_lo : Real.exp (-E) * Real.exp (-Real.pi / 2 * |t|) ≤
      Real.exp (-Real.pi * |y| / 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have := abs_add_le u.im t; dsimp [E, y]; nlinarith [Real.pi_pos]
  have hexp_hi : Real.exp (-Real.pi * |y| / 2) ≤
      Real.exp E * Real.exp (-Real.pi / 2 * |t|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; dsimp [E]; nlinarith [Real.pi_pos]
  have hpow_lo : K₁ * |t| ^ μ₁ ≤ |y| ^ (x - 1 / 2) :=
    (rpow_bounds_of_half_le_le_two ht_pos hy_lo hy_hi).1.trans
      (Real.rpow_le_rpow_of_exponent_le hy1 (by dsimp [μ₁, x]; linarith [hx_mem.1]))
  have hpow_hi : |y| ^ (x - 1 / 2) ≤ K₂ * |t| ^ μ₂ :=
    (Real.rpow_le_rpow_of_exponent_le hy1 (by dsimp [μ₂, x]; linarith [hx_mem.2])).trans
      (rpow_bounds_of_half_le_le_two ht_pos hy_lo hy_hi).2
  refine ⟨le_trans ?_ hGlo, le_trans hGhi ?_⟩
  · rw [show l₀ * K₁ * Real.exp (-E) * |t| ^ μ₁ * Real.exp (-Real.pi / 2 * |t|) =
      l₀ * (K₁ * |t| ^ μ₁) * (Real.exp (-E) * Real.exp (-Real.pi / 2 * |t|)) by ring]; gcongr
  · rw [show u₀ * K₂ * Real.exp E * |t| ^ μ₂ * Real.exp (-Real.pi / 2 * |t|) =
      u₀ * (K₂ * |t| ^ μ₂) * (Real.exp E * Real.exp (-Real.pi / 2 * |t|)) by ring]; gcongr

private lemma exists_strip_prod_Gamma_add_bounds {ι : Type*} (S : Finset ι) (w : ι → ℂ)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ c₁ c₂ μ₁ μ₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        c₁ * |t| ^ μ₁ * Real.exp (-Real.pi * (S.card : ℝ) / 2 * |t|) ≤
          ‖∏ i ∈ S, Gamma (w i + ((σ : ℂ) + (t : ℂ) * I))‖ ∧
        ‖∏ i ∈ S, Gamma (w i + ((σ : ℂ) + (t : ℂ) * I))‖ ≤
          c₂ * |t| ^ μ₂ * Real.exp (-Real.pi * (S.card : ℝ) / 2 * |t|) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, 0, 0, 1, one_pos, one_pos, le_rfl, fun _ _ _ _ ↦ by simp⟩
  | insert i₀ S hi₀ ih =>
    obtain ⟨a₁, a₂, α₁, α₂, T₁, ha₁, ha₂, hT₁, h₁⟩ :=
      exists_vertical_strip_Gamma_shift_bounds (w i₀) hσ
    obtain ⟨b₁, b₂, β₁, β₂, T₂, hb₁, hb₂, hT₂, h₂⟩ := ih
    refine ⟨a₁ * b₁, a₂ * b₂, α₁ + β₁, α₂ + β₂, max T₁ T₂, mul_pos ha₁ hb₁, mul_pos ha₂ hb₂,
      le_max_of_le_left hT₁, fun σ hσm t ht ↦ ?_⟩
    have ht_pos : 0 < |t| := zero_lt_one.trans_le ((le_max_of_le_left hT₁).trans ht)
    obtain ⟨h1lo, h1hi⟩ := h₁ σ hσm t ((le_max_left T₁ T₂).trans ht)
    obtain ⟨h2lo, h2hi⟩ := h₂ σ hσm t ((le_max_right T₁ T₂).trans ht)
    rw [Finset.prod_insert hi₀, norm_mul, Finset.card_insert_of_notMem hi₀, Nat.cast_add,
      Nat.cast_one, Real.rpow_add ht_pos, Real.rpow_add ht_pos,
      show Real.exp (-Real.pi * ((S.card : ℝ) + 1) / 2 * |t|) =
        Real.exp (-Real.pi / 2 * |t|) * Real.exp (-Real.pi * (S.card : ℝ) / 2 * |t|) from by
          rw [← Real.exp_add]; congr 1; ring]
    exact ⟨le_trans (by ring_nf; rfl) (mul_le_mul h1lo h2lo (by positivity) (norm_nonneg _)),
      (mul_le_mul h1hi h2hi (norm_nonneg _) (by positivity)).trans_eq (by ring)⟩

private lemma exists_strip_prod_Gamma_sub_bounds {ι : Type*} (S : Finset ι) (w : ι → ℂ)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ c₁ c₂ μ₁ μ₂ T₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        c₁ * |t| ^ μ₁ * Real.exp (-Real.pi * (S.card : ℝ) / 2 * |t|) ≤
          ‖∏ i ∈ S, Gamma (w i - ((σ : ℂ) + (t : ℂ) * I))‖ ∧
        ‖∏ i ∈ S, Gamma (w i - ((σ : ℂ) + (t : ℂ) * I))‖ ≤
          c₂ * |t| ^ μ₂ * Real.exp (-Real.pi * (S.card : ℝ) / 2 * |t|) := by
  obtain ⟨c₁, c₂, μ₁, μ₂, T₀, hc₁, hc₂, hT₀, h⟩ :=
    exists_strip_prod_Gamma_add_bounds S w (neg_le_neg hσ)
  refine ⟨c₁, c₂, μ₁, μ₂, T₀, hc₁, hc₂, hT₀, fun σ hσm t ht ↦ ?_⟩
  rw [show (∏ i ∈ S, Gamma (w i - ((σ : ℂ) + (t : ℂ) * I))) =
      ∏ i ∈ S, Gamma (w i + (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) from
    Finset.prod_congr rfl fun i _ ↦ by congr 1; push_cast; ring, ← abs_neg t]
  exact h (-σ) ⟨neg_le_neg hσm.2, neg_le_neg hσm.1⟩ (-t) (by simpa using ht)

private lemma card_filter_lt_fin {p : ℕ} (n : ℕ) (hn : n ≤ p) :
    (Finset.univ.filter (fun j : Fin p ↦ j.1 < n)).card = n := by
  rw [show Finset.univ.filter (fun j : Fin p ↦ j.1 < n) =
      Finset.image (Fin.castLE hn) Finset.univ from by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩,
    Finset.card_image_of_injective _ (Fin.castLE_injective hn), Finset.card_univ, Fintype.card_fin]

private lemma card_filter_not_lt_fin {p : ℕ} (n : ℕ) (hn : n ≤ p) :
    ((Finset.univ.filter fun j : Fin p ↦ ¬ j.1 < n).card : ℝ) = (p : ℝ) - n := by
  have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
    (p := fun j : Fin p ↦ j.1 < n)
  rw [Finset.card_univ, Fintype.card_fin, card_filter_lt_fin n hn] at hp
  rw [show (Finset.univ.filter fun j : Fin p ↦ ¬ j.1 < n).card = p - n by omega, Nat.cast_sub hn]

/-- Uniform vertical-strip Stirling bound for `Complex.meijerGKernel`: on every compact vertical
strip `σ ∈ [σ₁, σ₂]` and large `|t| ≥ T₀`, `‖meijerGKernel m n a b (σ + t * I)‖` is bounded by
`C * |t| ^ μ * exp (-π * (2 * (m + n) - (p + q)) / 2 * |t|)`. -/
theorem exists_vertical_strip_meijerGKernel_bound {m n p q : ℕ}
    (a : Fin p → ℂ) (b : Fin q → ℂ) (hm : m ≤ q) (hn : n ≤ p) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ C μ T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖meijerGKernel m n a b ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          C * |t| ^ μ *
            Real.exp (-Real.pi * ((2 * (m + n) : ℝ) - (p + q : ℝ)) / 2 * |t|) := by
  let Sq₁ := Finset.univ.filter fun k : Fin q ↦ k.1 < m
  let Sq₂ := Finset.univ.filter fun k : Fin q ↦ ¬ k.1 < m
  let Sp₁ := Finset.univ.filter fun j : Fin p ↦ j.1 < n
  let Sp₂ := Finset.univ.filter fun j : Fin p ↦ ¬ j.1 < n
  obtain ⟨_, c₁, _, μ₁, T₁, _, hc₁, hT₁, hb₁⟩ := exists_strip_prod_Gamma_add_bounds Sq₁ b hσ
  obtain ⟨_, c₂, _, μ₂, T₂, _, hc₂, hT₂, hb₂⟩ :=
    exists_strip_prod_Gamma_sub_bounds Sp₁ (fun j ↦ 1 - a j) hσ
  obtain ⟨c₃, _, μ₃, _, T₃, hc₃, _, hT₃, hb₃⟩ :=
    exists_strip_prod_Gamma_sub_bounds Sq₂ (fun k ↦ 1 - b k) hσ
  obtain ⟨c₄, _, μ₄, _, T₄, hc₄, _, hT₄, hb₄⟩ := exists_strip_prod_Gamma_add_bounds Sp₂ a hσ
  let T₀ := max (max T₁ T₂) (max T₃ T₄)
  have hT₀ : 1 ≤ T₀ := hT₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨(c₁ * c₂) / (c₃ * c₄), (μ₁ + μ₂) - (μ₃ + μ₄), T₀, by positivity, hT₀,
    fun σ hσm t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := zero_lt_one.trans_le (hT₀.trans ht)
  rw [show meijerGKernel m n a b ((σ : ℂ) + (t : ℂ) * I) =
      ((∏ k ∈ Sq₁, Gamma (b k + ((σ : ℂ) + (t : ℂ) * I))) *
        (∏ j ∈ Sp₁, Gamma (1 - a j - ((σ : ℂ) + (t : ℂ) * I)))) /
      ((∏ k ∈ Sq₂, Gamma (1 - b k - ((σ : ℂ) + (t : ℂ) * I))) *
        (∏ j ∈ Sp₂, Gamma (a j + ((σ : ℂ) + (t : ℂ) * I)))) from by
      rw [meijerGKernel_def]; simp only [Finset.prod_ite, Sq₁, Sq₂, Sp₁, Sp₂,
        Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv]; ring, norm_div, norm_mul, norm_mul]
  refine (div_le_div₀ (by positivity) (mul_le_mul
    (hb₁ σ hσm t (((le_max_left T₁ T₂).trans (le_max_left _ _)).trans ht)).2
    (hb₂ σ hσm t (((le_max_right T₁ T₂).trans (le_max_left _ _)).trans ht)).2
    (norm_nonneg _) (by positivity)) (by positivity) (mul_le_mul
    (hb₃ σ hσm t (((le_max_left T₃ T₄).trans (le_max_right _ _)).trans ht)).1
    (hb₄ σ hσm t (((le_max_right T₃ T₄).trans (le_max_right _ _)).trans ht)).1
    (by positivity) (norm_nonneg _))).trans_eq ?_
  have hc1 : (Sq₁.card : ℝ) = m := by exact_mod_cast card_filter_lt_fin m hm
  have hc2 : (Sp₁.card : ℝ) = n := by exact_mod_cast card_filter_lt_fin n hn
  have hc3 : (Sq₂.card : ℝ) = (q : ℝ) - m := card_filter_not_lt_fin m hm
  have hc4 : (Sp₂.card : ℝ) = (p : ℝ) - n := card_filter_not_lt_fin n hn
  rw [Real.rpow_sub ht_pos, Real.rpow_add ht_pos, Real.rpow_add ht_pos,
    show Real.exp (-Real.pi * ((2 * (m + n) : ℝ) - (p + q : ℝ)) / 2 * |t|) =
      (Real.exp (-Real.pi * (Sq₁.card : ℝ) / 2 * |t|) *
        Real.exp (-Real.pi * (Sp₁.card : ℝ) / 2 * |t|)) /
      (Real.exp (-Real.pi * (Sq₂.card : ℝ) / 2 * |t|) *
        Real.exp (-Real.pi * (Sp₂.card : ℝ) / 2 * |t|)) from by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, hc1, hc2, hc3, hc4]; congr 1; ring]
  field_simp [hc₃.ne', hc₄.ne', (Real.rpow_pos_of_pos ht_pos _).ne', (Real.exp_pos _).ne']

private lemma exists_tail_integrableOn_rpow_mul_exp {C μ δ T₀ : ℝ}
    (hδ : 0 < δ) (hT₀ : 1 ≤ T₀) :
    ∃ M ≥ T₀, IntegrableOn (fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|))
      {t : ℝ | M ≤ |t|} := by
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (μ + 2) * Real.exp (-δ * r)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ + 2) δ hδ
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  refine ⟨max R T₀, le_max_right R T₀,
    ((integrable_inv_one_add_sq.const_mul (2 * |C|)).integrableOn).mono'
      (by fun_prop : Measurable
        fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|)).aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_le measurable_const measurable_norm)).mono fun t ht ↦ ?_)⟩
  have ht1 : 1 ≤ |t| := (hT₀.trans (le_max_right R T₀)).trans ht
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ht1
  have hball : |t| ^ (μ + 2) * Real.exp (-δ * |t|) ≤ 1 := by
    have hb := Metric.mem_ball.mp (hR |t| ((le_max_left R T₀).trans ht))
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hb; exact hb.le
  have hinv : (|t| ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
    have ht_sq : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith [ht1]
    rw [inv_le_comm₀ (sq_pos_of_pos ht_pos) (by positivity),
      show 2 * (1 + t ^ 2)⁻¹ = 2 / (1 + t ^ 2) by ring, inv_div, div_le_iff₀ (by positivity)]
    rw [sq_abs]; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
    abs_of_pos (Real.exp_pos _), mul_assoc |C|, show |t| ^ μ * Real.exp (-δ * |t|) =
      (|t| ^ (μ + 2) * Real.exp (-δ * |t|)) * (|t| ^ 2)⁻¹ from by
        rw [Real.rpow_add ht_pos, Real.rpow_two]; field_simp [(sq_pos_of_pos ht_pos).ne'],
    show 2 * |C| * (1 + t ^ 2)⁻¹ = |C| * (1 * (2 * (1 + t ^ 2)⁻¹)) by ring]
  gcongr

/-- Vertical integrability of `Complex.meijerGKernel` along `Re(u) = σ` whenever `m ≤ q`,
`n ≤ p`, `p + q < 2 * (m + n)`, and none of the numerator Gamma arguments hits a nonpositive
integer along `Re(u) = σ`. -/
theorem verticalIntegrable_meijerGKernel {m n p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hm : m ≤ q) (hn : n ≤ p) (hconv : p + q < 2 * (m + n)) {σ : ℝ}
    (hb_num : ∀ k : Fin q, k.1 < m → ∀ r : ℕ, (b k).re + σ ≠ -(r : ℝ))
    (ha_num : ∀ j : Fin p, j.1 < n → ∀ r : ℕ, 1 - (a j).re - σ ≠ -(r : ℝ)) :
    VerticalIntegrable (meijerGKernel m n a b) σ := by
  have hcont : Continuous fun t : ℝ ↦ meijerGKernel m n a b ((σ : ℂ) + (t : ℂ) * I) :=
    continuous_iff_continuousAt.mpr fun t ↦ (differentiableAt_meijerGKernel a b
      (fun k hk r h ↦ hb_num k hk r (by simpa using congrArg re h))
      (fun j hj r h ↦ ha_num j hj r (by simpa using congrArg re h))).continuousAt.comp
      (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) (by fun_prop)
  obtain ⟨C, μ, T₀, _, hT₀, hbound⟩ :=
    exists_vertical_strip_meijerGKernel_bound a b hm hn (le_refl σ)
  have hdiff_pos : 0 < (2 * (m + n) : ℝ) - (p + q : ℝ) := sub_pos.mpr (by exact_mod_cast hconv)
  obtain ⟨M, hMT₀, htail_rpow⟩ := exists_tail_integrableOn_rpow_mul_exp (C := C) (μ := μ)
    (by positivity : 0 < Real.pi * ((2 * (m + n) : ℝ) - (p + q : ℝ)) / 2) hT₀
  have htail : IntegrableOn (fun t : ℝ ↦ meijerGKernel m n a b ((σ : ℂ) + (t : ℂ) * I))
      {t : ℝ | M ≤ |t|} := htail_rpow.mono' hcont.aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_le measurable_const measurable_norm)).mono fun t ht ↦ by
      simpa [div_eq_mul_inv] using hbound σ (left_mem_Icc.mpr le_rfl) t (hMT₀.trans ht))
  rw [VerticalIntegrable, ← integrableOn_univ, show (univ : Set ℝ) =
      Icc (-M) M ∪ {t : ℝ | M ≤ |t|} from by
    ext t; simp only [mem_univ, mem_union, mem_Icc, mem_ofPred_eq, true_iff]
    exact if hle : |t| ≤ M then Or.inl (abs_le.mp hle) else Or.inr (le_of_not_ge hle)]
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).union htail

end Complex

/-! ### 3. Cauchy Rectangle Contour Shift and Remainder Bounds -/

namespace Real

private lemma tendsto_meijerGKernel_horizontal {m n p q : ℕ}
    (a : Fin p → ℂ) (b : Fin q → ℂ) (hm : m ≤ q) (hn : n ≤ p)
    (hconv : p + q < 2 * (m + n)) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Icc σ₁ σ₂,
      ‖Complex.meijerGKernel m n a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
  obtain ⟨C, μ, T₁, _, hT₁, hbound⟩ :=
    Complex.exists_vertical_strip_meijerGKernel_bound a b hm hn hσ
  let δ := Real.pi * ((2 * (m + n) : ℝ) - (p + q : ℝ)) / 2
  have hdiff_pos : 0 < (2 * (m + n) : ℝ) - (p + q : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hconv)
  have hlim : Tendsto (fun r : ℝ ↦ C * (r ^ μ * Real.exp (-δ * r))) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero μ δ
      (by dsimp [δ]; positivity)).const_mul C
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨max R T₁, fun t ht σ hσm ↦ ?_⟩
  have ht_pos : 0 < |t| := zero_lt_one.trans_le (hT₁.trans ((le_max_right R T₁).trans ht))
  have hdist := Metric.mem_ball.mp (hR |t| ((le_max_left R T₁).trans ht))
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
  exact (hbound σ hσm t ((le_max_right R T₁).trans ht)).trans
    (by convert hdist.le using 1; dsimp [δ]; ring_nf)

private lemma tendsto_sub_mul_Gamma_sub_right (u₀ : ℂ) :
    Tendsto (fun u : ℂ ↦ (u - u₀) * Complex.Gamma (u₀ - u)) (𝓝[≠] u₀) (𝓝 (-1)) := by
  have hslope := (by simpa using Complex.hasDerivAt_inv_Gamma_neg_nat 0 :
    HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) 1 0).tendsto_slope_zero
  simp only [zero_add, Complex.Gamma_zero, inv_zero, sub_zero, smul_eq_mul] at hslope
  have hinv : Tendsto (fun w : ℂ ↦ w * Complex.Gamma w) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) :=
    (by simpa using hslope.inv₀ one_ne_zero :
      Tendsto _ (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ))).congr fun w ↦ by simp [mul_comm]
  have hmap : Tendsto (fun u : ℂ ↦ u₀ - u) (𝓝[≠] u₀) (𝓝[≠] (0 : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨by rw [← sub_self u₀]; exact (continuous_const.sub continuous_id).continuousWithinAt,
      eventually_nhdsWithin_iff.mpr (.of_forall fun _ hu ↦ sub_ne_zero.mpr (Ne.symm hu))⟩
  exact (hinv.neg.comp hmap).congr fun u ↦ by dsimp only [Function.comp_apply]; ring

private lemma tendsto_sub_mul_meijerGKernel_cpow
    {m n p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) {z : ℝ} (hz : 0 < z)
    (j : Fin p) (hj : j.1 < n)
    (hb_num : ∀ k : Fin q, k.1 < m → ∀ r : ℕ, b k + (1 - a j) ≠ -(r : ℝ))
    (ha_num : ∀ l : Fin p, l.1 < n → l ≠ j → ∀ r : ℕ, (1 - a l) - (1 - a j) ≠ -(r : ℝ)) :
    Tendsto (fun u : ℂ ↦ (u - ((1 - a j : ℝ) : ℂ)) * ((z : ℂ) ^ (-u) *
        Complex.meijerGKernel m n (fun l ↦ (a l : ℂ)) (fun k ↦ (b k : ℂ)) u))
      (𝓝[≠] ((1 - a j : ℝ) : ℂ))
      (𝓝 (-((meijerGSlaterTerm m n a b j z : ℝ) : ℂ))) := by
  let u₀ : ℂ := ((1 - a j : ℝ) : ℂ)
  let K_b1 : ℂ → ℂ := fun u ↦ ∏ k : Fin q with k.1 < m, Complex.Gamma ((b k : ℂ) + u)
  let K_b2 : ℂ → ℂ := fun u ↦
    ∏ k : Fin q with m ≤ k.1, (Complex.Gamma (1 - (b k : ℂ) - u))⁻¹
  let K_a2 : ℂ → ℂ := fun u ↦ ∏ l : Fin p with n ≤ l.1, (Complex.Gamma ((a l : ℂ) + u))⁻¹
  let S_n : Finset (Fin p) := Finset.univ.filter fun l : Fin p ↦ l.1 < n
  let K_a1_rest : ℂ → ℂ := fun u ↦ ∏ l ∈ S_n.erase j, Complex.Gamma (1 - (a l : ℂ) - u)
  have hj_mem : j ∈ S_n := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hKb1_c : ContinuousAt K_b1 u₀ := (differentiableAt_finset_prod _ _ u₀ fun k hk ↦
    (Complex.differentiableAt_Gamma _ fun r hr ↦ hb_num k (Finset.mem_filter.mp hk).2 r
      (by simpa [u₀] using congrArg Complex.re hr)).comp u₀ (by fun_prop)).continuousAt
  have hKb2_c : ContinuousAt K_b2 u₀ := (differentiableAt_finset_prod _ _ u₀ fun _ _ ↦
    (Complex.differentiable_one_div_Gamma _).comp u₀ (by fun_prop)).continuousAt
  have hKa2_c : ContinuousAt K_a2 u₀ := (differentiableAt_finset_prod _ _ u₀ fun _ _ ↦
    (Complex.differentiable_one_div_Gamma _).comp u₀ (by fun_prop)).continuousAt
  have hKa1_c : ContinuousAt K_a1_rest u₀ := (differentiableAt_finset_prod _ _ u₀ fun l hl ↦
    (Complex.differentiableAt_Gamma _ fun r hr ↦ ha_num l
      (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2 (Finset.mem_erase.mp hl).1 r
      (by simpa [u₀] using congrArg Complex.re hr)).comp u₀ (by fun_prop)).continuousAt
  have hpow_c : ContinuousAt (fun u : ℂ ↦ (z : ℂ) ^ (-u)) u₀ :=
    continuousAt_const.cpow continuousAt_neg (Complex.ofReal_mem_slitPlane.mpr hz)
  have hmain := (((((hpow_c.tendsto.mono_left nhdsWithin_le_nhds).mul
    (tendsto_sub_mul_Gamma_sub_right u₀)).mul (hKb1_c.tendsto.mono_left nhdsWithin_le_nhds)).mul
    (hKb2_c.tendsto.mono_left nhdsWithin_le_nhds)).mul
    (hKa1_c.tendsto.mono_left nhdsWithin_le_nhds)).mul
    (hKa2_c.tendsto.mono_left nhdsWithin_le_nhds)
  have hrew : (fun u : ℂ ↦ (u - u₀) * ((z : ℂ) ^ (-u) *
      Complex.meijerGKernel m n (fun l ↦ (a l : ℂ)) (fun k ↦ (b k : ℂ)) u)) =
      fun u : ℂ ↦ (z : ℂ) ^ (-u) * ((u - u₀) * Complex.Gamma (u₀ - u)) *
        K_b1 u * K_b2 u * K_a1_rest u * K_a2 u := by
    ext u; rw [Complex.meijerGKernel_def]; simp only [Finset.prod_ite, K_b1, K_b2, K_a2, not_lt]
    rw [show (Finset.univ.filter fun l : Fin p ↦ l.1 < n) = S_n from rfl,
      ← Finset.mul_prod_erase S_n (fun l ↦ Complex.Gamma (1 - (a l : ℂ) - u)) hj_mem,
      show 1 - (a j : ℂ) - u = u₀ - u from by dsimp only [u₀]; push_cast; ring]
    dsimp only [K_a1_rest]; ring
  have hlim_eq : (z : ℂ) ^ (-u₀) * (-1) * K_b1 u₀ * K_b2 u₀ * K_a1_rest u₀ * K_a2 u₀ =
      -((meijerGSlaterTerm m n a b j z : ℝ) : ℂ) := by
    dsimp only [K_b1, K_b2, K_a1_rest, K_a2]
    rw [show -u₀ = ((a j - 1 : ℝ) : ℂ) by dsimp [u₀]; push_cast; ring,
      ← Complex.ofReal_cpow hz.le, show S_n.erase j =
        Finset.univ.filter fun l : Fin p ↦ l.1 < n ∧ l ≠ j from by ext l; simp [S_n, and_comm]]
    have h1 k : (b k : ℂ) + u₀ = ((b k + 1 - a j : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
    have h2 k : 1 - (b k : ℂ) - u₀ = ((a j - b k : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
    have h3 l : 1 - (a l : ℂ) - u₀ = ((a j - a l : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
    have h4 l : (a l : ℂ) + u₀ = ((1 + a l - a j : ℝ) : ℂ) := by dsimp [u₀]; push_cast; ring
    simp_rw [h1, h2, h3, h4, Complex.Gamma_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_prod]
    rw [meijerGSlaterTerm_apply, meijerGSlaterCoeff_apply]; push_cast
    simp only [Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv]
    ring
  rw [hrew, ← hlim_eq]; exact hmain

private lemma exists_strip_bounds_for_shift {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {σ₁ σ₂ : ℝ} (hσ₁ : MeijerGValidAbscissa m n a b σ₁) (_hσ₁₂ : σ₁ < σ₂)
    (hno_bdry : ∀ j : Fin p, j.1 < n → ∀ k : ℕ, 1 - a j + (k : ℝ) ≠ σ₂)
    (honly_k0 : ∀ j : Fin p, j.1 < n → ∀ k : ℕ, 1 ≤ k → 1 - a j + (k : ℝ) ∉ Ioo σ₁ σ₂) :
    ∃ u₁ u₂ : ℝ, u₁ < σ₁ ∧ σ₂ < u₂ ∧ (∀ k : Fin q, k.1 < m → -b k < u₁) ∧
      (∀ j : Fin p, j.1 < n → ∀ r : ℕ, 1 - a j + (r : ℝ) < u₂ →
        r = 0 ∧ 1 - a j ∈ Ioo σ₁ σ₂) := by
  obtain ⟨_, _, hb_ab, ha_ab⟩ := meijerGValidAbscissa_iff.mp hσ₁
  let Km : Finset (Fin q) := Finset.univ.filter fun k : Fin q ↦ k.1 < m
  let Kn : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j.1 < n
  have hu₁ : ∃ u₁ : ℝ, u₁ < σ₁ ∧ ∀ k : Fin q, k.1 < m → -b k < u₁ := by
    by_cases hKm : Km.Nonempty
    · have hL : Km.sup' hKm (fun k ↦ -b k) < σ₁ :=
        (Finset.sup'_lt_iff hKm).mpr fun k hk ↦ hb_ab k (Finset.mem_filter.mp hk).2
      exact ⟨(Km.sup' hKm (fun k ↦ -b k) + σ₁) / 2, by linarith, fun k hk ↦ by
        have hm : k ∈ Km := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        linarith [Finset.le_sup' (fun l ↦ -b l) hm]⟩
    · exact ⟨σ₁ - 1, by linarith, fun k hk ↦
        absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩ hKm⟩
  have hu₂ : ∃ u₂ : ℝ, σ₂ < u₂ ∧ ∀ j : Fin p, j.1 < n → ∀ r : ℕ,
      1 - a j + (r : ℝ) < u₂ → r = 0 ∧ 1 - a j ∈ Ioo σ₁ σ₂ := by
    by_cases hKn : Kn.Nonempty
    · let A_min : ℝ := Kn.inf' hKn fun j ↦ 1 - a j
      let N : ℕ := Nat.ceil (max 0 (σ₂ + 1 - A_min)) + 1
      let P := (Kn ×ˢ Finset.range N).filter fun jr : Fin p × ℕ ↦ σ₂ < 1 - a jr.1 + (jr.2 : ℝ)
      let M : ℝ := if hP : P.Nonempty then
          min (σ₂ + 1) (P.inf' hP fun jr ↦ 1 - a jr.1 + (jr.2 : ℝ))
        else σ₂ + 1
      have hM_gt : σ₂ < M := by
        dsimp only [M]; split_ifs with hP
        exacts [lt_min (by linarith) ((Finset.lt_inf'_iff hP).mpr fun jr h ↦
          (Finset.mem_filter.mp h).2), by linarith]
      refine ⟨M, hM_gt, fun j hj r hr ↦ ?_⟩
      have hrM : 1 - a j + (r : ℝ) < σ₂ + 1 := hr.trans_le (by
        dsimp only [M]; split_ifs <;> [exact min_le_left _ _; exact le_rfl])
      have hj_mem : j ∈ Kn := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hAmin_le : A_min ≤ 1 - a j := Finset.inf'_le (fun l ↦ 1 - a l) hj_mem
      have hr_lt_N : r < N := by
        by_contra hN; have hN_le : (N : ℝ) ≤ r := by exact_mod_cast le_of_not_gt hN
        have hceil := (le_max_right 0 (σ₂ + 1 - A_min)).trans (Nat.le_ceil _)
        dsimp [N] at hN_le; push_cast at hN_le; linarith
      have hnot_gt : ¬ σ₂ < 1 - a j + (r : ℝ) := fun hgt ↦ by
        have hmemP : (j, r) ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hj_mem, Finset.mem_range.mpr hr_lt_N⟩, hgt⟩
        have hinf_le : M ≤ 1 - a j + (r : ℝ) := by
          dsimp only [M]; split_ifs with hP
          exacts [(min_le_right _ _).trans (Finset.inf'_le
            (fun jr : Fin p × ℕ ↦ 1 - a jr.1 + (jr.2 : ℝ)) hmemP), absurd ⟨(j, r), hmemP⟩ hP]
        linarith
      have hmem_Ioo : 1 - a j + (r : ℝ) ∈ Ioo σ₁ σ₂ :=
        ⟨by linarith [ha_ab j hj, Nat.cast_nonneg (α := ℝ) r],
          lt_of_le_of_ne (le_of_not_gt hnot_gt) (hno_bdry j hj r)⟩
      have hr0 : r = 0 := by
        by_contra hrne; exact honly_k0 j hj r (Nat.pos_of_ne_zero hrne) hmem_Ioo
      subst hr0; exact ⟨rfl, by simpa using hmem_Ioo⟩
    · exact ⟨σ₂ + 1, by linarith, fun j hj ↦
        absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hKn⟩
  obtain ⟨u₁, hu₁_lt, hu₁_b⟩ := hu₁; obtain ⟨u₂, hu₂_gt, hu₂_a⟩ := hu₂
  exact ⟨u₁, u₂, hu₁_lt, hu₂_gt, hu₁_b, hu₂_a⟩

private lemma rpow_neg_le_max_on_Icc {z σ₁ σ₂ σ : ℝ} (hz : 0 < z) (hσ : σ ∈ Icc σ₁ σ₂) :
    z ^ (-σ) ≤ max (z ^ (-σ₁)) (z ^ (-σ₂)) := by
  rcases le_or_gt 1 z with hz1 | hz1
  · exact (Real.rpow_le_rpow_of_exponent_le hz1 (neg_le_neg hσ.1)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hz hz1.le (neg_le_neg hσ.2)).trans (le_max_right _ _)

private lemma verticalIntegrable_of_valid {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    (hconv : p + q < 2 * (m + n)) {σ : ℝ} (hσ : MeijerGValidAbscissa m n a b σ) :
    Complex.VerticalIntegrable
      (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) σ := by
  obtain ⟨hm, hn, hb, ha⟩ := meijerGValidAbscissa_iff.mp hσ
  exact Complex.verticalIntegrable_meijerGKernel _ _ hm hn hconv
    (fun k hk r ↦ by
      simp only [Complex.ofReal_re]; linarith [hb k hk, Nat.cast_nonneg (α := ℝ) r])
    (fun j hj r ↦ by
      simp only [Complex.ofReal_re]; linarith [ha j hj, Nat.cast_nonneg (α := ℝ) r])

private lemma meijerG_eq_mellinInv_of_valid {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {σ₁ z : ℝ} (hz : 0 < z) (hconv : p + q < 2 * (m + n))
    (hσ₁ : MeijerGValidAbscissa m n a b σ₁) :
    (meijerG m n a b z : ℂ) =
      mellinInv σ₁ (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z := by
  have hsep := hσ₁.meijerGSeparated; have hσ₀ := meijerGValidAbscissa_meijerGAbscissa hsep
  obtain ⟨hm, hn, hb₁, ha₁⟩ := meijerGValidAbscissa_iff.mp hσ₁
  obtain ⟨_, _, hb₀, ha₀⟩ := meijerGValidAbscissa_iff.mp hσ₀
  set σ₀ : ℝ := meijerGAbscissa m n a b
  let K : ℂ → ℂ := Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
  let Km : Finset (Fin q) := Finset.univ.filter fun k : Fin q ↦ k.1 < m
  let Kn : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j.1 < n
  let aS := if hKm : Km.Nonempty then Km.sup' hKm (fun k ↦ -b k) else min σ₁ σ₀ - 1
  let bS := if hKn : Kn.Nonempty then Kn.inf' hKn (fun j ↦ 1 - a j) else max σ₁ σ₀ + 1
  have ha_lt : aS < min σ₁ σ₀ := by
    dsimp only [aS]; split_ifs with hKm
    exacts [(Finset.sup'_lt_iff hKm).mpr fun k hk ↦
      lt_min (hb₁ k (Finset.mem_filter.mp hk).2) (hb₀ k (Finset.mem_filter.mp hk).2), by linarith]
  have hb_gt : max σ₁ σ₀ < bS := by
    dsimp only [bS]; split_ifs with hKn
    exacts [(Finset.lt_inf'_iff hKn).mpr fun j hj ↦
      max_lt (ha₁ j (Finset.mem_filter.mp hj).2) (ha₀ j (Finset.mem_filter.mp hj).2), by linarith]
  have hdiff : DifferentiableOn ℂ K {u : ℂ | aS < u.re ∧ u.re < bS} := fun u hu ↦
    (Complex.differentiableAt_meijerGKernel _ _ (fun k hk r h ↦ by
      have hm' : k ∈ Km := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hbk : -b k ≤ aS := by
        dsimp only [aS]; split_ifs with hK
        exacts [Finset.le_sup' (fun l ↦ -b l) hm', absurd ⟨k, hm'⟩ hK]
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [hu.1, Nat.cast_nonneg (α := ℝ) r]) (fun j hj r h ↦ by
      have hj' : j ∈ Kn := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have haj : bS ≤ 1 - a j := by
        dsimp only [bS]; split_ifs with hK
        exacts [Finset.inf'_le (fun l ↦ 1 - a l) hj', absurd ⟨j, hj'⟩ hK]
      have hre := congrArg Complex.re h; simp only [Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [hu.2, Nat.cast_nonneg (α := ℝ) r])).differentiableWithinAt
  exact (ofReal_meijerG_eq_mellinInv hz hsep).trans (mellinInv_eq_of_differentiableOn_strip
    ⟨ha_lt.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb_gt⟩
    ⟨ha_lt.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb_gt⟩ hz hdiff
    (verticalIntegrable_of_valid hconv hσ₀) (verticalIntegrable_of_valid hconv hσ₁)
    (tendsto_meijerGKernel_horizontal _ _ hm hn hconv min_le_max))

/-- **Rightward Cauchy rectangle contour shift across simple $k = 0$ poles**:
under `p + q < 2 * (m + n)` and `MeijerGValidAbscissa m n a b σ₁`, shifting the Mellin--Barnes
vertical contour from `σ₁` to `σ₂ > σ₁` when no pole `1 - a j + k` lies on `Re(u) = σ₂`, no
`k ≥ 1` pole lies in `(σ₁, σ₂)`, and the active $k = 0$ poles `1 - a j ∈ (σ₁, σ₂)` are pairwise
distinct yields the sum of Slater terms plus the shifted Mellin-inversion integral. -/
theorem meijerG_shift_right_simple_poles {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {σ₁ σ₂ z : ℝ} (hz : 0 < z) (hconv : p + q < 2 * (m + n))
    (hσ₁ : MeijerGValidAbscissa m n a b σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hno_bdry : ∀ j : Fin p, j.1 < n → ∀ k : ℕ, 1 - a j + (k : ℝ) ≠ σ₂)
    (honly_k0 : ∀ j : Fin p, j.1 < n → ∀ k : ℕ, 1 ≤ k → 1 - a j + (k : ℝ) ∉ Ioo σ₁ σ₂)
    (hdistinct : ∀ j₁ j₂ : Fin p, j₁.1 < n → j₂.1 < n →
      1 - a j₁ ∈ Ioo σ₁ σ₂ → 1 - a j₂ ∈ Ioo σ₁ σ₂ → j₁ ≠ j₂ → a j₁ ≠ a j₂) :
    meijerG m n a b z =
      (∑ j : Fin p with j.1 < n ∧ 1 - a j ∈ Ioo σ₁ σ₂,
        meijerGSlaterTerm m n a b j z) +
      (mellinInv σ₂ (Complex.meijerGKernel m n
        (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z).re := by
  classical
  obtain ⟨hm, hn, hb_ab, _⟩ := meijerGValidAbscissa_iff.mp hσ₁
  let K : ℂ → ℂ := Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
  let F : ℂ → ℂ := fun u ↦ (z : ℂ) ^ (-u) * K u
  let J : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j.1 < n ∧ 1 - a j ∈ Ioo σ₁ σ₂
  let S : Finset ℂ := J.image fun j : Fin p ↦ ((1 - a j : ℝ) : ℂ)
  obtain ⟨u₁, u₂, hu₁_lt, hu₂_gt, hu₁_b, hu₂_a⟩ :=
    exists_strip_bounds_for_shift hσ₁ hσ₁₂ hno_bdry honly_k0
  let U : Set ℂ := {u : ℂ | u₁ < u.re ∧ u.re < u₂}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hF_diff : DifferentiableOn ℂ F (U \ (↑S : Set ℂ)) := fun u ⟨huU, huS⟩ ↦
    ((differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hz.ne'))).mul
      (Complex.differentiableAt_meijerGKernel _ _ (fun k hk r h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [huU.1, hu₁_b k hk, Nat.cast_nonneg (α := ℝ) r]) (fun j hj r h ↦ by
        have hu_eq : u = ((1 - a j + (r : ℝ) : ℝ) : ℂ) := by push_cast; linear_combination -h
        obtain ⟨hr0, hmem⟩ := hu₂_a j hj r (by
          have hre := congrArg Complex.re hu_eq; simp only [Complex.ofReal_re] at hre
          linarith [huU.2])
        subst hr0
        exact absurd (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hmem⟩,
          by simpa using hu_eq.symm⟩)) huS))).differentiableWithinAt
  have hres_formula : ∀ j ∈ J, MeromorphicAt F ((1 - a j : ℝ) : ℂ) ∧
      TauCeti.Contour.residue F ((1 - a j : ℝ) : ℂ) =
        -((meijerGSlaterTerm m n a b j z : ℝ) : ℂ) := by
    intro j hj; have hj' := Finset.mem_filter.mp hj; let s : ℂ := ((1 - a j : ℝ) : ℂ)
    have htend := tendsto_sub_mul_meijerGKernel_cpow a b hz j hj'.2.1
      (fun k hk r ↦ by linarith [hb_ab k hk, hj'.2.2.1, Nat.cast_nonneg (α := ℝ) r])
      (fun l hl hlj r hr ↦ by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · simp only [Nat.cast_zero, neg_zero] at hr; have hal : a j = a l := by linarith
          exact hdistinct j l hj'.2.1 hl hj'.2.2 (by simpa [← hal] using hj'.2.2) hlj.symm hal
        · exact honly_k0 l hl r hr_pos
            (by rw [show 1 - a l + (r : ℝ) = 1 - a j by linarith]; exact hj'.2.2))
    have hdiff_nhds : ∀ᶠ u in 𝓝[≠] s, DifferentiableAt ℂ F u := by
      have hs_mem' : s ∈ U \ ↑(S.erase s) :=
        ⟨⟨hu₁_lt.trans hj'.2.2.1, hj'.2.2.2.trans hu₂_gt⟩, fun h ↦ (Finset.mem_erase.mp h).1 rfl⟩
      filter_upwards [nhdsWithin_le_nhds
          ((hU_open.sdiff (Finset.finite_toSet (S.erase s)).isClosed).mem_nhds hs_mem'),
        self_mem_nhdsWithin] with u hu hne
      exact hF_diff.differentiableAt ((hU_open.sdiff (Finset.finite_toSet S).isClosed).mem_nhds
        ⟨hu.1, fun huS ↦ hu.2 (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp huS⟩))⟩)
    have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff_nhds htend
    exact ⟨hmero, TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend⟩
  have hmero_S : ∀ s ∈ S, s ∈ U → MeromorphicAt F s := fun s hs _ ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs; exact (hres_formula j hj).1
  have hrect_sub : ∀ R : ℝ, Complex.Rectangle ((σ₁ : ℂ) + (-R : ℝ) * Complex.I)
      ((σ₂ : ℂ) + (R : ℝ) * Complex.I) ⊆ U := fun R u ⟨hu_re, _⟩ ↦ by
    rw [show ((σ₁ : ℂ) + (-R : ℝ) * Complex.I).re = σ₁ by simp,
      show ((σ₂ : ℂ) + (R : ℝ) * Complex.I).re = σ₂ by simp, uIcc_of_le hσ₁₂.le] at hu_re
    exact ⟨hu₁_lt.trans_le hu_re.1, hu_re.2.trans_lt hu₂_gt⟩
  have hrect_int : ∀ {R : ℝ}, 0 < R → ∀ j ∈ J, ((1 - a j : ℝ) : ℂ) ∈
      interior (Complex.Rectangle ((σ₁ : ℂ) + (-R : ℝ) * Complex.I)
        ((σ₂ : ℂ) + (R : ℝ) * Complex.I)) := fun {R} hR j hj ↦ by
    have hj' := Finset.mem_filter.mp hj
    rw [Complex.interior_rectangle (by simp [hσ₁₂.le]) (by simp; linarith)]
    exact ⟨by simp [hj'.2.2.1, hj'.2.2.2], by simp [hR]⟩
  have hrect_split : ∀ R : ℝ, 0 < R → (2 * Real.pi * Complex.I)⁻¹ *
      ((∫ x in σ₁..σ₂, F (x + (-R : ℝ) * Complex.I)) -
        (∫ x in σ₁..σ₂, F (x + (R : ℝ) * Complex.I))) + ((2 * Real.pi * Complex.I)⁻¹ *
      ∫ y in (-R)..R, K ((σ₂ : ℂ) + (y : ℂ) * Complex.I) *
        (z : ℂ) ^ (-((σ₂ : ℂ) + (y : ℂ) * Complex.I)) * Complex.I) -
      ((2 * Real.pi * Complex.I)⁻¹ * ∫ y in (-R)..R, K ((σ₁ : ℂ) + (y : ℂ) * Complex.I) *
        (z : ℂ) ^ (-((σ₁ : ℂ) + (y : ℂ) * Complex.I)) * Complex.I) =
      -((∑ j ∈ J, (meijerGSlaterTerm m n a b j z : ℂ))) := by
    intro R hR
    let z₀ : ℂ := (σ₁ : ℂ) + (-R : ℝ) * Complex.I; let w₀ : ℂ := (σ₂ : ℂ) + (R : ℝ) * Complex.I
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff hmero_S
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hrect_sub R (Complex.rectBoundary_mem_rectangle t)) (by simp) (fun t _ hmem ↦ by
        obtain ⟨j, hj, hseq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
        have hfr := Complex.rectBoundary_mem_frontier (z := z₀) (w := w₀) t; rw [← hseq] at hfr
        exact disjoint_left.1 disjoint_interior_frontier (hrect_int hR j hj) hfr)
      (TauCeti.Contour.isNullHomologous_rectBoundary (hrect_sub R))
    have hwind : ∀ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s = 1 :=
      fun s hs ↦ let ⟨j, hj, hseq⟩ := Finset.mem_image.mp hs; hseq ▸
        TauCeti.Contour.windingNumber_rectBoundary_eq_one ⟨by
          have hj' := Finset.mem_filter.mp hj; simp [z₀, w₀, hj'.2.2.1, hj'.2.2.2],
          by simp [z₀, w₀, hR]⟩
    have hres_sum : (∑ s ∈ S, TauCeti.Contour.residue F s) =
        -∑ j ∈ J, (meijerGSlaterTerm m n a b j z : ℂ) := by
      dsimp only [S]; rw [Finset.sum_image fun j₁ hj₁ j₂ hj₂ heq ↦ by
        by_contra hne
        have hj₁' := Finset.mem_filter.mp hj₁; have hj₂' := Finset.mem_filter.mp hj₂
        have hre := congrArg Complex.re heq; simp only [Complex.ofReal_re] at hre
        exact hdistinct j₁ j₂ hj₁'.2.1 hj₂'.2.1 hj₁'.2.2 hj₂'.2.2 hne (by linarith),
        Finset.sum_congr rfl fun j hj ↦ (hres_formula j hj).2, Finset.sum_neg_distrib]
    have hsplit := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun u hu ↦
      ⟨hrect_sub R ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hu), fun huS ↦ by
        obtain ⟨j, hj, hseq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp huS)
        rw [← hseq] at hu
        exact disjoint_left.1 disjoint_interior_frontier (hrect_int hR j hj) hu⟩)
    rw [show z₀.re = σ₁ by simp [z₀], show w₀.re = σ₂ by simp [w₀],
      show z₀.im = -R by simp [z₀], show w₀.im = R by simp [w₀]] at hsplit
    have hcomm : ∀ σ : ℝ, Complex.I • (∫ y in (-R)..R, F ((σ : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in (-R)..R, K ((σ : ℂ) + (y : ℂ) * Complex.I) *
          (z : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) * Complex.I := fun σ ↦ by
      rw [smul_eq_mul, mul_comm Complex.I, ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [F]; ring
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hwind s hs, one_mul], hres_sum,
      hsplit, hcomm σ₂, hcomm σ₁] at hres
    have htot := congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·) hres
    rw [← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul] at htot
    rw [← htot]; ring
  have hhoriz : ∀ (s_fn : ℝ → ℝ), Tendsto (fun R : ℝ ↦ |s_fn R|) atTop atTop →
      Tendsto (fun R : ℝ ↦ ∫ x in σ₁..σ₂, F ((x : ℂ) + (s_fn R : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro s_fn hs_top; rw [Metric.tendsto_atTop]; let M := max (z ^ (-σ₁)) (z ^ (-σ₂))
    have hM_pos : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos hz _)
    intro ε hε; let δ := ε / (M * |σ₂ - σ₁| + 1); have hdenom : 0 < M * |σ₂ - σ₁| + 1 := by
      positivity
    obtain ⟨T₀, hT₀⟩ := tendsto_meijerGKernel_horizontal _ _ hm hn hconv hσ₁₂.le δ
      (div_pos hε hdenom)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hs_top.eventually_ge_atTop T₀)
    refine ⟨R₀, fun R hR ↦ ?_⟩; rw [dist_zero_right]
    have hbd : ∀ σ ∈ uIcc σ₁ σ₂,
        ‖F ((σ : ℂ) + (s_fn R : ℂ) * Complex.I)‖ ≤ M * δ := fun σ hσm ↦ by
      rw [uIcc_of_le hσ₁₂.le] at hσm; dsimp only [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hz,
        show (-((σ : ℂ) + (s_fn R : ℂ) * Complex.I)).re = -σ by simp]
      exact mul_le_mul (rpow_neg_le_max_on_Icc hz hσm)
        (hT₀ (s_fn R) (hR₀ R hR) σ hσm) (norm_nonneg _) hM_pos.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσm ↦
      hbd σ (Ioc_subset_Icc_self hσm)).trans_lt ?_
    rw [show M * δ * |σ₂ - σ₁| = (M * |σ₂ - σ₁|) * δ by ring,
      ← mul_div_cancel₀ ε hdenom.ne' (b := M * |σ₂ - σ₁| + 1)]
    exact mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hdenom)
  have hhoriz_lim : Tendsto (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
      ((∫ x in σ₁..σ₂, F ((x : ℂ) + (-R : ℝ) * Complex.I)) -
        (∫ x in σ₁..σ₂, F ((x : ℂ) + (R : ℝ) * Complex.I)))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds (x := (2 * Real.pi * Complex.I)⁻¹)).mul
        ((hhoriz (fun R ↦ -R) ((tendsto_abs_atTop_atTop.comp tendsto_id).congr fun R ↦
          (abs_neg R).symm)).sub (hhoriz (fun R ↦ R) tendsto_abs_atTop_atTop))
  have hvi₁ : Complex.VerticalIntegrable K σ₁ := verticalIntegrable_of_valid hconv hσ₁
  have hvi₂ : Complex.VerticalIntegrable K σ₂ :=
    Complex.verticalIntegrable_meijerGKernel (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) hm hn hconv
      (fun k hk r ↦ by
        simp only [Complex.ofReal_re]; linarith [hb_ab k hk, hσ₁₂, Nat.cast_nonneg (α := ℝ) r])
      (fun j hj r heq ↦ by
        simp only [Complex.ofReal_re] at heq; exact hno_bdry j hj r (by linarith))
  have hlim_eq : 0 + mellinInv σ₂ K z - mellinInv σ₁ K z =
      -((∑ j ∈ J, (meijerGSlaterTerm m n a b j z : ℂ))) :=
    tendsto_nhds_unique ((hhoriz_lim.add (tendsto_verticalSegmentIntegral_mellinInv hz hvi₂)).sub
      (tendsto_verticalSegmentIntegral_mellinInv hz hvi₁)) (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hrect_split R hR).symm))
  have hcomplex_eq : mellinInv σ₁ K z =
      (∑ j ∈ J, (meijerGSlaterTerm m n a b j z : ℂ)) + mellinInv σ₂ K z := by
    linear_combination -hlim_eq
  rw [← meijerG_eq_mellinInv_of_valid hz hconv hσ₁] at hcomplex_eq
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] using
    congrArg Complex.re hcomplex_eq

/-- Explicit pointwise remainder bound for the shifted vertical Mellin--Barnes integral:
`‖(mellinInv σ₂ (Complex.meijerGKernel m n (ofReal ∘ a) (ofReal ∘ b)) z).re‖ ≤ C * z ^ (-σ₂)`
for `z > 0`, with `C = (2 * π)⁻¹ * ∫ t, ‖meijerGKernel ... (σ₂ + t * I)‖`. -/
theorem norm_re_mellinInv_meijerGKernel_le {m n p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (σ₂ : ℝ) {z : ℝ} (hz : 0 < z) :
    ‖(mellinInv σ₂ (Complex.meijerGKernel m n
        (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z).re‖ ≤
      ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖Complex.meijerGKernel m n
        (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) ((σ₂ : ℂ) + (t : ℂ) * Complex.I)‖) *
        z ^ (-σ₂) := by
  have hle := (Complex.abs_re_le_norm _).trans (norm_mellinInv_le σ₂
    (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) hz)
  rw [Real.norm_eq_abs]; exact hle.trans_eq (by ring)

/-- Existence form of the $O(z^{-\sigma_2})$ shifted-contour remainder bound: there exists `C ≥ 0`
such that `‖(mellinInv σ₂ (Complex.meijerGKernel ...) z).re‖ ≤ C * z ^ (-σ₂)` for all `z > 0`. -/
theorem exists_norm_re_mellinInv_meijerGKernel_le {m n p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (σ₂ : ℝ) :
    ∃ C ≥ 0, ∀ z : ℝ, 0 < z →
      ‖(mellinInv σ₂ (Complex.meijerGKernel m n
          (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z).re‖ ≤ C * z ^ (-σ₂) :=
  ⟨(2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖Complex.meijerGKernel m n
      (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) ((σ₂ : ℂ) + (t : ℂ) * Complex.I)‖,
    mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg fun _ ↦ norm_nonneg _),
    fun _ hz ↦ norm_re_mellinInv_meijerGKernel_le a b σ₂ hz⟩

/-! ### 4. Large-Argument Big-O and Asymptotic Equivalence Theorems ($z \to \infty$) -/

/-- Big-$O$ remainder estimate after shifting past all $k = 0$ poles $u = 1 - a_j$ ($j < n$):
`(meijerG m n a b - meijerGSlaterSum m n a b) =O[atTop] (· ^ (-σ₂))`. -/
theorem meijerG_sub_slaterSum_isBigO {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {σ₁ σ₂ : ℝ} (hconv : p + q < 2 * (m + n))
    (hσ₁ : MeijerGValidAbscissa m n a b σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hall : ∀ j : Fin p, j.1 < n → 1 - a j ∈ Ioo σ₁ σ₂)
    (hno_bdry : ∀ j : Fin p, j.1 < n → ∀ k : ℕ, 1 - a j + (k : ℝ) ≠ σ₂)
    (honly_k0 : ∀ j : Fin p, j.1 < n → ∀ k : ℕ, 1 ≤ k → 1 - a j + (k : ℝ) ∉ Ioo σ₁ σ₂)
    (hdistinct : ∀ j₁ j₂ : Fin p, j₁.1 < n → j₂.1 < n → j₁ ≠ j₂ → a j₁ ≠ a j₂) :
    (fun z : ℝ ↦ meijerG m n a b z - meijerGSlaterSum m n a b z) =O[atTop]
      (fun z : ℝ ↦ z ^ (-σ₂)) := by
  obtain ⟨C, _, hC⟩ := exists_norm_re_mellinInv_meijerGKernel_le a b σ₂
  refine IsBigO.of_bound C (eventually_gt_atTop (0 : ℝ) |>.mono fun z hz ↦ ?_)
  have hshift := meijerG_shift_right_simple_poles hz hconv hσ₁ hσ₁₂ hno_bdry honly_k0
    fun j₁ j₂ hj₁ hj₂ _ _ hne ↦ hdistinct j₁ j₂ hj₁ hj₂ hne
  have hsum_eq : (∑ j : Fin p with j.1 < n ∧ 1 - a j ∈ Ioo σ₁ σ₂,
      meijerGSlaterTerm m n a b j z) = meijerGSlaterSum m n a b z :=
    Finset.sum_congr (Finset.ext fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.left, fun h ↦ ⟨h, hall j h⟩⟩) fun _ _ ↦ rfl
  rw [hshift, hsum_eq, add_sub_cancel_left, Real.norm_of_nonneg (Real.rpow_pos_of_pos hz _).le]
  exact hC z hz

/-- Big-$O$ remainder estimate when `jstar` gives the strict unique minimum pole $1 - a_{j^*}$
and `σ₂` lies in `(1 - a jstar, min(1 - a jstar + 1, inf_{j ≠ jstar} (1 - a j)))` (no mod-$1$
separation among non-minimal poles required). -/
theorem meijerG_sub_leading_slaterTerm_isBigO {m n p q : ℕ} {a : Fin p → ℝ} {b : Fin q → ℝ}
    {jstar : Fin p} {σ₂ : ℝ} (hconv : p + q < 2 * (m + n))
    (hsep : MeijerGSeparated m n a b) (hjstar : jstar.1 < n)
    (hσ₂_gt : 1 - a jstar < σ₂) (hσ₂_lt_shift : σ₂ < 1 - a jstar + 1)
    (hσ₂_lt_other : ∀ j : Fin p, j.1 < n → j ≠ jstar → σ₂ < 1 - a j) :
    (fun z : ℝ ↦ meijerG m n a b z - meijerGSlaterTerm m n a b jstar z) =O[atTop]
      (fun z : ℝ ↦ z ^ (-σ₂)) := by
  let σ₁ : ℝ := meijerGAbscissa m n a b
  have hσ₁ : MeijerGValidAbscissa m n a b σ₁ := meijerGValidAbscissa_meijerGAbscissa hsep
  obtain ⟨_, _, _, ha_ab⟩ := meijerGValidAbscissa_iff.mp hσ₁
  have hmin_le : ∀ j : Fin p, j.1 < n → 1 - a jstar ≤ 1 - a j := fun j hj ↦ by
    by_cases hne : j = jstar
    · subst hne; exact le_rfl
    · exact (hσ₂_gt.trans (hσ₂_lt_other j hj hne)).le
  obtain ⟨C, _, hC⟩ := exists_norm_re_mellinInv_meijerGKernel_le (m := m) (n := n) a b σ₂
  refine IsBigO.of_bound C (eventually_gt_atTop (0 : ℝ) |>.mono fun z hz ↦ ?_)
  have hshift := meijerG_shift_right_simple_poles hz hconv hσ₁ ((ha_ab jstar hjstar).trans hσ₂_gt)
    (fun j hj k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · by_cases hne : j = jstar
        · subst hne; simp only [Nat.cast_zero, add_zero]; exact hσ₂_gt.ne
        · simp only [Nat.cast_zero, add_zero]; exact (hσ₂_lt_other j hj hne).ne'
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
        linarith [hmin_le j hj])
    (fun j hj k hk hmem ↦ by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [hmin_le j hj, hmem.2])
    (fun j₁ j₂ hj₁ hj₂ h₁ h₂ hne ↦ by
      by_cases h₁eq : j₁ = jstar
      · by_cases h₂eq : j₂ = jstar
        · exact absurd (h₁eq.trans h₂eq.symm) hne
        · exact absurd (h₂.2.trans (hσ₂_lt_other j₂ hj₂ h₂eq)) (lt_irrefl _)
      · exact absurd (h₁.2.trans (hσ₂_lt_other j₁ hj₁ h₁eq)) (lt_irrefl _))
  have hset : (Finset.univ.filter fun j : Fin p ↦ j.1 < n ∧ 1 - a j ∈ Ioo σ₁ σ₂) = {jstar} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hj, hmem⟩ ↦ by by_contra hne; linarith [hmem.2, hσ₂_lt_other j hj hne],
      fun hj_eq ↦ hj_eq ▸ ⟨hjstar, ha_ab jstar hjstar, hσ₂_gt⟩⟩
  rw [hshift, hset, Finset.sum_singleton, add_sub_cancel_left,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hz _).le]
  exact hC z hz

private lemma isLittleO_rpow_rpow_of_lt {α β : ℝ} (h : α < β) :
    (fun z : ℝ ↦ z ^ α) =o[atTop] (fun z : ℝ ↦ z ^ β) :=
  isLittleO_of_tendsto'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hz hz0 ↦ absurd hz0 (Real.rpow_pos_of_pos hz _).ne')
    ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun z hz ↦ by
        rw [show -(β - α) = α - β by ring, Real.rpow_sub hz]))

private lemma exists_gap_abscissa {p : ℕ} (n : ℕ) (a : Fin p → ℝ) (jstar : Fin p)
    (hmin : ∀ j : Fin p, j.1 < n → j ≠ jstar → 1 - a jstar < 1 - a j) :
    ∃ σ₂ : ℝ, 1 - a jstar < σ₂ ∧ σ₂ < 1 - a jstar + 1 ∧
      ∀ j : Fin p, j.1 < n → j ≠ jstar → σ₂ < 1 - a j := by
  let S : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j.1 < n ∧ j ≠ jstar
  by_cases hS : S.Nonempty
  · let U : ℝ := min (1 - a jstar + 1) (S.inf' hS fun j ↦ 1 - a j)
    have hU : 1 - a jstar < U := lt_min (by linarith) ((Finset.lt_inf'_iff hS).mpr fun j hj ↦
      let hj' := Finset.mem_filter.mp hj; hmin j hj'.2.1 hj'.2.2)
    have hU1 : U ≤ 1 - a jstar + 1 := min_le_left _ _
    refine ⟨(1 - a jstar + U) / 2, by linarith, by linarith, fun j hj hne ↦ ?_⟩
    have hUj : U ≤ 1 - a j := (min_le_right (1 - a jstar + 1) (S.inf' hS fun l ↦ 1 - a l)).trans
      (Finset.inf'_le (fun l ↦ 1 - a l) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hne⟩))
    linarith
  · exact ⟨1 - a jstar + 1 / 2, by linarith, by linarith, fun j hj hne ↦
      absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hne⟩⟩ hS⟩

private lemma isBigO_rpow_slaterTerm {m n p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (j : Fin p)
    (hc : meijerGSlaterCoeff m n a b j ≠ 0) :
    (fun z : ℝ ↦ z ^ (a j - 1)) =O[atTop] meijerGSlaterTerm m n a b j :=
  IsBigO.of_bound |meijerGSlaterCoeff m n a b j|⁻¹ (Eventually.of_forall fun z ↦ by
    rw [meijerGSlaterTerm_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ← mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul])

/-- Leading-term asymptotic equivalence `meijerG m n a b ~[atTop] meijerGSlaterTerm m n a b jstar`
whenever `jstar < n` gives the strict unique minimum `1 - a jstar` and
`meijerGSlaterCoeff m n a b jstar ≠ 0` (with no mod-$1$ condition on non-minimal poles). -/
theorem meijerG_isEquivalent_leading_slaterTerm_atTop {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {jstar : Fin p}
    (hconv : p + q < 2 * (m + n)) (hsep : MeijerGSeparated m n a b)
    (hjstar : jstar.1 < n)
    (hmin : ∀ j : Fin p, j.1 < n → j ≠ jstar → 1 - a jstar < 1 - a j)
    (hcoeff : meijerGSlaterCoeff m n a b jstar ≠ 0) :
    meijerG m n a b ~[atTop] meijerGSlaterTerm m n a b jstar := by
  obtain ⟨σ₂, hσ₂_gt, hσ₂_lt_shift, hσ₂_lt_other⟩ := exists_gap_abscissa n a jstar hmin
  exact ((meijerG_sub_leading_slaterTerm_isBigO hconv hsep hjstar hσ₂_gt hσ₂_lt_shift
    hσ₂_lt_other).trans_isLittleO ((isLittleO_rpow_rpow_of_lt (by linarith)).trans_isBigO
      (isBigO_rpow_slaterTerm a b jstar hcoeff))).isEquivalent

/-- Full Slater-sum asymptotic equivalence `meijerG m n a b ~[atTop] meijerGSlaterSum m n a b`
under the strict unique-minimum pole condition `1 - a jstar < 1 - a j` ($j \neq j^*$) and
nonvanishing leading coefficient `meijerGSlaterCoeff m n a b jstar ≠ 0` (requiring no mod-$1$
separation among non-minimal poles). -/
theorem meijerG_isEquivalent_slaterSum_atTop {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {jstar : Fin p}
    (hconv : p + q < 2 * (m + n)) (hsep : MeijerGSeparated m n a b)
    (hjstar : jstar.1 < n)
    (hmin : ∀ j : Fin p, j.1 < n → j ≠ jstar → 1 - a jstar < 1 - a j)
    (hcoeff : meijerGSlaterCoeff m n a b jstar ≠ 0) :
    meijerG m n a b ~[atTop] meijerGSlaterSum m n a b := by
  let Sn : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ j.1 < n
  have hsub_eq : (fun z : ℝ ↦ meijerGSlaterSum m n a b z - meijerGSlaterTerm m n a b jstar z) =
      ∑ j ∈ Sn.erase jstar, meijerGSlaterTerm m n a b j := by
    ext z; rw [Finset.sum_apply, meijerGSlaterSum_apply, ← Finset.add_sum_erase Sn _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hjstar⟩)]; ring
  have hsum_lo : (fun z : ℝ ↦ meijerGSlaterSum m n a b z -
      meijerGSlaterTerm m n a b jstar z) =o[atTop] meijerGSlaterTerm m n a b jstar := by
    rw [hsub_eq]; refine IsLittleO.sum fun j hj ↦ ?_
    have hj_big : meijerGSlaterTerm m n a b j =O[atTop] (fun z : ℝ ↦ z ^ (a j - 1)) :=
      IsBigO.of_bound |meijerGSlaterCoeff m n a b j| (Eventually.of_forall fun z ↦ by
        rw [meijerGSlaterTerm_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
    have hlt : a j - 1 < a jstar - 1 := by
      linarith [hmin j (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        (Finset.mem_erase.mp hj).1]
    exact hj_big.trans_isLittleO ((isLittleO_rpow_rpow_of_lt hlt).trans_isBigO
      (isBigO_rpow_slaterTerm a b jstar hcoeff))
  exact (meijerG_isEquivalent_leading_slaterTerm_atTop hconv hsep hjstar hmin hcoeff).trans
    hsum_lo.isEquivalent.symm

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Exact Slater coefficient evaluation for $G^{1,1}_{1,1}(z \mid 0 ; 0) = (1 + z)^{-1}$:
`meijerGSlaterCoeff 1 1 ![0] ![0] 0 = 1`. -/
theorem meijerGSlaterCoeff_one_add_inv : meijerGSlaterCoeff 1 1 ![0] ![0] 0 = 1 := by
  rw [meijerGSlaterCoeff_apply,
    show (Finset.univ.filter fun k : Fin 1 ↦ k.1 < 1) = {0} from by decide,
    show (Finset.univ.filter fun l : Fin 1 ↦ l.1 < 1 ∧ l ≠ 0) = ∅ from by decide,
    show (Finset.univ.filter fun l : Fin 1 ↦ 1 ≤ l.1) = ∅ from by decide]
  simp [Real.Gamma_one]

private lemma meijerG_one_add_inv_valid :
    MeijerGValidAbscissa 1 1 ![0] ![0] (1 / 2) ∧
      (∀ j : Fin 1, j.1 < 1 → ∀ k : ℕ, 1 - (![0] : Fin 1 → ℝ) j + (k : ℝ) ≠ 3 / 2) ∧
      (∀ j : Fin 1, j.1 < 1 → ∀ k : ℕ, 1 ≤ k →
        1 - (![0] : Fin 1 → ℝ) j + (k : ℝ) ∉ Ioo (1 / 2 : ℝ) (3 / 2)) ∧
      (∀ j₁ j₂ : Fin 1, j₁.1 < 1 → j₂.1 < 1 → j₁ ≠ j₂ →
        (![0] : Fin 1 → ℝ) j₁ ≠ ![0] j₂) :=
  ⟨meijerGValidAbscissa_iff.mpr
      ⟨le_rfl, le_rfl, fun k _ ↦ by fin_cases k; norm_num, fun j _ ↦ by fin_cases j; norm_num⟩,
    fun j _ k ↦ by
      fin_cases j; norm_num; rcases k with _ | k
      · norm_num
      · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith,
    fun j _ k hk hmem ↦ by
      fin_cases j; have hmem2 : (1 : ℝ) + (k : ℝ) < 3 / 2 := by simpa using hmem.2
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk;
      linarith,
    fun j₁ j₂ _ _ hne ↦ by fin_cases j₁; fin_cases j₂; exact absurd rfl hne⟩

/-- Exact contour-shift identity for $G^{1,1}_{1,1}(z \mid 0 ; 0) = (1 + z)^{-1}$ across the
simple pole $u = 1$ ($\sigma_1 = 1/2$, $\sigma_2 = 3/2$). -/
theorem meijerG_one_add_inv_shift_eq {z : ℝ} (hz : 0 < z) :
    meijerG 1 1 ![0] ![0] z = z⁻¹ + (mellinInv (3 / 2)
      (Complex.meijerGKernel 1 1 (fun j ↦ ((![0] : Fin 1 → ℝ) j : ℂ))
        (fun k ↦ ((![0] : Fin 1 → ℝ) k : ℂ))) z).re := by
  obtain ⟨hσ₁, hbd, hk0, hdis⟩ := meijerG_one_add_inv_valid
  have hshift := meijerG_shift_right_simple_poles hz (by decide : 1 + 1 < 2 * (1 + 1))
    hσ₁ (by norm_num : (1 / 2 : ℝ) < 3 / 2) hbd hk0
    fun j₁ j₂ hj₁ hj₂ _ _ hne ↦ hdis j₁ j₂ hj₁ hj₂ hne
  have hset : (Finset.univ.filter fun j : Fin 1 ↦
      j.1 < 1 ∧ 1 - ![0] j ∈ Ioo (1 / 2 : ℝ) (3 / 2)) = {0} := by
    ext j; fin_cases j; simp; norm_num
  rw [hshift, hset, Finset.sum_singleton, meijerGSlaterTerm_apply, meijerGSlaterCoeff_one_add_inv,
    one_mul]
  simp [Real.rpow_neg_one]

/-- Remainder bound witness: `meijerG 1 1 ![0] ![0] z - z⁻¹ = O(z ^ (-3 / 2))` as `z → ∞`. -/
theorem meijerG_one_add_inv_sub_inv_isBigO :
    (fun z : ℝ ↦ meijerG 1 1 ![0] ![0] z - z⁻¹) =O[atTop] (fun z : ℝ ↦ z ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨hσ₁, hbd, hk0, hdis⟩ := meijerG_one_add_inv_valid
  have hbig := meijerG_sub_slaterSum_isBigO (a := ![0]) (b := ![0]) (m := 1) (n := 1)
    (by decide : 1 + 1 < 2 * (1 + 1)) hσ₁ (by norm_num : (1 / 2 : ℝ) < 3 / 2)
    (fun j _ ↦ by fin_cases j; norm_num) hbd hk0 hdis
  have hsum : (fun z : ℝ ↦ meijerGSlaterSum 1 1 ![0] ![0] z) = fun z : ℝ ↦ z⁻¹ := by
    ext z; rw [meijerGSlaterSum_apply,
      show (Finset.univ.filter fun j : Fin 1 ↦ j.1 < 1) = {0} from by decide,
      Finset.sum_singleton, meijerGSlaterTerm_apply, meijerGSlaterCoeff_one_add_inv, one_mul]
    simp [Real.rpow_neg_one]
  simpa only [hsum] using hbig

/-- Large-argument equivalence witness: `(1 + z)⁻¹ = meijerG 1 1 ![0] ![0] z ~[atTop] z⁻¹`. -/
theorem meijerG_one_add_inv_isEquivalent_inv :
    meijerG 1 1 ![0] ![0] ~[atTop] (fun z : ℝ ↦ z⁻¹) := by
  have heq := meijerG_isEquivalent_leading_slaterTerm_atTop (m := 1) (n := 1)
    (a := ![0]) (b := ![0]) (jstar := 0) (by decide)
    (meijerGSeparated_iff.mpr ⟨le_rfl, le_rfl, fun j k _ _ ↦ by fin_cases j; fin_cases k; norm_num⟩)
    (by decide) (fun j _ hne ↦ by fin_cases j; exact absurd rfl hne)
    (by rw [meijerGSlaterCoeff_one_add_inv]; exact one_ne_zero)
  have hterm : meijerGSlaterTerm 1 1 ![0] ![0] 0 = fun z : ℝ ↦ z⁻¹ := by
    ext z; rw [meijerGSlaterTerm_apply, meijerGSlaterCoeff_one_add_inv, one_mul]
    simp [Real.rpow_neg_one]
  simpa only [hterm] using heq

/-- Denominator-zero witness: for $(m, n, p, q) = (1, 1, 2, 1)$ with $a = (0, -1)$ and $b = (0)$,
the factor $\Gamma(1 + a_1 - a_0) = \Gamma(0) = 0$ annihilates `meijerGSlaterCoeff`, whereas
`meijerG 1 1 ![0, -1] ![0] z = -(z ^ (-2) * exp(-z⁻¹))` for every $z > 0$. -/
theorem meijerG_one_neg_one_witness {z : ℝ} (hz : 0 < z) :
    meijerGSlaterCoeff 1 1 ![0, -1] ![0] 0 = 0 ∧
      meijerG 1 1 ![0, -1] ![0] z = -(z ^ (-2 : ℝ) * Real.exp (-z⁻¹)) := by
  refine ⟨?_, ?_⟩
  · rw [meijerGSlaterCoeff_apply,
      show (∏ l : Fin 2 with 1 ≤ l.1, Gamma (1 + ![0, -1] l - ![0, -1] 0)) = 0 from by
        rw [show (Finset.univ.filter fun l : Fin 2 ↦ 1 ≤ l.1) = {1} from by decide,
          Finset.prod_singleton]; simp [Real.Gamma_zero],
      mul_zero, div_zero]
  · have hsep : MeijerGSeparated 1 1 ![0, -1] ![0] :=
      meijerGSeparated_iff.mpr ⟨by decide, by decide, fun j k hj hk ↦ by
        fin_cases j <;> fin_cases k <;> simp at hj hk ⊢⟩
    obtain ⟨_, _, hb_ab, ha_ab⟩ :=
      meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsep)
    set σ : ℝ := meijerGAbscissa 1 1 ![0, -1] ![0]
    have hσ0 : 0 < σ := by simpa using hb_ab 0 (by decide)
    have hσ1 : σ < 1 := by simpa using ha_ab 0 (by decide)
    rw [meijerG_of_pos hz hsep, mellinInv, Complex.real_smul, one_div]
    have hker : ∀ t : ℝ, Complex.meijerGKernel 1 1 (fun j ↦ ((![0, -1] : Fin 2 → ℝ) j : ℂ))
        (fun k ↦ ((![0] : Fin 1 → ℝ) k : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) =
        -Complex.Gamma ((2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)) := fun t ↦ by
      set u : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have hu1_ne : u - 1 ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h; simp [u] at hre; linarith
      have hGu1 : Complex.Gamma (u - 1) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
        have hre := congrArg Complex.re hk; simp [u] at hre
        rcases k with _ | k
        · norm_num at hre; linarith
        · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith
      rw [Complex.meijerGKernel_def, Fin.prod_univ_one, Fin.prod_univ_two]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.lt_irrefl, ↓reduceIte, zero_lt_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, zero_add, sub_zero,
        Complex.ofReal_neg, Complex.ofReal_one]
      have hGu : Complex.Gamma u = (u - 1) * Complex.Gamma (u - 1) := by
        simpa [sub_add_cancel] using Complex.Gamma_add_one (u - 1) hu1_ne
      rw [show (-1 : ℂ) + u = u - 1 by ring, show 2 - u = (1 - u) + 1 by ring,
        Complex.Gamma_add_one (1 - u) (fun h ↦ hu1_ne (by linear_combination -h)), hGu]
      field_simp [hGu1]; ring
    have hint_eq : (∫ t : ℝ, (z : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) •
        Complex.meijerGKernel 1 1 (fun j ↦ ((![0, -1] : Fin 2 → ℝ) j : ℂ))
          (fun k ↦ ((![0] : Fin 1 → ℝ) k : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        -((z : ℂ) ^ (-2 : ℂ) * ∫ t : ℝ, ((z⁻¹ : ℝ) : ℂ) ^ (-(((2 - σ : ℝ) : ℂ) +
          (t : ℂ) * Complex.I)) * Complex.Gamma (((2 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      simp_rw [smul_eq_mul, hker]
      let G : ℝ → ℂ := fun t ↦ (z : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        (-Complex.Gamma ((2 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)))
      rw [← MeasureTheory.integral_neg_eq_self G volume]
      have hcongr : (fun t : ℝ ↦ G (-t)) = fun t : ℝ ↦ -((z : ℂ) ^ (-2 : ℂ) *
          (((z⁻¹ : ℝ) : ℂ) ^ (-(((2 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.Gamma (((2 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
        ext t; dsimp only [G]; have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
        have hzinv : ((z⁻¹ : ℝ) : ℂ) ^ (-(((2 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
            (z : ℂ) ^ (((2 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hz.ne')),
            Complex.cpow_def_of_ne_zero hz0, ← Complex.ofReal_log (inv_pos.mpr hz).le,
            Real.log_inv, Complex.ofReal_neg, ← Complex.ofReal_log hz.le]
          congr 1; ring
        rw [hzinv, ← mul_assoc, ← Complex.cpow_add _ _ hz0,
          show (2 : ℂ) - ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
            ((2 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring,
          show (-2 : ℂ) + (((2 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
            -((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        ring
      rw [funext (fun t ↦ congrFun hcongr t), integral_neg, integral_const_mul]
    rw [hint_eq,
      Complex.integral_cpow_neg_mul_Gamma (show 0 < 2 - σ by linarith) (inv_pos.mpr hz),
      show (z : ℂ) ^ (-2 : ℂ) = ((z ^ (-2 : ℝ) : ℝ) : ℂ) by
        simpa using (Complex.ofReal_cpow hz.le (-2 : ℝ)).symm,
      show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          -((z ^ (-2 : ℝ) : ℝ) * (2 * (Real.pi : ℂ) * ((Real.exp (-z⁻¹) : ℝ) : ℂ))) =
          ((-(z ^ (-2 : ℝ) * Real.exp (-z⁻¹)) : ℝ) : ℂ) from by
        have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hpi_ne], Complex.ofReal_re]

/-- Sharpness witness for nonvanishing of the leading Slater coefficient: when
`meijerGSlaterCoeff 1 1 ![0, -1] ![0] 0 = 0`, `meijerG 1 1 ![0, -1] ![0]` is not
asymptotically equivalent to `meijerGSlaterSum 1 1 ![0, -1] ![0] = 0`. -/
theorem not_meijerG_one_neg_one_isEquivalent_slaterSum :
    ¬ (meijerG 1 1 ![0, -1] ![0] ~[atTop] meijerGSlaterSum 1 1 ![0, -1] ![0]) := by
  intro heq
  have hsum_zero : ∀ z : ℝ, meijerGSlaterSum 1 1 ![0, -1] ![0] z = 0 := fun z ↦ by
    rw [meijerGSlaterSum_apply,
      show (Finset.univ.filter fun j : Fin 2 ↦ j.1 < 1) = {0} from by decide,
      Finset.sum_singleton, meijerGSlaterTerm_apply,
      (meijerG_one_neg_one_witness zero_lt_one).1, zero_mul]
  obtain ⟨φ, _, hφ⟩ := isEquivalent_iff_exists_eq_mul.mp heq
  obtain ⟨R, hR⟩ := eventually_atTop.mp hφ
  let z : ℝ := max 1 R
  have hz : 0 < z := zero_lt_one.trans_le (le_max_left 1 R)
  have hz0 := hR z (le_max_right 1 R)
  simp only [Pi.mul_apply, hsum_zero z, mul_zero, (meijerG_one_neg_one_witness hz).2] at hz0
  linarith [mul_pos (Real.rpow_pos_of_pos hz (-2 : ℝ)) (Real.exp_pos (-z⁻¹))]

/-- Colliding-pole witness: `(m, n, p, q) = (1, 2, 2, 1)` with `a = ![0, 0]` and `b = ![0]`
satisfies `MeijerGSeparated` and `p + q < 2 * (m + n)`, yet `meijerGSlaterCoeff` vanishes for
both `j : Fin 2`. -/
theorem meijerGSlaterCoeff_colliding_poles_zero (j : Fin 2) :
    MeijerGSeparated 1 2 ![0, 0] ![0] ∧ 2 + 1 < 2 * (1 + 2) ∧
      meijerGSlaterCoeff 1 2 ![0, 0] ![0] j = 0 := by
  refine ⟨meijerGSeparated_iff.mpr
      ⟨by decide, by decide, fun i k _ _ ↦ by fin_cases i <;> fin_cases k <;> norm_num⟩,
    by decide, ?_⟩
  rw [meijerGSlaterCoeff_apply]; rcases j with ⟨_ | _ | j, hj⟩
  · have h0 : (1 : Fin 2) ∈ Finset.univ.filter fun l : Fin 2 ↦ l.1 < 2 ∧ l ≠ 0 := by decide
    change ((∏ k : Fin 1 with k.1 < 1, _) *
        (∏ l : Fin 2 with l.1 < 2 ∧ l ≠ 0, Gamma (![0, 0] 0 - ![0, 0] l))) / _ = 0
    rw [Finset.prod_eq_zero h0 (by simp [Real.Gamma_zero]), mul_zero, zero_div]
  · have h0 : (0 : Fin 2) ∈ Finset.univ.filter fun l : Fin 2 ↦ l.1 < 2 ∧ l ≠ 1 := by decide
    change ((∏ k : Fin 1 with k.1 < 1, _) *
        (∏ l : Fin 2 with l.1 < 2 ∧ l ≠ 1, Gamma (![0, 0] 1 - ![0, 0] l))) / _ = 0
    rw [Finset.prod_eq_zero h0 (by simp [Real.Gamma_zero]), mul_zero, zero_div]
  · omega

end Real
