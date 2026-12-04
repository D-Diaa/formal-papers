module

public import PaperLib.Statistics.Nonparametric.LocalPolynomial.DesignMatrix

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multivariate Local Polynomial Interpolation: Design-Matrix Coercivity and Weight Stability

Establishes uniform positive-definiteness of the multivariate local polynomial design matrix
$B(x)$ and a uniform $\ell^1$ Lebesgue-constant bound $\sum_{y \in \mathcal{G}_m} |w_y^\star(x)|
\le C_w$ for all $x \in [h, 1 - h]^d$ once $m h \ge M_0$, via univariate continuous Gram-matrix
positivity, algebraic Riemann-sum approximation, and $d$-fold Kronecker-product coercivity.

## Main declarations

* `Statistics.exists_localDesignMatrix_coercive_and_weight_l1_le`: uniform positive-definiteness
  lower bound on `localDesignMatrix K d l m h x`, invertibility (`IsUnit det`), and uniform
  $\ell^1$ weight bound $\sum_{y \in \mathcal{G}_m} |w_y^\star(x)| \le C_w$.
-/

public section

noncomputable section

open Finset Matrix
open scoped BigOperators Kronecker

namespace Statistics

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ u in a..b, (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (mem_insert_self i s)
    have hfs : IntervalIntegrable (fun u ↦ ∑ j ∈ s, f j u) MeasureTheory.volume a b := by
      have h := IntervalIntegrable.sum s fun j hj ↦ hf j (mem_insert_of_mem hj)
      exact h.congr_ae (Filter.Eventually.of_forall fun u ↦ Finset.sum_apply u s f)
    simp_rw [sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

private lemma sum_Ico_sub_self (f : ℕ → ℝ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ∑ k ∈ Finset.Ico k₁ k₂, (f (k + 1) - f k) = f k₂ - f k₁ := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hle : k₁ ≤ n := Nat.lt_succ_iff.1 hlt
      rw [Finset.sum_Ico_succ_top hle, ih hle]
      ring

private def gram1D (l : ℕ) (Δ : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun a b ↦
    (Δ ^ (a.1 + b.1 + 1) - (-Δ) ^ (a.1 + b.1 + 1)) /
      (((a.1.factorial * b.1.factorial : ℕ) : ℝ) * ((a.1 + b.1 + 1 : ℕ) : ℝ))

private lemma gram1D_isHermitian (l : ℕ) (Δ : ℝ) : (gram1D l Δ).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, gram1D, of_apply]
  rw [Nat.add_comm b.1 a.1, Nat.mul_comm b.1.factorial a.1.factorial]

private lemma gram1D_quad_eq_integral (l : ℕ) (Δ : ℝ) (v : Fin (l + 1) → ℝ) :
    v ⬝ᵥ ((gram1D l Δ) *ᵥ v) =
      ∫ u in (-Δ)..Δ, (∑ a : Fin (l + 1), (v a / (a.1.factorial : ℝ)) * u ^ a.1) ^ 2 := by
  have hsq : ∀ u : ℝ,
      (∑ a : Fin (l + 1), (v a / (a.1.factorial : ℝ)) * u ^ a.1) ^ 2 =
        ∑ a : Fin (l + 1), ∑ b : Fin (l + 1),
          ((v a * v b) / ((a.1.factorial * b.1.factorial : ℕ) : ℝ)) * u ^ (a.1 + b.1) := by
    intro u
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [Nat.cast_mul, pow_add]
    ring
  simp_rw [hsq]
  rw [intervalIntegral_finset_sum]
  · simp_rw [dotProduct, mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [intervalIntegral_finset_sum]
    · refine sum_congr rfl fun b _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [gram1D, of_apply, Nat.cast_add, Nat.cast_one]
      rw [div_mul_eq_div_div]
      ring
    · intro b _
      exact ((continuous_pow (a.1 + b.1)).const_mul _).intervalIntegrable _ _
  · intro a _
    have hcont : Continuous (fun u : ℝ ↦ ∑ b : Fin (l + 1),
        v a * v b / ((a.1.factorial * b.1.factorial : ℕ) : ℝ) * u ^ (a.1 + b.1)) := by
      fun_prop
    exact hcont.intervalIntegrable _ _

private lemma gram1D_posDef (l : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : (gram1D l Δ).PosDef := by
  classical
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨gram1D_isHermitian l Δ, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [gram1D_quad_eq_integral]
  set p : Polynomial ℝ := ∑ a : Fin (l + 1), Polynomial.C (v a / (a.1.factorial : ℝ)) *
    Polynomial.X ^ a.1
  have hp_eval : ∀ u : ℝ, p.eval u = ∑ a : Fin (l + 1), (v a / (a.1.factorial : ℝ)) * u ^ a.1 := by
    intro u
    change (Polynomial.evalRingHom u) p = _
    rw [map_sum]
    refine sum_congr rfl fun a _ ↦ by simp
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hv
    funext a
    have hcoeff : p.coeff a.1 = 0 := by rw [hp0, Polynomial.coeff_zero]
    have hcalc : p.coeff a.1 = v a / (a.1.factorial : ℝ) := by
      change (Polynomial.lcoeff ℝ a.1) p = _
      rw [map_sum]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have : a.1 ≠ b.1 := fun h ↦ hba (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hcalc, div_eq_zero_iff] at hcoeff
    exact hcoeff.resolve_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a.1))
  have hinf : (Set.Ioo (-Δ) Δ).Infinite := Set.Ioo_infinite (by linarith)
  have hfin : ({u : ℝ | p.eval u = 0}).Finite := by
    have hsub : {u : ℝ | p.eval u = 0} ⊆ (p.roots.toFinset : Set ℝ) := by
      intro u hu
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp_ne).2 hu)
    exact (p.roots.toFinset.finite_toSet).subset hsub
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := (hinf.sdiff hfin).nonempty
  have hpu₀ : p.eval u₀ ≠ 0 := hu₀_ne
  have hcont : ContinuousOn (fun u : ℝ ↦ (∑ a : Fin (l + 1),
      (v a / (a.1.factorial : ℝ)) * u ^ a.1) ^ 2) (Set.Icc (-Δ) Δ) := by
    have h : Continuous (fun u : ℝ ↦ (∑ a : Fin (l + 1),
        (v a / (a.1.factorial : ℝ)) * u ^ a.1) ^ 2) := by fun_prop
    exact h.continuousOn
  exact intervalIntegral.integral_pos (by linarith) hcont (fun u _ ↦ sq_nonneg _)
    ⟨u₀, Set.Ioo_subset_Icc_self hu₀_mem, by rw [← hp_eval u₀]; exact sq_pos_of_ne_zero hpu₀⟩

private lemma exists_pos_gram1D_lower (l : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧
      (gram1D l Δ - lam₁ • (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)).PosSemidef := by
  have hpd := gram1D_posDef l hΔ
  have hH := hpd.isHermitian
  set lam₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
  have hlam₁_pos : 0 < lam₁ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hpd.eigenvalues_pos i
  refine ⟨lam₁, hlam₁_pos, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH_sub : (gram1D l Δ - lam₁ • (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)).IsHermitian := by
    refine hH.sub ?_
    ext i j
    simp [Matrix.one_apply, eq_comm]
  refine ⟨hH_sub, fun v ↦ ?_⟩
  simp only [star_trivial, sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  set b := hH.eigenvectorBasis
  set w : EuclideanSpace ℝ (Fin (l + 1)) := WithLp.toLp 2 v
  have hv_norm : v ⬝ᵥ v = ∑ i : Fin (l + 1), (b.repr w i) ^ 2 := by
    have hn : ‖b.repr w‖ ^ 2 = ‖w‖ ^ 2 := by rw [b.repr.norm_map]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    simpa only [dotProduct, sq, w] using hn.symm
  have hquad : v ⬝ᵥ (gram1D l Δ *ᵥ v) = ∑ i : Fin (l + 1), hH.eigenvalues i * (b.repr w i) ^ 2 := by
    have hw_exp : w = ∑ i : Fin (l + 1), (b.repr w i) • b i := (b.sum_repr w).symm
    have hv_exp : v = ∑ i : Fin (l + 1), (b.repr w i) • (b i).ofLp := by
      have := congrArg WithLp.ofLp hw_exp
      simpa [w] using this
    have hmul : gram1D l Δ *ᵥ v =
        ∑ i : Fin (l + 1), (b.repr w i * hH.eigenvalues i) • (b i).ofLp := by
      conv_lhs => rw [hv_exp]
      rw [Matrix.mulVec_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis i, smul_smul]
    have horth : ∀ i j : Fin (l + 1), (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have h1 : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using h1
      · have h0 : @inner ℝ _ _ (b i) (b j) = 0 := b.orthonormal.2 hij
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa [hij, dotProduct_comm] using h0
    rw [hmul]
    conv_lhs => rw [hv_exp]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      horth]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hv_norm, hquad, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) :
    |b ^ n - a ^ n| ≤ (n : ℝ) * |b - a| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by ring
    rw [hsplit]
    have hbk : |b ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg b) hb
    calc
      |(b - a) * b ^ k + a * (b ^ k - a ^ k)| ≤ |(b - a) * b ^ k| + |a * (b ^ k - a ^ k)| :=
        abs_add_le _ _
      _ = |b - a| * |b ^ k| + |a| * |b ^ k - a ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ |b - a| * 1 + 1 * ((k : ℝ) * |b - a|) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * |b - a| := by push_cast; ring

private lemma abs_div_pow_sub_step_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : a ≤ b)
    (q : ℕ) :
    |(b ^ (q + 1) - a ^ (q + 1)) / ((q + 1 : ℕ) : ℝ) - (b - a) * a ^ q| ≤
      (q : ℝ) * (b - a) ^ 2 := by
  have hq1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos q)
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hgeom : b ^ (q + 1) - a ^ (q + 1) =
      (b - a) * ∑ r ∈ range (q + 1), b ^ r * a ^ (q - r) := by
    have h := (geom_sum₂_mul b a (q + 1)).symm
    rw [mul_comm] at h
    exact h
  have haq : (b - a) * a ^ q =
      ((b - a) * ∑ _r ∈ range (q + 1), a ^ q) / ((q + 1 : ℕ) : ℝ) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp [hq1.ne']
  rw [hgeom, haq, ← sub_div, ← mul_sub, ← sum_sub_distrib, abs_div, abs_of_pos hq1,
    abs_mul, abs_of_nonneg hba]
  have hsum_le : |∑ r ∈ range (q + 1), (b ^ r * a ^ (q - r) - a ^ q)| ≤
      ((q + 1 : ℕ) : ℝ) * ((q : ℝ) * (b - a)) := by
    calc
      |∑ r ∈ range (q + 1), (b ^ r * a ^ (q - r) - a ^ q)| ≤
          ∑ r ∈ range (q + 1), |b ^ r * a ^ (q - r) - a ^ q| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ range (q + 1), (q : ℝ) * (b - a) := by
        refine sum_le_sum fun r hr ↦ ?_
        have hrq : r ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
        have hfac : b ^ r * a ^ (q - r) - a ^ q = (b ^ r - a ^ r) * a ^ (q - r) := by
          rw [sub_mul, ← pow_add, Nat.add_sub_of_le hrq]
        rw [hfac, abs_mul, abs_pow]
        have h1 : |a| ^ (q - r) ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
        have h2 : |b ^ r - a ^ r| ≤ (r : ℝ) * (b - a) := by
          simpa [abs_of_nonneg hba] using abs_pow_sub_pow_le ha hb r
        have h3 : (r : ℝ) * (b - a) ≤ (q : ℝ) * (b - a) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hrq) hba
        exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans
          (by rw [mul_one]; exact h2.trans h3)
      _ = ((q + 1 : ℕ) : ℝ) * ((q : ℝ) * (b - a)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hba) hq1.le
  have heq : (b - a) * (((q + 1 : ℕ) : ℝ) * ((q : ℝ) * (b - a))) / ((q + 1 : ℕ) : ℝ) =
      (q : ℝ) * (b - a) ^ 2 := by
    field_simp [hq1.ne']
  exact hdiv.trans_eq heq

private lemma riemann_sum_1D_error {m q : ℕ} {h Δ x₀ : ℝ}
    (hm : 1 ≤ m) (hh : 0 < h) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hx_lo : h ≤ x₀) (hx_hi : x₀ ≤ 1 - h) :
    |(1 / ((m : ℝ) * h)) * ∑ k ∈ range m,
        (if |((k : ℝ) / m - x₀) / h| ≤ Δ then (((k : ℝ) / m - x₀) / h) ^ q else 0) -
      (Δ ^ (q + 1) - (-Δ) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)| ≤
      ((2 * (q : ℝ) + 3) / ((m : ℝ) * h)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hmh_pos : 0 < (m : ℝ) * h := mul_pos hm_pos hh
  set ρ : ℝ := 1 / ((m : ℝ) * h)
  have hρ_pos : 0 < ρ := one_div_pos.2 hmh_pos
  set s : ℕ → ℝ := fun k ↦ ((k : ℝ) / m - x₀) / h
  have hs_step : ∀ k : ℕ, s (k + 1) - s k = ρ := fun k ↦ by
    dsimp only [s, ρ]; push_cast; field_simp [hm_pos.ne', hh.ne']; ring
  have hs_mono : ∀ {a b : ℕ}, a ≤ b → s a ≤ s b := fun {a b} hab ↦ by
    dsimp only [s]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hm_pos.le) x₀) hh.le
  set lo : ℝ := (m : ℝ) * (x₀ - Δ * h)
  set hi : ℝ := (m : ℝ) * (x₀ + Δ * h)
  have hlo_nonneg : 0 ≤ lo := mul_nonneg hm_pos.le (by nlinarith)
  have hhi_nonneg : 0 ≤ hi := hlo_nonneg.trans (by dsimp [lo, hi]; nlinarith)
  have hhi_le_m : hi ≤ (m : ℝ) := by
    have : x₀ + Δ * h ≤ 1 := by nlinarith
    nlinarith
  set k₁ : ℕ := Nat.ceil lo
  set k₂ : ℕ := Nat.floor hi
  have hk₁_ge : lo ≤ (k₁ : ℝ) := Nat.le_ceil lo
  have hk₁_lt : (k₁ : ℝ) < lo + 1 := Nat.ceil_lt_add_one hlo_nonneg
  have hk₂_le : (k₂ : ℝ) ≤ hi := Nat.floor_le hhi_nonneg
  have hk₂_gt : hi - 1 < (k₂ : ℝ) := by linarith [Nat.lt_floor_add_one hi]
  have hk₂_le_m : k₂ ≤ m := by exact_mod_cast hk₂_le.trans hhi_le_m
  have hs_iff : ∀ k : ℕ, |s k| ≤ Δ ↔ k₁ ≤ k ∧ k ≤ k₂ := by
    intro k
    rw [abs_le]
    have h1 : -Δ ≤ s k ↔ k₁ ≤ k := by
      dsimp only [s, k₁, lo]
      rw [le_div_iff₀ hh, Nat.ceil_le]
      constructor <;> intro hk
      · have := mul_le_mul_of_nonneg_left (show x₀ - Δ * h ≤ (k : ℝ) / m by linarith) hm_pos.le
        rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
      · have := (le_div_iff₀ hm_pos).2 (by linarith : (x₀ - Δ * h) * (m : ℝ) ≤ (k : ℝ))
        linarith
    have h2 : s k ≤ Δ ↔ k ≤ k₂ := by
      dsimp only [s, k₂, hi]
      rw [div_le_iff₀ hh, Nat.le_floor_iff hhi_nonneg]
      constructor <;> intro hk
      · have := mul_le_mul_of_nonneg_left (show (k : ℝ) / m ≤ x₀ + Δ * h by linarith) hm_pos.le
        rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
      · have := (div_le_iff₀ hm_pos).2 (by linarith : (k : ℝ) ≤ (x₀ + Δ * h) * (m : ℝ))
        linarith
    exact and_congr h1 h2
  have hsk₁_lo : -Δ ≤ s k₁ := by
    dsimp only [s]; rw [le_div_iff₀ hh]
    have := (le_div_iff₀ hm_pos).2 (by linarith [hk₁_ge] : (x₀ - Δ * h) * (m : ℝ) ≤ (k₁ : ℝ))
    linarith
  have hsk₁_hi : s k₁ < -Δ + ρ := by
    dsimp only [s, ρ]; rw [div_lt_iff₀ hh]
    have : (k₁ : ℝ) / m < x₀ - Δ * h + 1 / m := by
      rw [div_lt_iff₀ hm_pos]
      have : (x₀ - Δ * h + 1 / (m : ℝ)) * (m : ℝ) = lo + 1 := by
        dsimp only [lo]; field_simp [hm_pos.ne']
      linarith [hk₁_lt]
    have hcalc : (-Δ + 1 / ((m : ℝ) * h)) * h = -Δ * h + 1 / (m : ℝ) := by
      field_simp [hm_pos.ne', hh.ne']
    linarith
  have hsk₂_hi : s k₂ ≤ Δ := by
    dsimp only [s]; rw [div_le_iff₀ hh]
    have := (div_le_iff₀ hm_pos).2 (by linarith [hk₂_le] : (k₂ : ℝ) ≤ (x₀ + Δ * h) * (m : ℝ))
    linarith
  have hsk₂_lo : Δ - ρ < s k₂ := by
    dsimp only [s, ρ]; rw [lt_div_iff₀ hh]
    have : x₀ + Δ * h - 1 / (m : ℝ) < (k₂ : ℝ) / m := by
      rw [lt_div_iff₀ hm_pos]
      have : (x₀ + Δ * h - 1 / (m : ℝ)) * (m : ℝ) = hi - 1 := by
        dsimp only [hi]; field_simp [hm_pos.ne']
      linarith [hk₂_gt]
    have hcalc : (Δ - 1 / ((m : ℝ) * h)) * h = Δ * h - 1 / (m : ℝ) := by
      field_simp [hm_pos.ne', hh.ne']
    linarith
  by_cases hord : k₂ < k₁
  · have hzero : ∑ k ∈ range m, (if |s k| ≤ Δ then (s k) ^ q else 0) = 0 := by
      refine sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun hk ↦ ?_
      have ⟨h1, h2⟩ := (hs_iff k).1 hk
      omega
    rw [hzero, mul_zero, zero_sub, abs_neg]
    have h2Δ : 2 * Δ < 2 * ρ := by
      have hk_gap : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hord
      have hhi_lo : hi - lo = 2 * Δ * ((m : ℝ) * h) := by dsimp only [hi, lo]; ring
      have : 2 * Δ * ((m : ℝ) * h) < 2 := by linarith
      have := (lt_div_iff₀ hmh_pos).2 this
      rw [show 2 / ((m : ℝ) * h) = 2 * ρ by dsimp only [ρ]; ring] at this
      exact this
    have hnum : |Δ ^ (q + 1) - (-Δ) ^ (q + 1)| ≤ 2 * Δ := by
      calc
        |Δ ^ (q + 1) - (-Δ) ^ (q + 1)| ≤ |Δ ^ (q + 1)| + |(-Δ) ^ (q + 1)| := abs_sub _ _
        _ = Δ ^ (q + 1) + Δ ^ (q + 1) := by
          rw [abs_pow, abs_pow, abs_neg, abs_of_pos hΔ]
        _ ≤ Δ + Δ := by
          have hpow : Δ ^ (q + 1) ≤ Δ := by
            rw [pow_succ']
            exact mul_le_of_le_one_right hΔ.le (pow_le_one₀ hΔ.le hΔ1)
          linarith
        _ = 2 * Δ := by ring
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((q + 1 : ℕ) : ℝ))]
    calc
      |Δ ^ (q + 1) - (-Δ) ^ (q + 1)| / ((q + 1 : ℕ) : ℝ) ≤
          |Δ ^ (q + 1) - (-Δ) ^ (q + 1)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hq1
      _ = |Δ ^ (q + 1) - (-Δ) ^ (q + 1)| := div_one _
      _ ≤ 2 * Δ := hnum
      _ ≤ 2 * ρ := h2Δ.le
      _ ≤ (2 * (q : ℝ) + 3) / ((m : ℝ) * h) := by
        rw [show (2 * (q : ℝ) + 3) / ((m : ℝ) * h) = (2 * (q : ℝ) + 3) * ρ by
          dsimp only [ρ]; ring]
        exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) q]) hρ_pos.le
  · push Not at hord
    have hsk_abs : ∀ k, k₁ ≤ k → k ≤ k₂ → |s k| ≤ 1 := fun k h1 h2 ↦
      (abs_le.2 ⟨hsk₁_lo.trans (hs_mono h1), (hs_mono h2).trans hsk₂_hi⟩).trans hΔ1
    have htail : |ρ * ∑ k ∈ range m, (if |s k| ≤ Δ then (s k) ^ q else 0) -
        ρ * ∑ k ∈ Finset.Ico k₁ k₂, (s k) ^ q| ≤ ρ := by
      have hfilter : ∑ k ∈ range m, (if |s k| ≤ Δ then (s k) ^ q else 0) =
          ∑ k ∈ (range m).filter (fun k ↦ |s k| ≤ Δ), (s k) ^ q := by rw [sum_filter]
      rw [hfilter]
      by_cases hlt : k₂ < m
      · have hset : (range m).filter (fun k ↦ |s k| ≤ Δ) = insert k₂ (Finset.Ico k₁ k₂) := by
          ext k
          simp only [mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ico, hs_iff]
          omega
        rw [hset, sum_insert (by simp [Finset.mem_Ico]), mul_add, add_sub_cancel_right, abs_mul,
          abs_of_pos hρ_pos, abs_pow]
        exact mul_le_of_le_one_right hρ_pos.le (pow_le_one₀ (abs_nonneg _) (hsk_abs k₂ hord le_rfl))
      · have hset : (range m).filter (fun k ↦ |s k| ≤ Δ) = Finset.Ico k₁ k₂ := by
          ext k
          simp only [mem_filter, Finset.mem_range, Finset.mem_Ico, hs_iff]
          omega
        rw [hset, sub_self, abs_zero]
        exact hρ_pos.le
    have htele : ∑ k ∈ Finset.Ico k₁ k₂,
        ((s (k + 1) ^ (q + 1) - s k ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)) =
        (s k₂ ^ (q + 1) - s k₁ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ) := by
      have h := sum_Ico_sub_self (fun k ↦ s k ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) hord
      simpa only [sub_div] using h
    have hmid : |ρ * ∑ k ∈ Finset.Ico k₁ k₂, (s k) ^ q -
        (s k₂ ^ (q + 1) - s k₁ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)| ≤ 2 * (q : ℝ) * ρ := by
      rw [← htele, mul_sum, ← sum_sub_distrib]
      have hstep_le : ∀ k ∈ Finset.Ico k₁ k₂,
          |ρ * (s k) ^ q - (s (k + 1) ^ (q + 1) - s k ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)| ≤
            (q : ℝ) * ρ ^ 2 := by
        intro k hk
        have hk1 : k₁ ≤ k := (Finset.mem_Ico.1 hk).1
        have hk2 : k + 1 ≤ k₂ := (Finset.mem_Ico.1 hk).2
        rw [abs_sub_comm, ← hs_step k]
        exact abs_div_pow_sub_step_le (hsk_abs k hk1 (Nat.le_of_succ_le hk2))
          (hsk_abs (k + 1) (hk1.trans (Nat.le_succ k)) hk2)
          (hs_mono (Nat.le_succ k)) q
      have hcard : ((Finset.Ico k₁ k₂).card : ℝ) * ρ ≤ 2 := by
        rw [Nat.card_Ico, Nat.cast_sub hord]
        have hdiff_eq : ((k₂ : ℝ) - (k₁ : ℝ)) * ρ = s k₂ - s k₁ := by
          dsimp only [s, ρ]; field_simp [hm_pos.ne', hh.ne']; ring
        rw [hdiff_eq]
        linarith [hsk₂_hi, hsk₁_lo, hΔ1]
      calc
        |∑ k ∈ Finset.Ico k₁ k₂,
            (ρ * (s k) ^ q - (s (k + 1) ^ (q + 1) - s k ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))| ≤
            ∑ k ∈ Finset.Ico k₁ k₂,
              |ρ * (s k) ^ q - (s (k + 1) ^ (q + 1) - s k ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico k₁ k₂, (q : ℝ) * ρ ^ 2 := sum_le_sum hstep_le
        _ = ((Finset.Ico k₁ k₂).card : ℝ) * ρ * ((q : ℝ) * ρ) := by
          rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * ((q : ℝ) * ρ) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (q : ℝ) * ρ := by ring
    have hend : |(s k₂ ^ (q + 1) - s k₁ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ) -
        (Δ ^ (q + 1) - (-Δ) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)| ≤ 2 * ρ := by
      have hq1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos q)
      have hrewrite :
          (s k₂ ^ (q + 1) - s k₁ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ) -
            (Δ ^ (q + 1) - (-Δ) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ) =
          (s k₂ ^ (q + 1) - Δ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ) +
            ((-Δ) ^ (q + 1) - s k₁ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ) := by ring
      rw [hrewrite]
      have h1 : |(s k₂ ^ (q + 1) - Δ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)| ≤ ρ := by
        rw [abs_div, abs_of_pos hq1, div_le_iff₀ hq1]
        have hle := abs_pow_sub_pow_le (by rw [abs_of_pos hΔ]; exact hΔ1)
          (hsk_abs k₂ hord le_rfl) (q + 1)
        have hdist : |s k₂ - Δ| ≤ ρ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsk₂_hi)]; linarith [hsk₂_lo]
        exact hle.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdist hq1.le)
      have h2 : |((-Δ) ^ (q + 1) - s k₁ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ)| ≤ ρ := by
        rw [abs_div, abs_of_pos hq1, div_le_iff₀ hq1]
        have hle := abs_pow_sub_pow_le (hsk_abs k₁ le_rfl hord)
          (by rw [abs_neg, abs_of_pos hΔ]; exact hΔ1) (q + 1)
        have hdist : |-Δ - s k₁| ≤ ρ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsk₁_lo)]; linarith [hsk₁_hi]
        exact hle.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdist hq1.le)
      exact (abs_add_le _ _).trans (by linarith)
    have htri := (abs_sub_le (ρ * ∑ k ∈ range m, (if |s k| ≤ Δ then (s k) ^ q else 0))
      (ρ * ∑ k ∈ Finset.Ico k₁ k₂, (s k) ^ q)
      ((Δ ^ (q + 1) - (-Δ) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))).trans <|
      add_le_add htail <|
      (abs_sub_le (ρ * ∑ k ∈ Finset.Ico k₁ k₂, (s k) ^ q)
        ((s k₂ ^ (q + 1) - s k₁ ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))
        ((Δ ^ (q + 1) - (-Δ) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))).trans
      (add_le_add hmid hend)
    have hrhs : ρ + (2 * (q : ℝ) * ρ + 2 * ρ) = (2 * (q : ℝ) + 3) / ((m : ℝ) * h) := by
      dsimp only [ρ]; ring
    exact htri.trans_eq hrhs

private def empGram1D (l m : ℕ) (h Δ x₀ : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  Matrix.of fun a b ↦
    (1 / ((m : ℝ) * h)) * ∑ k ∈ range m,
      (if |((k : ℝ) / m - x₀) / h| ≤ Δ then
        (((k : ℝ) / m - x₀) / h) ^ (a.1 + b.1) / ((a.1.factorial * b.1.factorial : ℕ) : ℝ)
      else 0)

private lemma empGram1D_isHermitian (l m : ℕ) (h Δ x₀ : ℝ) :
    (empGram1D l m h Δ x₀).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, empGram1D, of_apply]
  rw [Nat.add_comm b.1 a.1, Nat.mul_comm b.1.factorial a.1.factorial]

private lemma empGram1D_sub_posSemidef (l : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (m : ℕ) (h x₀ : ℝ),
      1 ≤ m → 0 < h → h ≤ x₀ → x₀ ≤ 1 - h → M₀ ≤ (m : ℝ) * h →
        (empGram1D l m h Δ x₀ - c₁ • (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)).PosSemidef := by
  obtain ⟨lam₁, hlam₁_pos, hgram_psd⟩ := exists_pos_gram1D_lower l hΔ
  set M₀ : ℝ := max 1 (2 * ((l + 1 : ℕ) : ℝ) * (4 * (l : ℝ) + 3) / lam₁)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M₀, hM₀_pos, lam₁ / 2, half_pos hlam₁_pos, fun m h x₀ hm hh hx_lo hx_hi hmh ↦ ?_⟩
  have hmh1 : 1 ≤ (m : ℝ) * h := (le_max_left _ _).trans hmh
  have hmh_pos : 0 < (m : ℝ) * h := lt_of_lt_of_le zero_lt_one hmh1
  have hentry_err : ∀ a b : Fin (l + 1),
      |(empGram1D l m h Δ x₀ - gram1D l Δ) a b| ≤ (4 * (l : ℝ) + 3) / ((m : ℝ) * h) := by
    intro a b
    have hfac_pos : (0 : ℝ) < ((a.1.factorial * b.1.factorial : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos (Nat.factorial_pos a.1) (Nat.factorial_pos b.1))
    have hfac_ge : (1 : ℝ) ≤ ((a.1.factorial * b.1.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos a.1) (Nat.factorial_pos b.1)
    have hdiff : (empGram1D l m h Δ x₀ - gram1D l Δ) a b =
        ((1 / ((m : ℝ) * h)) * ∑ k ∈ range m,
          (if |((k : ℝ) / m - x₀) / h| ≤ Δ then (((k : ℝ) / m - x₀) / h) ^ (a.1 + b.1) else 0) -
          (Δ ^ (a.1 + b.1 + 1) - (-Δ) ^ (a.1 + b.1 + 1)) / ((a.1 + b.1 + 1 : ℕ) : ℝ)) /
        ((a.1.factorial * b.1.factorial : ℕ) : ℝ) := by
      simp only [Matrix.sub_apply, empGram1D, gram1D, of_apply]
      have hsum_div : ∑ k ∈ range m,
          (if |((k : ℝ) / m - x₀) / h| ≤ Δ then
            (((k : ℝ) / m - x₀) / h) ^ (a.1 + b.1) / ((a.1.factorial * b.1.factorial : ℕ) : ℝ)
          else 0) =
          (∑ k ∈ range m,
            if |((k : ℝ) / m - x₀) / h| ≤ Δ then
              (((k : ℝ) / m - x₀) / h) ^ (a.1 + b.1)
            else 0) / ((a.1.factorial * b.1.factorial : ℕ) : ℝ) := by
        rw [sum_div]
        refine sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      rw [hsum_div]
      have hne1 : ((a.1.factorial * b.1.factorial : ℕ) : ℝ) ≠ 0 := hfac_pos.ne'
      have hne2 : ((a.1 + b.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    rw [hdiff, abs_div, abs_of_pos hfac_pos]
    have hrem := riemann_sum_1D_error (q := a.1 + b.1) hm hh hΔ hΔ1 hx_lo hx_hi
    have hab_le : ((a.1 + b.1 : ℕ) : ℝ) ≤ 2 * (l : ℝ) := by
      have : a.1 + b.1 ≤ 2 * l := by omega
      exact_mod_cast this
    calc
      |(1 / ((m : ℝ) * h)) * ∑ k ∈ range m,
          (if |((k : ℝ) / m - x₀) / h| ≤ Δ then (((k : ℝ) / m - x₀) / h) ^ (a.1 + b.1) else 0) -
          (Δ ^ (a.1 + b.1 + 1) - (-Δ) ^ (a.1 + b.1 + 1)) / ((a.1 + b.1 + 1 : ℕ) : ℝ)| /
        ((a.1.factorial * b.1.factorial : ℕ) : ℝ) ≤
          |(1 / ((m : ℝ) * h)) * ∑ k ∈ range m,
            (if |((k : ℝ) / m - x₀) / h| ≤ Δ then (((k : ℝ) / m - x₀) / h) ^ (a.1 + b.1) else 0) -
            (Δ ^ (a.1 + b.1 + 1) - (-Δ) ^ (a.1 + b.1 + 1)) / ((a.1 + b.1 + 1 : ℕ) : ℝ)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hfac_ge
      _ = _ := div_one _
      _ ≤ (2 * ((a.1 + b.1 : ℕ) : ℝ) + 3) / ((m : ℝ) * h) := hrem
      _ ≤ (4 * (l : ℝ) + 3) / ((m : ℝ) * h) :=
        div_le_div_of_nonneg_right (by linarith) hmh_pos.le
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH_emp : (empGram1D l m h Δ x₀ -
      (lam₁ / 2) • (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ)).IsHermitian := by
    refine (empGram1D_isHermitian l m h Δ x₀).sub ?_
    ext i j
    simp [Matrix.one_apply, eq_comm]
  refine ⟨hH_emp, fun v ↦ ?_⟩
  simp only [star_trivial, sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  have hgram_v : lam₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (gram1D l Δ *ᵥ v) := by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hgram_psd).2 v
    simp only [star_trivial, sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at h0
    exact h0
  set E := empGram1D l m h Δ x₀ - gram1D l Δ
  have herr_quad : |v ⬝ᵥ (E *ᵥ v)| ≤ (lam₁ / 2) * (v ⬝ᵥ v) := by
    have hcs : (∑ a : Fin (l + 1), |v a|) ^ 2 ≤ ((l + 1 : ℕ) : ℝ) * (v ⬝ᵥ v) := by
      have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin (l + 1))))
        (f := fun a ↦ |v a|)
      simp only [card_univ, Fintype.card_fin, sq_abs] at h
      simpa only [dotProduct, sq] using h
    have hbound1 : |v ⬝ᵥ (E *ᵥ v)| ≤
        ((4 * (l : ℝ) + 3) / ((m : ℝ) * h)) * (∑ a : Fin (l + 1), |v a|) ^ 2 := by
      simp only [dotProduct, mulVec, mul_sum]
      calc
        |∑ a, ∑ b, v a * (E a b * v b)| ≤ ∑ a, ∑ b, |v a * (E a b * v b)| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a, ∑ b, ((4 * (l : ℝ) + 3) / ((m : ℝ) * h)) * (|v a| * |v b|) := by
          refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_mul]
          have := mul_le_mul_of_nonneg_right (hentry_err a b) (mul_nonneg (abs_nonneg (v a))
            (abs_nonneg (v b)))
          linarith [show |v a| * (|E a b| * |v b|) = |E a b| * (|v a| * |v b|) by ring]
        _ = ((4 * (l : ℝ) + 3) / ((m : ℝ) * h)) * (∑ a : Fin (l + 1), |v a|) ^ 2 := by
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun a _ ↦ by rw [mul_sum]
    have hcoeff : ((4 * (l : ℝ) + 3) / ((m : ℝ) * h)) * ((l + 1 : ℕ) : ℝ) ≤ lam₁ / 2 := by
      have hM : 2 * ((l + 1 : ℕ) : ℝ) * (4 * (l : ℝ) + 3) / lam₁ ≤ (m : ℝ) * h :=
        (le_max_right _ _).trans hmh
      rw [div_le_iff₀ hlam₁_pos] at hM
      rw [div_mul_eq_mul_div, div_le_iff₀ hmh_pos]
      linarith
    calc
      |v ⬝ᵥ (E *ᵥ v)| ≤ ((4 * (l : ℝ) + 3) / ((m : ℝ) * h)) * (∑ a, |v a|) ^ 2 := hbound1
      _ ≤ ((4 * (l : ℝ) + 3) / ((m : ℝ) * h)) * (((l + 1 : ℕ) : ℝ) * (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (((4 * (l : ℝ) + 3) / ((m : ℝ) * h)) * ((l + 1 : ℕ) : ℝ)) * (v ⬝ᵥ v) := by ring
      _ ≤ (lam₁ / 2) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
  have hsplit : v ⬝ᵥ (empGram1D l m h Δ x₀ *ᵥ v) =
      v ⬝ᵥ (gram1D l Δ *ᵥ v) + v ⬝ᵥ (E *ᵥ v) := by
    dsimp only [E]
    rw [sub_mulVec, dotProduct_sub]
    ring
  linarith [(abs_le.1 herr_quad).1]

private def prodMatrix {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ :=
  Matrix.of fun s r ↦ ∏ j : Fin d, A j (s j) (r j)

private lemma prodMatrix_sub_pow_posSemidef {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∀ {d : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ),
      (∀ j : Fin d, (A j - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) →
      (prodMatrix A - c ^ d • (1 : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ)).PosSemidef := by
  intro d
  induction d with
  | zero =>
    intro A _
    have heq : prodMatrix A - c ^ 0 • (1 : Matrix (Fin 0 → Fin n) (Fin 0 → Fin n) ℝ) = 0 := by
      ext s r
      have hsr : s = r := Subsingleton.elim s r
      subst hsr
      simp [prodMatrix]
    rw [heq]
    exact Matrix.PosSemidef.zero
  | succ d ih =>
    intro A hA
    set B : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ := prodMatrix (fun j ↦ A j.succ)
    have hP : (A 0 - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := hA 0
    have hQ : (B - c ^ d • (1 : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ)).PosSemidef :=
      ih (fun j ↦ A j.succ) fun j ↦ hA j.succ
    set P := A 0 - c • (1 : Matrix (Fin n) (Fin n) ℝ)
    set Q := B - c ^ d • (1 : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ)
    have hkron_psd : ((A 0) ⊗ₖ B - c ^ (d + 1) • (1 : Matrix (Fin n × (Fin d → Fin n))
        (Fin n × (Fin d → Fin n)) ℝ)).PosSemidef := by
      have hident : (A 0) ⊗ₖ B - c ^ (d + 1) • (1 : Matrix (Fin n × (Fin d → Fin n))
          (Fin n × (Fin d → Fin n)) ℝ) =
          c ^ d • (P ⊗ₖ (1 : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ)) +
          c • ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Q) + P ⊗ₖ Q := by
        ext ⟨i₁, s₁⟩ ⟨i₂, s₂⟩
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, P, Q, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
        by_cases h1 : i₁ = i₂ <;> by_cases h2 : s₁ = s₂ <;> simp [h1, h2] <;> ring
      rw [hident]
      exact ((hP.kronecker Matrix.PosSemidef.one).smul (pow_nonneg hc d)).add
        ((Matrix.PosSemidef.one.kronecker hQ).smul hc) |>.add (hP.kronecker hQ)
    let e : (Fin (d + 1) → Fin n) ≃ Fin n × (Fin d → Fin n) :=
      (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin n)).symm
    have hsub : prodMatrix A - c ^ (d + 1) • (1 : Matrix (Fin (d + 1) → Fin n)
        (Fin (d + 1) → Fin n) ℝ) =
        ((A 0) ⊗ₖ B - c ^ (d + 1) • (1 : Matrix (Fin n × (Fin d → Fin n))
          (Fin n × (Fin d → Fin n)) ℝ)).submatrix e e := by
      ext s r
      have hiff : s = r ↔ (s 0, Fin.tail s) = (r 0, Fin.tail r) := by
        constructor
        · intro h; subst h; rfl
        · intro h
          have h0 : s 0 = r 0 := congrArg Prod.fst h
          have ht : Fin.tail s = Fin.tail r := congrArg Prod.snd h
          funext j
          refine Fin.cases h0 (fun i ↦ congrFun ht i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, prodMatrix, Matrix.of_apply,
        Matrix.submatrix_apply, Matrix.kroneckerMap_apply, B, Matrix.one_apply, smul_eq_mul,
        Fin.prod_univ_succ, e, Fin.consEquiv_symm_apply]
      simp [hiff, Fin.tail]
    rw [hsub]
    exact hkron_psd.submatrix e

private lemma uniformGrid_near_card_le (d m : ℕ) {h : ℝ} (x : Fin d → ℝ)
    (hm : 1 ≤ m) (hh : 0 < h) (hmh : 1 ≤ (m : ℝ) * h) :
    (((uniformGrid d m).filter fun y ↦ ∀ j : Fin d, |(y j - x j) / h| ≤ 1).card : ℝ) ≤
      (3 * ((m : ℝ) * h)) ^ d := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  set S₁ : Fin d → Finset ℝ := fun j ↦
    ((range m).filter fun k : ℕ ↦ |((k : ℝ) / m - x j) / h| ≤ 1).image
      fun k : ℕ ↦ (k : ℝ) / (m : ℝ)
  have hsub : ((uniformGrid d m).filter fun y ↦ ∀ j : Fin d, |(y j - x j) / h| ≤ 1) ⊆
      Fintype.piFinset S₁ := by
    intro y hy
    rw [mem_filter, uniformGrid_def, Fintype.mem_piFinset] at hy
    rw [Fintype.mem_piFinset]
    intro j
    obtain ⟨k, hk_range, hk_eq⟩ := mem_image.1 (hy.1 j)
    exact mem_image.2 ⟨k, mem_filter.2 ⟨hk_range, by rw [hk_eq]; exact hy.2 j⟩, hk_eq⟩
  have hcard_j : ∀ j : Fin d, ((S₁ j).card : ℝ) ≤ 3 * ((m : ℝ) * h) := by
    intro j
    set lo : ℤ := Int.ceil ((m : ℝ) * (x j - h))
    set hi : ℤ := Int.floor ((m : ℝ) * (x j + h))
    have hfilt_sub : ((range m).filter fun k : ℕ ↦ |((k : ℝ) / m - x j) / h| ≤ 1).image
        (fun k : ℕ ↦ (k : ℤ)) ⊆ Finset.Icc lo hi := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
      have hcond := (mem_filter.1 hk).2
      rw [abs_le, le_div_iff₀ hh, div_le_iff₀ hh] at hcond
      rw [Finset.mem_Icc]
      refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
      · have := mul_le_mul_of_nonneg_left (show x j - h ≤ (k : ℝ) / m by linarith) hm_pos.le
        rw [mul_div_cancel₀ _ hm_pos.ne'] at this
        simpa using this
      · have := mul_le_mul_of_nonneg_left (show (k : ℝ) / m ≤ x j + h by linarith) hm_pos.le
        rw [mul_div_cancel₀ _ hm_pos.ne'] at this
        simpa using this
    have hcard_nat : (S₁ j).card ≤ (Finset.Icc lo hi).card := by
      calc
        (S₁ j).card ≤ ((range m).filter fun k : ℕ ↦ |((k : ℝ) / m - x j) / h| ≤ 1).card :=
          card_image_le
        _ = (((range m).filter fun k : ℕ ↦ |((k : ℝ) / m - x j) / h| ≤ 1).image
            (fun k : ℕ ↦ (k : ℤ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
        _ ≤ (Finset.Icc lo hi).card := card_le_card hfilt_sub
    have hcard_icc : ((Finset.Icc lo hi).card : ℝ) ≤ 3 * ((m : ℝ) * h) := by
      rw [Int.card_Icc]
      by_cases hneg : hi + 1 - lo ≤ 0
      · rw [Int.toNat_of_nonpos hneg, Nat.cast_zero]; positivity
      · push Not at hneg
        have hcast : ((Int.toNat (hi + 1 - lo) : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hneg.le
        rw [hcast]
        have h1 : (hi : ℝ) ≤ (m : ℝ) * (x j + h) := Int.floor_le _
        have h2 : (m : ℝ) * (x j - h) ≤ (lo : ℝ) := Int.le_ceil _
        linarith
    exact (Nat.cast_le.2 hcard_nat).trans hcard_icc
  calc
    (((uniformGrid d m).filter fun y ↦ ∀ j : Fin d, |(y j - x j) / h| ≤ 1).card : ℝ) ≤
        ((Fintype.piFinset S₁).card : ℝ) := Nat.cast_le.2 (card_le_card hsub)
    _ = ∏ j : Fin d, ((S₁ j).card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ _j : Fin d, (3 * ((m : ℝ) * h)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ Nat.cast_nonneg _) (fun j _ ↦ hcard_j j)
    _ = (3 * ((m : ℝ) * h)) ^ d := by rw [prod_const, card_univ, Fintype.card_fin]

/-- **Uniform design-matrix coercivity and $\ell^1$ weight stability:** for any smoothing kernel
`K` satisfying `IsLocalPolyKernel K Kmin Kmax Δ`, any dimension `d`, and any polynomial degree `l`,
there exist constants `M₀ > 0`, `lamStar > 0`, and `Cw > 0` such that whenever `1 ≤ m`, `0 < h`,
`M₀ ≤ m * h`, and `x ∈ [h, 1 - h]^d`:
1. `localDesignMatrix K d l m h x` is uniformly coercive (`lamStar * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B(x) *ᵥ v)`);
2. `localDesignMatrix K d l m h x` is invertible (`IsUnit (localDesignMatrix K d l m h x).det`);
3. the $\ell^1$ sum of interpolation weights satisfies
   `∑ y ∈ uniformGrid d m, |localPolyWeight K d l m h x y| ≤ Cw`. -/
theorem exists_localDesignMatrix_coercive_and_weight_l1_le
    {K : ℝ → ℝ} {Kmin Kmax Δ : ℝ} (hK : IsLocalPolyKernel K Kmin Kmax Δ) (d l : ℕ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∃ lamStar : ℝ, 0 < lamStar ∧ ∃ Cw : ℝ, 0 < Cw ∧
      ∀ (m : ℕ) (h : ℝ) (x : Fin d → ℝ),
        1 ≤ m → 0 < h → M₀ ≤ (m : ℝ) * h → x ∈ interiorDataCube d h →
          (∀ v : multiIndexSet d l → ℝ,
            lamStar * (v ⬝ᵥ v) ≤ v ⬝ᵥ (localDesignMatrix K d l m h x *ᵥ v)) ∧
          IsUnit (localDesignMatrix K d l m h x).det ∧
          ∑ y ∈ uniformGrid d m, |localPolyWeight K d l m h x y| ≤ Cw := by
  obtain ⟨hKmin, hKle, hΔ, hΔ1, hKnn, hKmax, hKsupp, hKlow⟩ :=
    (isLocalPolyKernel_def K Kmin Kmax Δ).mp hK
  obtain ⟨M₀, hM₀_pos, c₁, hc₁_pos, hemp_psd⟩ := empGram1D_sub_posSemidef l hΔ hΔ1
  set M₁ : ℝ := max 1 M₀
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set lamStar : ℝ := (Kmin * c₁) ^ d
  have hlam_pos : 0 < lamStar := pow_pos (mul_pos hKmin hc₁_pos) d
  have hN_pos : 0 < (multiIndexSet d l).card :=
    Finset.card_pos.2 ⟨0, zero_mem_multiIndexSet d l⟩
  set Cw : ℝ := (3 * Kmax) ^ d * Real.sqrt ((multiIndexSet d l).card : ℝ) / lamStar
  have hKmax_pos : 0 < Kmax := hKmin.trans_le hKle
  have hCw_pos : 0 < Cw := by positivity
  refine ⟨M₁, hM₁_pos, lamStar, hlam_pos, Cw, hCw_pos, fun m h x hm hh hmh hx ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hmh1 : 1 ≤ (m : ℝ) * h := (le_max_left _ _).trans hmh
  have hmhM₀ : M₀ ≤ (m : ℝ) * h := (le_max_right _ _).trans hmh
  have hmh_pos : 0 < (m : ℝ) * h := lt_of_lt_of_le zero_lt_one hmh1
  rw [interiorDataCube_def, Set.mem_Icc] at hx
  have hB_coercive : ∀ v : multiIndexSet d l → ℝ,
      lamStar * (v ⬝ᵥ v) ≤ v ⬝ᵥ (localDesignMatrix K d l m h x *ᵥ v) := by
    intro v
    set B := localDesignMatrix K d l m h x
    set BΔ : Matrix (multiIndexSet d l) (multiIndexSet d l) ℝ :=
      Matrix.of fun s r ↦ ∏ j : Fin d,
        empGram1D l m h Δ (x j)
          ⟨s.1 j, Nat.lt_succ_iff.2 ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)).trans (multiIndexDeg_def s.1 ▸ mem_multiIndexSet_iff.1 s.2))⟩
          ⟨r.1 j, Nat.lt_succ_iff.2 ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)).trans (multiIndexDeg_def r.1 ▸ mem_multiIndexSet_iff.1 r.2))⟩
    have hquad_gen : ∀ K' : ℝ → ℝ,
        v ⬝ᵥ (localDesignMatrix K' d l m h x *ᵥ v) =
          (1 / ((m : ℝ) * h) ^ d) * ∑ y ∈ uniformGrid d m,
            (∏ j : Fin d, K' ((y j - x j) / h)) *
              (∑ s : multiIndexSet d l,
                v s * polyBasisVec d l (fun j ↦ (y j - x j) / h) s) ^ 2 := by
      intro K'
      rw [localDesignMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul]
      have h1 : ∀ s : multiIndexSet d l,
          v s * ∑ r : multiIndexSet d l,
            (∑ y ∈ uniformGrid d m, (∏ j : Fin d, K' ((y j - x j) / h)) *
              (polyBasisVec d l (fun j ↦ (y j - x j) / h) s *
                polyBasisVec d l (fun j ↦ (y j - x j) / h) r)) * v r =
          ∑ y ∈ uniformGrid d m, ∑ r : multiIndexSet d l,
            v s * ((∏ j : Fin d, K' ((y j - x j) / h)) *
              (polyBasisVec d l (fun j ↦ (y j - x j) / h) s *
                polyBasisVec d l (fun j ↦ (y j - x j) / h) r) * v r) := by
        intro s
        rw [mul_sum]
        trans ∑ r : multiIndexSet d l, ∑ y ∈ uniformGrid d m,
            v s * ((∏ j : Fin d, K' ((y j - x j) / h)) *
              (polyBasisVec d l (fun j ↦ (y j - x j) / h) s *
                polyBasisVec d l (fun j ↦ (y j - x j) / h) r) * v r)
        · refine sum_congr rfl fun r _ ↦ ?_
          rw [sum_mul, mul_sum]
        · exact sum_comm
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ by ring
    have hB_quad := hquad_gen K
    have hBΔ_eq : BΔ = localDesignMatrix (fun t ↦ if |t| ≤ Δ then 1 else 0) d l m h x := by
      ext s r
      simp only [BΔ, Matrix.of_apply, empGram1D, localDesignMatrix_def, Matrix.smul_apply,
        Matrix.sum_apply, vecMulVec_apply, smul_eq_mul]
      rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, _root_.one_div_pow]
      congr 1
      rw [Finset.prod_univ_sum]
      have hgrid_eq : uniformGrid d m =
          (Fintype.piFinset fun _ : Fin d ↦ range m).image
            (fun k : Fin d → ℕ ↦ fun j : Fin d ↦ (k j : ℝ) / (m : ℝ)) := by
        ext y
        rw [uniformGrid_def, Fintype.mem_piFinset, mem_image]
        constructor
        · intro hy
          choose k hk_mem hk_eq using fun j ↦ mem_image.1 (hy j)
          exact ⟨k, Fintype.mem_piFinset.2 hk_mem, funext hk_eq⟩
        · rintro ⟨k, hk, rfl⟩ j
          exact mem_image.2 ⟨k j, Fintype.mem_piFinset.1 hk j, rfl⟩
      have hinj : Set.InjOn (fun k : Fin d → ℕ ↦ fun j : Fin d ↦ (k j : ℝ) / (m : ℝ))
          (Fintype.piFinset fun _ : Fin d ↦ range m) := by
        intro k₁ _ k₂ _ hk
        funext j
        have hj := congrFun hk j
        exact Nat.cast_injective ((div_left_inj₀ hm_pos.ne').1 hj)
      rw [hgrid_eq, sum_image hinj]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [polyBasisVec_def, monomialTerm_def, multiIndexFact_def]
      rw [div_mul_div_comm, ← Finset.prod_mul_distrib, Nat.cast_prod, Nat.cast_prod,
        ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [one_mul, pow_add, Nat.cast_mul]
      · simp
    have hBΔ_quad : v ⬝ᵥ (BΔ *ᵥ v) =
        (1 / ((m : ℝ) * h) ^ d) * ∑ y ∈ uniformGrid d m,
          (∏ j : Fin d, if |(y j - x j) / h| ≤ Δ then (1 : ℝ) else 0) *
            (∑ s : multiIndexSet d l, v s * polyBasisVec d l (fun j ↦ (y j - x j) / h) s) ^ 2 := by
      rw [hBΔ_eq]
      exact hquad_gen (fun t ↦ if |t| ≤ Δ then 1 else 0)
    have hB_ge_BΔ : Kmin ^ d * (v ⬝ᵥ (BΔ *ᵥ v)) ≤ v ⬝ᵥ (B *ᵥ v) := by
      rw [hB_quad, hBΔ_quad, ← mul_assoc, mul_comm (Kmin ^ d), mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) (by positivity)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [show Kmin ^ d = ∏ _j : Fin d, Kmin by rw [prod_const, card_univ, Fintype.card_fin],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · split_ifs <;> positivity
      · split_ifs with hj
        · rw [mul_one]; exact hKlow _ hj
        · rw [mul_zero]; exact hKnn _
    have hkron := prodMatrix_sub_pow_posSemidef hc₁_pos.le
      (fun j : Fin d ↦ empGram1D l m h Δ (x j))
      fun j ↦ hemp_psd m h (x j) hm hh (hx.1 j) (hx.2 j) hmhM₀
    let embed : multiIndexSet d l → (Fin d → Fin (l + 1)) := fun s j ↦
      ⟨s.1 j, Nat.lt_succ_iff.2 ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)).trans (multiIndexDeg_def s.1 ▸ mem_multiIndexSet_iff.1 s.2))⟩
    have hembed_inj : Function.Injective embed := by
      intro s₁ s₂ hEq
      exact Subtype.ext (funext fun j ↦ congrArg Fin.val (congrFun hEq j))
    have hBΔ_sub : BΔ - c₁ ^ d • (1 : Matrix (multiIndexSet d l) (multiIndexSet d l) ℝ) =
        (prodMatrix (fun j : Fin d ↦ empGram1D l m h Δ (x j)) -
          c₁ ^ d • (1 : Matrix (Fin d → Fin (l + 1)) (Fin d → Fin (l + 1)) ℝ)).submatrix
          embed embed := by
      ext s r
      simp only [Matrix.sub_apply, Matrix.smul_apply, BΔ, Matrix.of_apply, prodMatrix,
        Matrix.submatrix_apply, Matrix.one_apply, smul_eq_mul, embed, hembed_inj.eq_iff]
    have hBΔ_psd : (BΔ - c₁ ^ d • (1 : Matrix (multiIndexSet d l)
        (multiIndexSet d l) ℝ)).PosSemidef := by
      rw [hBΔ_sub]
      exact hkron.submatrix embed
    have hBΔ_ge : c₁ ^ d * (v ⬝ᵥ v) ≤ v ⬝ᵥ (BΔ *ᵥ v) := by
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hBΔ_psd).2 v
      simp only [star_trivial, sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul, sub_nonneg] at h0
      exact h0
    calc
      lamStar * (v ⬝ᵥ v) = Kmin ^ d * (c₁ ^ d * (v ⬝ᵥ v)) := by
        dsimp only [lamStar]; rw [mul_pow, mul_assoc]
      _ ≤ Kmin ^ d * (v ⬝ᵥ (BΔ *ᵥ v)) := mul_le_mul_of_nonneg_left hBΔ_ge (pow_nonneg hKmin.le d)
      _ ≤ v ⬝ᵥ (B *ᵥ v) := hB_ge_BΔ
  have hB_herm : (localDesignMatrix K d l m h x).IsHermitian := by
    ext s r
    simp only [conjTranspose_apply, star_trivial, localDesignMatrix_def, Matrix.smul_apply,
      Matrix.sum_apply, vecMulVec_apply, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun y _ ↦ by ring
  have hB_posDef : (localDesignMatrix K d l m h x).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hB_herm, fun v hv ↦ ?_⟩
    simp only [star_trivial]
    have hvv : 0 < v ⬝ᵥ v := by
      have hex : ∃ s, v s ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      obtain ⟨s₀, hs₀⟩ := hex
      exact Finset.sum_pos' (fun s _ ↦ mul_self_nonneg (v s))
        ⟨s₀, Finset.mem_univ s₀, mul_self_pos.2 hs₀⟩
    exact (mul_pos hlam_pos hvv).trans_le (hB_coercive v)
  have hdet : IsUnit (localDesignMatrix K d l m h x).det :=
    isUnit_iff_ne_zero.2 hB_posDef.det_pos.ne'
  have hl1 : ∑ y ∈ uniformGrid d m, |localPolyWeight K d l m h x y| ≤ Cw := by
    set B := localDesignMatrix K d l m h x
    have hinv_norm : ∀ u : multiIndexSet d l → ℝ,
        |(B⁻¹ *ᵥ u) ⟨0, zero_mem_multiIndexSet d l⟩| ≤ Real.sqrt (u ⬝ᵥ u) / lamStar := by
      intro u
      set z := B⁻¹ *ᵥ u
      have hBz : B *ᵥ z = u := by
        dsimp only [z]
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, one_mulVec]
      have hcoer : lamStar * (z ⬝ᵥ z) ≤ z ⬝ᵥ u := by
        rw [← hBz]; exact hB_coercive z
      have hcs : z ⬝ᵥ u ≤ Real.sqrt (z ⬝ᵥ z) * Real.sqrt (u ⬝ᵥ u) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (multiIndexSet d l)) z u
        have hnn_z : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (z s)
        have hnn_u : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (u s)
        have hsq : (z ⬝ᵥ u) ^ 2 ≤ (Real.sqrt (z ⬝ᵥ z) * Real.sqrt (u ⬝ᵥ u)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hnn_z, Real.sq_sqrt hnn_u]
          simpa only [dotProduct, sq] using h
        exact le_of_sq_le_sq hsq (by positivity)
      have hz_norm : Real.sqrt (z ⬝ᵥ z) ≤ Real.sqrt (u ⬝ᵥ u) / lamStar := by
        rw [le_div_iff₀ hlam_pos]
        by_cases hz0 : Real.sqrt (z ⬝ᵥ z) = 0
        · rw [hz0, zero_mul]; exact Real.sqrt_nonneg _
        · have hz_pos : 0 < Real.sqrt (z ⬝ᵥ z) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz0)
          have hnn_z : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (z s)
          have hmul : lamStar * (Real.sqrt (z ⬝ᵥ z) * Real.sqrt (z ⬝ᵥ z)) ≤
              Real.sqrt (z ⬝ᵥ z) * Real.sqrt (u ⬝ᵥ u) := by
            rw [← sq, Real.sq_sqrt hnn_z]; exact hcoer.trans hcs
          exact le_of_mul_le_mul_left (by linarith) hz_pos
      have hcoord : |z ⟨0, zero_mem_multiIndexSet d l⟩| ≤ Real.sqrt (z ⬝ᵥ z) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have hmem := Finset.single_le_sum (f := fun s : multiIndexSet d l ↦ z s * z s)
          (fun s _ ↦ mul_self_nonneg (z s)) (Finset.mem_univ ⟨0, zero_mem_multiIndexSet d l⟩)
        simpa only [sq, dotProduct] using hmem
      exact hcoord.trans hz_norm
    have hsplit_sum : ∑ y ∈ uniformGrid d m, |localPolyWeight K d l m h x y| =
        ∑ y ∈ (uniformGrid d m).filter (fun y ↦ ∀ j : Fin d, |(y j - x j) / h| ≤ 1),
          |localPolyWeight K d l m h x y| := by
      rw [sum_filter]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy : ∀ j : Fin d, |(y j - x j) / h| ≤ 1
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        push Not at hy
        obtain ⟨j₀, hj₀⟩ := hy
        rw [localPolyWeight_def, localPolyWeightVec_def, Pi.smul_apply, smul_eq_mul,
          Finset.prod_eq_zero (Finset.mem_univ j₀) (hKsupp _ hj₀), mul_zero, zero_mul, abs_zero]
    rw [hsplit_sum]
    have hterm : ∀ y ∈ (uniformGrid d m).filter (fun y ↦ ∀ j : Fin d, |(y j - x j) / h| ≤ 1),
        |localPolyWeight K d l m h x y| ≤
          (1 / ((m : ℝ) * h) ^ d) * Kmax ^ d *
            (Real.sqrt ((multiIndexSet d l).card : ℝ) / lamStar) := by
      intro y hy
      have hy_near : ∀ j : Fin d, |(y j - x j) / h| ≤ 1 := (mem_filter.1 hy).2
      rw [localPolyWeight_def, localPolyWeightVec_def, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / ((m : ℝ) * h) ^ d),
        abs_of_nonneg (prod_nonneg fun j _ ↦ hKnn _)]
      have hKprod : ∏ j : Fin d, K ((y j - x j) / h) ≤ Kmax ^ d := by
        calc
          ∏ j : Fin d, K ((y j - x j) / h) ≤ ∏ _j : Fin d, Kmax :=
            Finset.prod_le_prod₀ (fun j _ ↦ hKnn _) (fun j _ ↦ hKmax _)
          _ = Kmax ^ d := by rw [prod_const, card_univ, Fintype.card_fin]
      set u := polyBasisVec d l (fun j ↦ (y j - x j) / h)
      have hu_norm : Real.sqrt (u ⬝ᵥ u) ≤ Real.sqrt ((multiIndexSet d l).card : ℝ) := by
        refine Real.sqrt_le_sqrt ?_
        have hsq_le : ∀ s : multiIndexSet d l, u s * u s ≤ 1 := fun s ↦ by
          have habs : |u s| ≤ 1 := by
            dsimp only [u]
            have hfac_abs : |(multiIndexFact s.1 : ℝ)| = (multiIndexFact s.1 : ℝ) :=
              abs_of_pos (Nat.cast_pos.2
                (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_multiIndexFact s.1)))
            rw [polyBasisVec_def, abs_div, hfac_abs]
            have hnum : |monomialTerm (fun j ↦ (y j - x j) / h) s.1| ≤ 1 := by
              rw [monomialTerm_def, Finset.abs_prod]
              calc
                ∏ j : Fin d, |((y j - x j) / h) ^ s.1 j| =
                    ∏ j : Fin d, |(y j - x j) / h| ^ s.1 j :=
                  prod_congr rfl fun j _ ↦ abs_pow _ _
                _ ≤ ∏ _j : Fin d, (1 : ℝ) :=
                  Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (abs_nonneg _) _)
                    (fun j _ ↦ pow_le_one₀ (abs_nonneg _) (hy_near j))
                _ = 1 := Finset.prod_const_one
            have hden : (1 : ℝ) ≤ (multiIndexFact s.1 : ℝ) := by
              exact_mod_cast one_le_multiIndexFact s.1
            exact (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden).trans
              (by rw [div_one]; exact hnum)
          have h1 : u s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u s)]
          simpa only [sq] using h1
        calc
          u ⬝ᵥ u = ∑ s : multiIndexSet d l, u s * u s := rfl
          _ ≤ ∑ _s : multiIndexSet d l, (1 : ℝ) := sum_le_sum fun s _ ↦ hsq_le s
          _ = ((multiIndexSet d l).card : ℝ) := by simp
      have hvec := (hinv_norm u).trans (div_le_div_of_nonneg_right hu_norm hlam_pos.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hKprod (by positivity)) hvec
        (abs_nonneg _) (by positivity)
    calc
      ∑ y ∈ (uniformGrid d m).filter (fun y ↦ ∀ j : Fin d, |(y j - x j) / h| ≤ 1),
          |localPolyWeight K d l m h x y| ≤
          (((uniformGrid d m).filter (fun y ↦ ∀ j : Fin d, |(y j - x j) / h| ≤ 1)).card : ℝ) *
            ((1 / ((m : ℝ) * h) ^ d) * Kmax ^ d *
              (Real.sqrt ((multiIndexSet d l).card : ℝ) / lamStar)) := by
        simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm
      _ ≤ (3 * ((m : ℝ) * h)) ^ d * ((1 / ((m : ℝ) * h) ^ d) * Kmax ^ d *
            (Real.sqrt ((multiIndexSet d l).card : ℝ) / lamStar)) :=
        mul_le_mul_of_nonneg_right (uniformGrid_near_card_le d m x hm hh hmh1) (by positivity)
      _ = Cw := by
        dsimp only [Cw]
        rw [mul_pow, mul_pow]
        have hmh_pow : ((m : ℝ) * h) ^ d ≠ 0 := (pow_pos hmh_pos d).ne'
        field_simp [hmh_pow, hlam_pos.ne']
        rw [← mul_pow]
  exact ⟨hB_coercive, hdet, hl1⟩

end Statistics

end
