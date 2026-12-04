module

public import PaperLib.Analysis.SidonSet.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Rudin's Subgaussian $\Lambda(p)$ Theorem and Dissociate Riesz-Product Witnesses

This module proves Rudin's 1960 theorem that every Sidon set `S ⊆ (d → ℤ)` satisfies the
subgaussian $\Lambda(p)$ growth estimate $\|P\|_{L^p} \le K C \sqrt{p}\,\|P\|_{L^2}$ for all
`p > 2`, together with the Riesz product theorem for dissociate sets and canonical infinite and
negative witnesses.

## Main declarations

* `UnitAddTorus.rudinSubgaussianConst`, `UnitAddTorus.IsSidonSetWith.torusLpNorm_le_rademacher`,
  `UnitAddTorus.exists_sign_torusLpNorm_two_mul_le`,
  `UnitAddTorus.IsSidonSetWith.hasSubgaussianLambdaWith`,
  `UnitAddTorus.IsSidonSet.hasSubgaussianLambda`:
  duality step, discrete Rademacher Khintchine inequality for even exponents, and Rudin's theorem
  with explicit constant $4 \sqrt{e} C$.
* `UnitAddTorus.IsDissociateSet`, `UnitAddTorus.IsDissociateSet.isSidonSetWith_two`,
  `UnitAddTorus.IsDissociateSet.isSidonSetWith_four`, `UnitAddTorus.IsDissociateSet.isSidonSet`:
  dissociate frequency sets and Riesz-product proof that every dissociate set is Sidon with
  constant `2` (and hence `4`).
* `UnitAddTorus.lacunaryPowThreeSet`, `UnitAddTorus.isSidonSet_lacunaryPowThreeSet`,
  `UnitAddTorus.hasSubgaussianLambda_lacunaryPowThreeSet`,
  `UnitAddTorus.not_hasSubgaussianLambda_univ`, `UnitAddTorus.not_isSidonSet_univ`:
  infinite lacunary witness $\{3^k e_{i_0} : k \in \mathbb{N}\}$ and Dirichlet-kernel $L^4 / L^2$
  non-example showing `(Set.univ : Set (d → ℤ))` is neither subgaussian $\Lambda(p)$ nor Sidon.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace UnitAddTorus

/-! ### 1. Rudin's subgaussian $\Lambda(p)$ theorem (1960) -/

section Rudin

variable {d : Type*} [Fintype d]

/-- Universal constant $4 \sqrt{e}$ in Rudin's subgaussian $\Lambda(p)$ bound for Sidon sets. -/
noncomputable def rudinSubgaussianConst : ℝ := 4 * Real.sqrt (Real.exp 1)

/-- Definitional unfolding of `UnitAddTorus.rudinSubgaussianConst`. -/
theorem rudinSubgaussianConst_def : rudinSubgaussianConst = 4 * Real.sqrt (Real.exp 1) := rfl

/-- `UnitAddTorus.rudinSubgaussianConst` is strictly positive. -/
theorem rudinSubgaussianConst_pos : 0 < rudinSubgaussianConst := by
  rw [rudinSubgaussianConst_def]; positivity

/-- **Duality step of Rudin's theorem**: on a Sidon set with constant `C ≥ 0`, every `F`-polynomial
is dominated in $L^p(\mathbb{T}^d)$ (`1 < p`) by `C` times its Rademacher-randomized version for
any sign choice `ε : (d → ℤ) → ℤ` with `|ε ξ| = 1` on `F`. -/
theorem IsSidonSetWith.torusLpNorm_le_rademacher {S : Set (d → ℤ)} {C : ℝ}
    (hC : 0 ≤ C) (hS : IsSidonSetWith S C) {p : ℝ} (hp : 1 < p)
    {F : Finset (d → ℤ)} (hF : (F : Set (d → ℤ)) ⊆ S) (a : (d → ℤ) → ℂ)
    {ε : (d → ℤ) → ℤ} (hε : ∀ ξ ∈ F, |ε ξ| = 1) :
    torusLpNorm p (trigPolyMap F a) ≤
      C * torusLpNorm p (trigPolyMap F (fun ξ ↦ (ε ξ : ℂ) * a ξ)) := by
  classical
  let P := trigPolyMap F a
  let Pε := trigPolyMap F (fun ξ ↦ (ε ξ : ℂ) * a ξ)
  set Ip : ℝ := ∫ x : UnitAddTorus d, ‖P x‖ ^ p ∂haarMeasure d
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hIp_nonneg : 0 ≤ Ip := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (P x)) p
  rcases eq_or_lt_of_le hIp_nonneg with hI0 | hIpos
  · rw [torusLpNorm_def]; change Ip ^ (1 / p) ≤ C * torusLpNorm p Pε
    rw [← hI0, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    exact mul_nonneg hC (torusLpNorm_nonneg _ _)
  · let q : ℝ := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    let ψ : UnitAddTorus d → ℂ := fun x ↦
      if P x = 0 then 0 else ((‖P x‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (P x)
    have hψ_meas : AEStronglyMeasurable ψ (haarMeasure d) :=
      (Measurable.ite (P.continuous.measurable (measurableSet_singleton 0)) measurable_const
        ((Complex.continuous_ofReal.measurable.comp
          (P.continuous.measurable.norm.pow_const (p - 2))).mul
          (Complex.continuous_conj.comp P.continuous).measurable)).aestronglyMeasurable
    have hψ_norm (x : UnitAddTorus d) : ‖ψ x‖ = ‖P x‖ ^ (p - 1) := by
      by_cases hx : P x = 0
      · simp [ψ, hx, Real.zero_rpow hpq.sub_one_pos.ne']
      · simp only [ψ, hx, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Complex.norm_conj]
        rw [show ‖P x‖ ^ (p - 2) * ‖P x‖ = ‖P x‖ ^ (p - 2) * ‖P x‖ ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add (norm_pos_iff.2 hx)]; ring_nf
    have hψ_memLp : MemLp ψ (ENNReal.ofReal q) (haarMeasure d) :=
      MemLp.of_bound hψ_meas (‖P‖ ^ (p - 1)) (ae_of_all _ fun x ↦ by
        rw [hψ_norm]
        exact Real.rpow_le_rpow (norm_nonneg _) (P.norm_coe_le_norm x) hpq.sub_one_pos.le)
    have hψ_pow_q (x : UnitAddTorus d) : ‖ψ x‖ ^ q = ‖P x‖ ^ p := by
      rw [hψ_norm, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
    have hPψ (x : UnitAddTorus d) : P x * ψ x = ((‖P x‖ ^ p : ℝ) : ℂ) := by
      by_cases hx : P x = 0
      · simp [ψ, hx, Real.zero_rpow hp0.ne']
      · calc P x * ψ x = ((‖P x‖ ^ (p - 2) : ℝ) : ℂ) * (P x * starRingEnd ℂ (P x)) := by
              simp only [ψ, hx, ↓reduceIte]; ring
          _ = ((‖P x‖ ^ (p - 2) * ‖P x‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]; norm_cast
          _ = ((‖P x‖ ^ p : ℝ) : ℂ) := by rw [← Real.rpow_add (norm_pos_iff.2 hx)]; ring_nf
    have hint_f (g : C(UnitAddTorus d, ℂ)) : Integrable (fun x ↦ g x * ψ x) (haarMeasure d) :=
      (MemLp.of_bound (g.continuous.aestronglyMeasurable.mul hψ_meas) (‖g‖ * ‖P‖ ^ (p - 1))
        (ae_of_all _ fun x ↦ by
          change ‖g x * ψ x‖ ≤ ‖g‖ * ‖P‖ ^ (p - 1); rw [norm_mul, hψ_norm]
          exact mul_le_mul (g.norm_coe_le_norm x) (Real.rpow_le_rpow (norm_nonneg _)
            (P.norm_coe_le_norm x) hpq.sub_one_pos.le) (Real.rpow_nonneg (norm_nonneg _) _)
            (norm_nonneg _))).integrable le_top
    let cH : (d → ℤ) → ℂ := fun ξ ↦
      (ε ξ : ℂ) * a ξ * ∫ x : UnitAddTorus d, mFourier ξ x * ψ x ∂haarMeasure d
    let H := trigPolyMap F cH
    have hH_norm : ‖H‖ ≤ torusLpNorm p Pε * Ip ^ (1 / q) := by
      refine ContinuousMap.norm_le _
        (mul_nonneg (torusLpNorm_nonneg _ _) (Real.rpow_nonneg hIp_nonneg _)) |>.2 fun y ↦ ?_
      have hH_apply : H y = ∫ x : UnitAddTorus d, Pε (x + y) * ψ x ∂haarMeasure d := by
        have hexp : (fun x : UnitAddTorus d ↦ Pε (x + y) * ψ x) =
            fun x ↦ ∑ ξ ∈ F, ((ε ξ : ℂ) * a ξ * mFourier ξ y) * (mFourier ξ x * ψ x) := by
          ext x; simp only [Pε, trigPolyMap_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun ξ _ ↦ by rw [mFourier_add_apply]; ring
        rw [hexp, integral_finsetSum _ fun ξ _ ↦ (hint_f (mFourier ξ)).const_mul _]
        simp only [H, trigPolyMap_apply, cH, integral_const_mul]
        exact Finset.sum_congr rfl fun ξ _ ↦ by ring
      have htrans := integral_add_right_eq_self (μ := haarMeasure d) (fun x ↦ ‖Pε x‖ ^ p) y
      have hmem :
          MemLp (fun x : UnitAddTorus d ↦ Pε (x + y)) (ENNReal.ofReal p) (haarMeasure d) :=
        MemLp.of_bound
          (Pε.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
          ‖Pε‖ (ae_of_all _ fun x ↦ Pε.norm_coe_le_norm (x + y))
      calc ‖H y‖ = ‖∫ x : UnitAddTorus d, Pε (x + y) * ψ x ∂haarMeasure d‖ := by rw [hH_apply]
        _ ≤ ∫ x : UnitAddTorus d, ‖Pε (x + y)‖ * ‖ψ x‖ ∂haarMeasure d :=
            (norm_integral_le_integral_norm _).trans_eq (by simp_rw [norm_mul])
        _ ≤ (∫ x : UnitAddTorus d, ‖Pε (x + y)‖ ^ p ∂haarMeasure d) ^ (1 / p) *
              (∫ x : UnitAddTorus d, ‖ψ x‖ ^ q ∂haarMeasure d) ^ (1 / q) :=
            integral_mul_norm_le_Lp_mul_Lq hpq hmem hψ_memLp
        _ = torusLpNorm p Pε * Ip ^ (1 / q) := by simp_rw [htrans, hψ_pow_q, torusLpNorm_def, Ip]
    have hIp_eq : ((Ip : ℝ) : ℂ) =
        ∑ ξ ∈ F, a ξ * ∫ x : UnitAddTorus d, mFourier ξ x * ψ x ∂haarMeasure d := by
      have hint_Pψ : (fun x : UnitAddTorus d ↦ P x * ψ x) =
          fun x ↦ ∑ ξ ∈ F, a ξ * (mFourier ξ x * ψ x) := by
        ext x; simp only [P, trigPolyMap_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ξ _ ↦ by ring
      rw [← integral_complex_ofReal]; simp_rw [← hPψ]
      rw [hint_Pψ, integral_finsetSum _ fun ξ _ ↦ (hint_f (mFourier ξ)).const_mul _]
      simp_rw [integral_const_mul]
    have hIp_le : Ip ≤ C * ‖H‖ := by
      have hcoeff : ∑ ξ ∈ F, ‖a ξ * ∫ x : UnitAddTorus d, mFourier ξ x * ψ x ∂haarMeasure d‖ =
          ∑ ξ ∈ F, ‖cH ξ‖ := Finset.sum_congr rfl fun ξ hξ ↦ by
        have hε_norm : ‖(ε ξ : ℂ)‖ = 1 := by
          rw [Complex.norm_intCast, ← Int.cast_abs, hε ξ hξ, Int.cast_one]
        simp only [cH, mul_assoc, norm_mul, hε_norm, one_mul]
      calc Ip = ‖((Ip : ℝ) : ℂ)‖ :=
            (Real.norm_of_nonneg hIp_nonneg).symm.trans (Complex.norm_real Ip).symm
        _ = ‖∑ ξ ∈ F, a ξ * ∫ x : UnitAddTorus d, mFourier ξ x * ψ x ∂haarMeasure d‖ := by
            rw [hIp_eq]
        _ ≤ ∑ ξ ∈ F, ‖a ξ * ∫ x : UnitAddTorus d, mFourier ξ x * ψ x ∂haarMeasure d‖ :=
            norm_sum_le _ _
        _ = ∑ ξ ∈ F, ‖cH ξ‖ := hcoeff
        _ ≤ C * ‖H‖ := hS F hF cH
    have hprod_le : Ip ^ (1 / p) * Ip ^ (1 / q) ≤ (C * torusLpNorm p Pε) * Ip ^ (1 / q) := calc
      Ip ^ (1 / p) * Ip ^ (1 / q) = Ip := by
          rw [← Real.rpow_add hIpos, show (1 / p + 1 / q : ℝ) = 1 from by
            simpa [one_div] using hpq.inv_add_inv_eq_one, Real.rpow_one]
      _ ≤ C * ‖H‖ := hIp_le
      _ ≤ (C * torusLpNorm p Pε) * Ip ^ (1 / q) :=
          (mul_le_mul_of_nonneg_left hH_norm hC).trans_eq (by ring)
    exact le_of_mul_le_mul_right hprod_le (Real.rpow_pos_of_pos hIpos _)

private lemma nat_factorial_le_pow (n : ℕ) : Nat.factorial n ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private lemma sum_pow_le_pow_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    a ^ m + b ^ m ≤ (a + b) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    calc a ^ (k + 1) + b ^ (k + 1) = a * a ^ k + b * b ^ k := by ring
      _ ≤ (a + b) * (a ^ k + b ^ k) := by nlinarith [pow_nonneg ha k, pow_nonneg hb k]
      _ ≤ (a + b) * (a + b) ^ k := mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
      _ = (a + b) ^ (k + 1) := by ring

private lemma rademacher_real_moment_bound {α : Type*} [Fintype α] [DecidableEq α] (u : α → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    ((2 : ℝ) ^ Fintype.card α)⁻¹ *
        ∑ ε : α → Bool, (∑ ξ : α, (if ε ξ then (1 : ℝ) else -1) * u ξ) ^ (2 * m) ≤
      2 * (2 * (m : ℝ) * Real.exp 1) ^ m * (∑ ξ : α, u ξ ^ 2) ^ m := by
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let S : (α → Bool) → ℝ := fun ε ↦ ∑ ξ : α, sgn (ε ξ) * u ξ
  let Su : ℝ := ∑ ξ : α, u ξ ^ 2
  have hSu_nonneg : 0 ≤ Su := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hSu_nonneg with hSu0 | hSu_pos
  · have hu0 : ∀ ξ : α, u ξ = 0 := fun ξ ↦ sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hSu0.symm ξ (Finset.mem_univ ξ))
    have hS0 : ∀ ε, S ε = 0 := fun ε ↦ Finset.sum_eq_zero fun ξ _ ↦ by simp [hu0 ξ]
    change ((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, (S ε) ^ (2 * m) ≤
      2 * (2 * (m : ℝ) * Real.exp 1) ^ m * Su ^ m
    simp_rw [hS0, zero_pow (by omega : 2 * m ≠ 0), Finset.sum_const_zero, mul_zero]; positivity
  · let t : ℝ := Real.sqrt (2 * (m : ℝ)) / Real.sqrt Su
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hSu_pos)
    have hprod_id : ∑ ε : α → Bool, Real.exp (t * S ε) =
        ((2 : ℝ) ^ Fintype.card α) * ∏ ξ : α, Real.cosh (t * u ξ) := by
      simp_rw [show ∀ ε, Real.exp (t * S ε) = ∏ ξ : α, Real.exp (t * (sgn (ε ξ) * u ξ)) from
        fun ε ↦ by simp only [S, Finset.mul_sum, Real.exp_sum],
        ← Fintype.prod_sum (fun ξ b ↦ Real.exp (t * (sgn b * u ξ)))]
      have hfac (ξ : α) : ∑ b : Bool, Real.exp (t * (sgn b * u ξ)) = 2 * Real.cosh (t * u ξ) := by
        rw [Fintype.sum_bool, Real.cosh_eq]
        have h1 : sgn true = 1 := rfl; have h2 : sgn false = -1 := rfl
        rw [h1, h2, one_mul, neg_one_mul, mul_neg]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hcosh_symm : ∑ ε : α → Bool, Real.cosh (t * S ε) = ∑ ε : α → Bool, Real.exp (t * S ε) := by
      let eflip : (α → Bool) ≃ (α → Bool) :=
        ⟨fun ε ξ ↦ !(ε ξ), fun ε ξ ↦ !(ε ξ), fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
      have hneg_sum :
          ∑ ε : α → Bool, Real.exp (-(t * S ε)) = ∑ ε : α → Bool, Real.exp (t * S ε) :=
        Fintype.sum_equiv eflip _ _ fun ε ↦ by
          have hSflip : S (eflip ε) = -S ε := by
            simp only [S, eflip, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun ξ _ ↦ by cases hε : ε ξ <;> simp [sgn, hε]
          rw [hSflip, mul_neg]
      simp_rw [Real.cosh_eq, ← Finset.sum_div, Finset.sum_add_distrib, hneg_sum]; ring
    have ht2 : t ^ 2 = 2 * (m : ℝ) / Su := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hSu_pos.le]
    have hmoment : t ^ (2 * m) / ((2 * m).factorial : ℝ) *
        (((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, S ε ^ (2 * m)) ≤
        2 * Real.exp (t ^ 2 * Su / 2) := calc
      t ^ (2 * m) / ((2 * m).factorial : ℝ) *
          (((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, S ε ^ (2 * m))
          = ((2 : ℝ) ^ Fintype.card α)⁻¹ *
            ∑ ε : α → Bool, |t * S ε| ^ (2 * m) / ((2 * m).factorial : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ε _ ↦ by
            rw [pow_mul |t * S ε|, sq_abs, ← pow_mul, mul_pow]; ring
      _ ≤ ((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, Real.exp |t * S ε| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦
            Real.pow_div_factorial_le_exp |t * S ε| (abs_nonneg _) (2 * m)) (by positivity)
      _ ≤ ((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, 2 * Real.cosh (t * S ε) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
          rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
          rcases le_total 0 (t * S ε) with h | h
          · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(t * S ε))]
          · rw [abs_of_nonpos h]; linarith [Real.exp_pos (t * S ε)]
      _ = 2 * (((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, Real.exp (t * S ε)) := by
          rw [← Finset.mul_sum, hcosh_symm]; ring
      _ = 2 * ∏ ξ : α, Real.cosh (t * u ξ) := by rw [hprod_id, inv_mul_cancel_left₀ (by positivity)]
      _ ≤ 2 * ∏ ξ : α, Real.exp ((t * u ξ) ^ 2 / 2) := by
          gcongr with ξ; exact Real.cosh_le_exp_half_sq _
      _ = 2 * Real.exp (t ^ 2 * Su / 2) := by
          congr 1; rw [← Real.exp_sum]; congr 1
          simp_rw [mul_pow, ← Finset.sum_div, ← Finset.mul_sum, Su]
    have hexp_m : Real.exp (t ^ 2 * Su / 2) = (Real.exp 1) ^ m := by
      rw [ht2, div_mul_cancel₀ _ hSu_pos.ne', mul_div_cancel_left₀ _ two_ne_zero,
        ← mul_one (m : ℝ), Real.exp_nat_mul]
    have hfac_le : ((2 * m).factorial : ℝ) / (2 * (m : ℝ)) ^ m ≤ (2 * (m : ℝ)) ^ m := by
      rw [div_le_iff₀ (by positivity), ← pow_add, show m + m = 2 * m by omega]
      exact_mod_cast nat_factorial_le_pow (2 * m)
    calc ((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, S ε ^ (2 * m)
        = (((2 * m).factorial : ℝ) / t ^ (2 * m)) * (t ^ (2 * m) / ((2 * m).factorial : ℝ) *
            (((2 : ℝ) ^ Fintype.card α)⁻¹ * ∑ ε : α → Bool, S ε ^ (2 * m))) := by field_simp
      _ ≤ (((2 * m).factorial : ℝ) / t ^ (2 * m)) * (2 * Real.exp (t ^ 2 * Su / 2)) :=
          mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ = 2 * (Real.exp 1) ^ m * (((2 * m).factorial : ℝ) / (2 * (m : ℝ)) ^ m) * Su ^ m := by
          rw [hexp_m, pow_mul, ht2, div_pow]; field_simp
      _ ≤ 2 * (Real.exp 1) ^ m * (2 * (m : ℝ)) ^ m * Su ^ m := by gcongr
      _ = 2 * (2 * (m : ℝ) * Real.exp 1) ^ m * Su ^ m := by rw [mul_pow]; ring

private lemma rademacher_pointwise_moment_bound (F : Finset (d → ℤ)) (a : (d → ℤ) → ℂ)
    {m : ℕ} (hm : 1 ≤ m) (x : UnitAddTorus d) :
    ((2 : ℝ) ^ F.card)⁻¹ * ∑ ε : ↥F → Bool, ‖trigPolyMap F (fun ξ ↦
        ((if h : ξ ∈ F then (if ε ⟨ξ, h⟩ then (1 : ℤ) else -1) else 1 : ℤ) : ℂ) * a ξ) x‖ ^
        (2 * m) ≤
      2 * (2 * Real.exp 1 * (2 * (m : ℝ))) ^ m * (torusLpNorm 2 (trigPolyMap F a)) ^ (2 * m) := by
  classical
  let P_bool : (↥F → Bool) → C(UnitAddTorus d, ℂ) := fun ε ↦ trigPolyMap F (fun ξ ↦
    ((if h : ξ ∈ F then (if ε ⟨ξ, h⟩ then (1 : ℤ) else -1) else 1 : ℤ) : ℂ) * a ξ)
  let w : ↥F → ℂ := fun ξ ↦ a ξ.1 * mFourier ξ.1 x
  let u : ↥F → ℝ := fun ξ ↦ (w ξ).re; let v : ↥F → ℝ := fun ξ ↦ (w ξ).im
  have hre (ε : ↥F → Bool) : (P_bool ε x).re = ∑ ξ : ↥F, (if ε ξ then (1 : ℝ) else -1) * u ξ := by
    simp only [P_bool, trigPolyMap_apply, Complex.re_sum, ← Finset.sum_attach (s := F)]
    exact Finset.sum_congr rfl fun ξ _ ↦ by simp only [ξ.2, ↓reduceDIte, w, u]; cases ε ξ <;> simp
  have him (ε : ↥F → Bool) : (P_bool ε x).im = ∑ ξ : ↥F, (if ε ξ then (1 : ℝ) else -1) * v ξ := by
    simp only [P_bool, trigPolyMap_apply, Complex.im_sum, ← Finset.sum_attach (s := F)]
    exact Finset.sum_congr rfl fun ξ _ ↦ by simp only [ξ.2, ↓reduceDIte, w, v]; cases ε ξ <;> simp
  have hnorm_le (ε : ↥F → Bool) : ‖P_bool ε x‖ ^ (2 * m) ≤
      2 ^ m * ((P_bool ε x).re ^ (2 * m) + (P_bool ε x).im ^ (2 * m)) := by
    have hmax : ‖P_bool ε x‖ ^ 2 ≤ 2 * max ((P_bool ε x).re ^ 2) ((P_bool ε x).im ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
      linarith [le_max_left ((P_bool ε x).re ^ 2) ((P_bool ε x).im ^ 2),
        le_max_right ((P_bool ε x).re ^ 2) ((P_bool ε x).im ^ 2)]
    have hpow_max : (max ((P_bool ε x).re ^ 2) ((P_bool ε x).im ^ 2)) ^ m ≤
        (P_bool ε x).re ^ (2 * m) + (P_bool ε x).im ^ (2 * m) := by
      rcases le_total ((P_bool ε x).re ^ 2) ((P_bool ε x).im ^ 2) with h | h
      · rw [max_eq_right h, ← pow_mul, mul_comm 2 m]
        exact le_add_of_nonneg_left (by rw [pow_mul]; exact sq_nonneg _)
      · rw [max_eq_left h, ← pow_mul, mul_comm 2 m]
        exact le_add_of_nonneg_right (by rw [pow_mul]; exact sq_nonneg _)
    calc ‖P_bool ε x‖ ^ (2 * m) = (‖P_bool ε x‖ ^ 2) ^ m := by rw [pow_mul]
      _ ≤ (2 * max ((P_bool ε x).re ^ 2) ((P_bool ε x).im ^ 2)) ^ m :=
          pow_le_pow_left₀ (sq_nonneg _) hmax m
      _ = 2 ^ m * (max ((P_bool ε x).re ^ 2) ((P_bool ε x).im ^ 2)) ^ m := by rw [mul_pow]
      _ ≤ 2 ^ m * ((P_bool ε x).re ^ (2 * m) + (P_bool ε x).im ^ (2 * m)) := by gcongr
  have hSuv :
      (∑ ξ : ↥F, u ξ ^ 2) + (∑ ξ : ↥F, v ξ ^ 2) = (torusLpNorm 2 (trigPolyMap F a)) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∑ ξ : ↥F, (u ξ ^ 2 + v ξ ^ 2) = ∑ ξ ∈ F, ‖a ξ‖ ^ 2 := by
      rw [← Finset.sum_attach (s := F)]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have hsq : u ξ ^ 2 + v ξ ^ 2 = ‖w ξ‖ ^ 2 := by
        simp only [u, v, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq]; dsimp only [w]; rw [norm_mul, norm_mFourier_apply, mul_one]
    rw [hterm, torusLpNorm_two_trigPolyMap F a,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hr := rademacher_real_moment_bound u hm
  have hi := rademacher_real_moment_bound v hm
  simp_rw [← hre, Fintype.card_coe] at hr
  simp_rw [← him, Fintype.card_coe] at hi
  calc ((2 : ℝ) ^ F.card)⁻¹ * ∑ ε : ↥F → Bool, ‖P_bool ε x‖ ^ (2 * m)
      ≤ ((2 : ℝ) ^ F.card)⁻¹ *
          ∑ ε : ↥F → Bool, 2 ^ m * ((P_bool ε x).re ^ (2 * m) + (P_bool ε x).im ^ (2 * m)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hnorm_le ε) (by positivity)
    _ = 2 ^ m * (((2 : ℝ) ^ F.card)⁻¹ * ∑ ε : ↥F → Bool, (P_bool ε x).re ^ (2 * m) +
          ((2 : ℝ) ^ F.card)⁻¹ * ∑ ε : ↥F → Bool, (P_bool ε x).im ^ (2 * m)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ 2 ^ m * (2 * (2 * (m : ℝ) * Real.exp 1) ^ m *
          ((∑ ξ : ↥F, u ξ ^ 2) ^ m + (∑ ξ : ↥F, v ξ ^ 2) ^ m)) :=
        mul_le_mul_of_nonneg_left ((add_le_add hr hi).trans_eq (by ring)) (by positivity)
    _ ≤ 2 ^ m * (2 * (2 * (m : ℝ) * Real.exp 1) ^ m *
          ((∑ ξ : ↥F, u ξ ^ 2) + (∑ ξ : ↥F, v ξ ^ 2)) ^ m) := by
        gcongr; exact sum_pow_le_pow_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hm
    _ = 2 * (2 * Real.exp 1 * (2 * (m : ℝ))) ^ m * (torusLpNorm 2 (trigPolyMap F a)) ^ (2 * m) := by
        rw [hSuv, ← pow_mul]
        simp only [mul_pow]; ring

/-- **Discrete Rademacher Khintchine bound** for even integer exponents `2 * m` (`1 ≤ m`):
there exists a sign choice `ε : (d → ℤ) → ℤ` with `|ε ξ| = 1` on `F` whose randomized polynomial
has $L^{2m}(\mathbb{T}^d)$ norm at most $2 \sqrt{2 e} \sqrt{2m}\,\|P\|_{L^2}$. -/
theorem exists_sign_torusLpNorm_two_mul_le (F : Finset (d → ℤ)) (a : (d → ℤ) → ℂ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ ε : (d → ℤ) → ℤ, (∀ ξ ∈ F, |ε ξ| = 1) ∧
      torusLpNorm (2 * m : ℝ) (trigPolyMap F (fun ξ ↦ (ε ξ : ℂ) * a ξ)) ≤
        2 * Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 * (m : ℝ)) *
          torusLpNorm 2 (trigPolyMap F a) := by
  classical
  let P := trigPolyMap F a
  let P_bool : (↥F → Bool) → C(UnitAddTorus d, ℂ) := fun ε ↦ trigPolyMap F (fun ξ ↦
    ((if h : ξ ∈ F then (if ε ⟨ξ, h⟩ then (1 : ℤ) else -1) else 1 : ℤ) : ℂ) * a ξ)
  have hint_sum :
      (∑ ε : ↥F → Bool, ∫ x : UnitAddTorus d, ‖P_bool ε x‖ ^ (2 * m) ∂haarMeasure d) =
        ∫ x : UnitAddTorus d, ∑ ε : ↥F → Bool, ‖P_bool ε x‖ ^ (2 * m) ∂haarMeasure d :=
    (integral_finsetSum (Finset.univ : Finset (↥F → Bool)) fun ε _ ↦
      ((P_bool ε).continuous.norm.pow (2 * m)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).symm
  have hint_avg : ((2 : ℝ) ^ F.card)⁻¹ *
      ∑ ε : ↥F → Bool, ∫ x : UnitAddTorus d, ‖P_bool ε x‖ ^ (2 * m) ∂haarMeasure d ≤
      2 * (2 * Real.exp 1 * (2 * (m : ℝ))) ^ m * (torusLpNorm 2 P) ^ (2 * m) := by
    rw [hint_sum, ← integral_const_mul]
    calc ∫ x : UnitAddTorus d, ((2 : ℝ) ^ F.card)⁻¹ *
            ∑ ε : ↥F → Bool, ‖P_bool ε x‖ ^ (2 * m) ∂haarMeasure d
        ≤ ∫ _x : UnitAddTorus d,
            2 * (2 * Real.exp 1 * (2 * (m : ℝ))) ^ m * (torusLpNorm 2 P) ^ (2 * m)
            ∂haarMeasure d :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (integrable_const _)
            (ae_of_all _ (rademacher_pointwise_moment_bound F a hm))
      _ = 2 * (2 * Real.exp 1 * (2 * (m : ℝ))) ^ m * (torusLpNorm 2 P) ^ (2 * m) := by simp
  obtain ⟨ε₀, _, hε₀⟩ : ∃ ε ∈ (Finset.univ : Finset (↥F → Bool)),
      ∫ x : UnitAddTorus d, ‖P_bool ε x‖ ^ (2 * m) ∂haarMeasure d ≤
        2 * (2 * Real.exp 1 * (2 * (m : ℝ))) ^ m * (torusLpNorm 2 P) ^ (2 * m) := by
    by_contra hnone; push Not at hnone
    have hgt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ε hε ↦ hnone ε hε
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_bool, nsmul_eq_mul] at hgt; push_cast at hgt
    have hgt' := (lt_inv_mul_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ F.card)).2 hgt; linarith
  refine ⟨fun ξ ↦ if h : ξ ∈ F then (if ε₀ ⟨ξ, h⟩ then 1 else -1) else 1, fun ξ hξ ↦ ?_, ?_⟩
  · simp only [hξ, ↓reduceDIte]; cases ε₀ ⟨ξ, hξ⟩ <;> simp
  · have hint_cast : ∫ x : UnitAddTorus d, ‖P_bool ε₀ x‖ ^ (2 * (m : ℝ)) ∂haarMeasure d =
        ∫ x : UnitAddTorus d, ‖P_bool ε₀ x‖ ^ (2 * m) ∂haarMeasure d :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; exact_mod_cast Real.rpow_natCast ‖P_bool ε₀ x‖ (2 * m))
    have h2pow : (2 : ℝ) ^ (1 / (2 * (m : ℝ))) ≤ 2 := by
      have hexp : 1 / (2 * (m : ℝ)) ≤ 1 := div_le_one_of_le₀ (by
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith) (by positivity)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    have hmid : ((2 * Real.exp 1 * (2 * (m : ℝ))) ^ m) ^ (1 / (2 * (m : ℝ))) =
        Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 * (m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 by field_simp,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
    have htail : ((torusLpNorm 2 P) ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) = torusLpNorm 2 P := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (torusLpNorm_nonneg _ _),
        show ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 1 by push_cast; field_simp, Real.rpow_one]
    rw [torusLpNorm_def, show (fun x : UnitAddTorus d ↦
        ‖trigPolyMap F (fun ξ ↦
          ((if h : ξ ∈ F then (if ε₀ ⟨ξ, h⟩ then (1 : ℤ) else -1) else 1 : ℤ) : ℂ) * a ξ) x‖ ^
        (2 * (m : ℝ))) = fun x ↦ ‖P_bool ε₀ x‖ ^ (2 * (m : ℝ)) from rfl, hint_cast]
    calc (∫ x : UnitAddTorus d, ‖P_bool ε₀ x‖ ^ (2 * m) ∂haarMeasure d) ^ (1 / (2 * (m : ℝ)))
        ≤ (2 * (2 * Real.exp 1 * (2 * (m : ℝ))) ^ m * (torusLpNorm 2 P) ^ (2 * m)) ^
            (1 / (2 * (m : ℝ))) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
            hε₀ (by positivity)
      _ = (2 : ℝ) ^ (1 / (2 * (m : ℝ))) *
            (((2 * Real.exp 1 * (2 * (m : ℝ))) ^ m) ^ (1 / (2 * (m : ℝ)))) *
            (((torusLpNorm 2 P) ^ (2 * m)) ^ (1 / (2 * (m : ℝ)))) := by
          rw [Real.mul_rpow (mul_nonneg zero_le_two (pow_nonneg (by positivity) _))
            (pow_nonneg (torusLpNorm_nonneg _ _) _),
            Real.mul_rpow zero_le_two (pow_nonneg (by positivity) _)]
      _ ≤ 2 * Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 * (m : ℝ)) * torusLpNorm 2 P := by
          rw [hmid, htail, mul_assoc (2 : ℝ) (Real.sqrt (2 * Real.exp 1))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2pow
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
            (torusLpNorm_nonneg _ _)

/-- **Rudin's theorem (1960)**, quantitative form: if `S` is a Sidon set with constant `C ≥ 0`,
then `S` has subgaussian $\Lambda(p)$ growth with constant `rudinSubgaussianConst * C`. -/
theorem IsSidonSetWith.hasSubgaussianLambdaWith {S : Set (d → ℤ)} {C : ℝ}
    (hC : 0 ≤ C) (hS : IsSidonSetWith S C) :
    HasSubgaussianLambdaWith S (rudinSubgaussianConst * C) := by
  intro p hp F hF c
  let m : ℕ := Nat.floor (p / 2) + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hp_pos : 0 < p := zero_lt_two.trans hp
  have hp_lt_2m : p < 2 * (m : ℝ) := by
    have h := Nat.lt_floor_add_one (p / 2); push_cast [m]; linarith
  have h2m_le_2p : 2 * (m : ℝ) ≤ 2 * p := by
    have hfl : (Nat.floor (p / 2) : ℝ) ≤ p / 2 := Nat.floor_le (by positivity)
    push_cast [m]; linarith
  obtain ⟨ε, hε, hkhint⟩ := exists_sign_torusLpNorm_two_mul_le F c hm
  have h1_lt_2m : (1 : ℝ) < 2 * (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; linarith
  have hrad := hS.torusLpNorm_le_rademacher hC h1_lt_2m hF c hε
  have hl2_nonneg : 0 ≤ torusLpNorm 2 (trigPolyMap F c) := torusLpNorm_nonneg _ _
  calc torusLpNorm p (trigPolyMap F c) ≤ torusLpNorm (2 * (m : ℝ)) (trigPolyMap F c) :=
        torusLpNorm_le_of_le hp_pos hp_lt_2m.le _
    _ ≤ C * torusLpNorm (2 * (m : ℝ)) (trigPolyMap F (fun ξ ↦ (ε ξ : ℂ) * c ξ)) := hrad
    _ ≤ C * (2 * Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 * (m : ℝ)) *
          torusLpNorm 2 (trigPolyMap F c)) := mul_le_mul_of_nonneg_left hkhint hC
    _ ≤ C * (2 * Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 * p) *
          torusLpNorm 2 (trigPolyMap F c)) := by gcongr
    _ = rudinSubgaussianConst * C * Real.sqrt p * torusLpNorm 2 (trigPolyMap F c) := by
        have hsqrt : Real.sqrt (2 * Real.exp 1) * Real.sqrt (2 * p) =
            2 * Real.sqrt (Real.exp 1) * Real.sqrt p := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
          calc Real.sqrt 2 * Real.sqrt (Real.exp 1) * (Real.sqrt 2 * Real.sqrt p)
              = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (Real.exp 1) * Real.sqrt p := by ring
            _ = 2 * Real.sqrt (Real.exp 1) * Real.sqrt p := by rw [Real.mul_self_sqrt zero_le_two]
        rw [rudinSubgaussianConst, mul_assoc (2 : ℝ) (Real.sqrt (2 * Real.exp 1)), hsqrt]; ring

/-- **Rudin's theorem (1960)**: every Sidon set in `d → ℤ` satisfies the subgaussian $\Lambda(p)$
estimate. -/
theorem IsSidonSet.hasSubgaussianLambda {S : Set (d → ℤ)} (hS : IsSidonSet S) :
    HasSubgaussianLambda S :=
  let ⟨C, hC0, hC⟩ := hS
  ⟨rudinSubgaussianConst * C, mul_nonneg rudinSubgaussianConst_pos.le hC0,
    hC.hasSubgaussianLambdaWith hC0⟩

/-- Every finite subset of `d → ℤ` satisfies the subgaussian $\Lambda(p)$ estimate. -/
theorem _root_.Set.Finite.hasSubgaussianLambda {S : Set (d → ℤ)} (hS : S.Finite) :
    HasSubgaussianLambda S := hS.isSidonSet.hasSubgaussianLambda

/-- On a finite subset of `d → ℤ`, `IsSidonSet` and `HasSubgaussianLambda` are unconditionally
equivalent under standard Lean axioms. -/
theorem _root_.Set.Finite.isSidonSet_iff_hasSubgaussianLambda {S : Set (d → ℤ)} (hS : S.Finite) :
    IsSidonSet S ↔ HasSubgaussianLambda S :=
  ⟨fun _ ↦ hS.hasSubgaussianLambda, fun _ ↦ hS.isSidonSet⟩

end Rudin

/-! ### 2. Dissociate sets, Riesz products, and canonical witnesses -/

section DissociateSets

/-- A subset `S ⊆ (d → ℤ)` is **dissociate** if the only relation
$\sum_{\xi \in F} \varepsilon_\xi \xi = 0$ with $F \subseteq S$ finite and
$\varepsilon_\xi \in \{-2, -1, 0, 1, 2\}$ is the trivial one $\varepsilon_\xi = 0$. -/
def IsDissociateSet {d : Type*} (S : Set (d → ℤ)) : Prop :=
  ∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S → ∀ ε : (d → ℤ) → ℤ,
    (∀ ξ ∈ F, ε ξ ∈ ({-2, -1, 0, 1, 2} : Set ℤ)) → (∑ ξ ∈ F, ε ξ • ξ) = 0 → ∀ ξ ∈ F, ε ξ = 0

/-- Definitional unfolding of `UnitAddTorus.IsDissociateSet`. -/
theorem isDissociateSet_def {d : Type*} (S : Set (d → ℤ)) :
    IsDissociateSet S = (∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S →
      ∀ ε : (d → ℤ) → ℤ, (∀ ξ ∈ F, ε ξ ∈ ({-2, -1, 0, 1, 2} : Set ℤ)) →
        (∑ ξ ∈ F, ε ξ • ξ) = 0 → ∀ ξ ∈ F, ε ξ = 0) := rfl

/-- Characterization of `UnitAddTorus.IsDissociateSet`. -/
@[simp, grind =]
theorem isDissociateSet_iff {d : Type*} {S : Set (d → ℤ)} :
    IsDissociateSet S ↔ ∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S →
      ∀ ε : (d → ℤ) → ℤ, (∀ ξ ∈ F, ε ξ ∈ ({-2, -1, 0, 1, 2} : Set ℤ)) →
        (∑ ξ ∈ F, ε ξ • ξ) = 0 → ∀ ξ ∈ F, ε ξ = 0 := Iff.rfl

/-- Subset monotonicity for `UnitAddTorus.IsDissociateSet`. -/
theorem IsDissociateSet.mono_subset {d : Type*} {S₁ S₂ : Set (d → ℤ)}
    (h : IsDissociateSet S₂) (hsub : S₁ ⊆ S₂) : IsDissociateSet S₁ :=
  fun F hF ↦ h F (hF.trans hsub)

/-- A dissociate subset of `d → ℤ` cannot contain `0`. -/
theorem IsDissociateSet.zero_notMem {d : Type*} {S : Set (d → ℤ)} (hS : IsDissociateSet S) :
    (0 : d → ℤ) ∉ S := by
  intro h0
  have h := hS {0} (by simpa using h0) (fun _ ↦ 1) (fun _ _ ↦ by simp) (by simp) 0
    (Finset.mem_singleton_self 0)
  norm_num at h

private lemma mFourier_sum {d : Type*} [Fintype d] {ι : Type*} (s : Finset ι)
    (f : ι → d → ℤ) (x : UnitAddTorus d) :
    mFourier (∑ i ∈ s, f i) x = ∏ i ∈ s, mFourier (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, mFourier_add, Finset.prod_insert ha, ih]

private lemma rieszProduct_int {d : Type*} [Fintype d] {S : Set (d → ℤ)} (hS : IsDissociateSet S)
    {F : Finset (d → ℤ)} (hF : (F : Set (d → ℤ)) ⊆ S) (v : (d → ℤ) → ℂ) :
    let sgn3 : Fin 3 → ℤ := fun j ↦ if j = 0 then -1 else if j = 1 then 0 else 1
    let α : (d → ℤ) → Fin 3 → ℂ := fun ξ j ↦
      if j = 0 then (1 / 2 : ℂ) * starRingEnd ℂ (v ξ) else if j = 1 then 1 else (1 / 2 : ℂ) * v ξ
    let R : UnitAddTorus d → ℂ := fun x ↦ ∏ ξ ∈ F, ∑ j : Fin 3, α ξ j * mFourier (sgn3 j • ξ) x
    (∫ x : UnitAddTorus d, R x ∂haarMeasure d = 1) ∧
    (∀ η ∈ F, ∫ x : UnitAddTorus d, mFourier η x * R x ∂haarMeasure d =
      (1 / 2 : ℂ) * starRingEnd ℂ (v η)) := by
  classical
  intro sgn3 α R
  have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hR_expand (x : UnitAddTorus d) : R x = ∑ ε : ↥F → Fin 3,
      (∏ ξ : ↥F, α ξ.1 (ε ξ)) * mFourier (∑ ξ : ↥F, sgn3 (ε ξ) • ξ.1) x := by
    have ha : R x = ∏ ξ : ↥F, ∑ j : Fin 3, α ξ.1 j * mFourier (sgn3 j • ξ.1) x := by
      dsimp only [R]
      rw [← Finset.prod_coe_sort F (fun ξ ↦ ∑ j : Fin 3, α ξ j * mFourier (sgn3 j • ξ) x)]
    rw [ha, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun ε _ ↦ by rw [Finset.prod_mul_distrib, mFourier_sum]
  have hint_mF (c0 : ℂ) (ξ0 : d → ℤ) :
      Integrable (fun x : UnitAddTorus d ↦ c0 * mFourier ξ0 x) (haarMeasure d) :=
    (continuous_const.mul (mFourier ξ0).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ x : UnitAddTorus d, R x ∂haarMeasure d = 1 := by
    simp_rw [hR_expand]
    rw [integral_finsetSum (Finset.univ : Finset (↥F → Fin 3))
      fun ε _ ↦ hint_mF (∏ ξ : ↥F, α ξ.1 (ε ξ)) (∑ ξ : ↥F, sgn3 (ε ξ) • ξ.1)]
    simp_rw [integral_const_mul, integral_mFourier_eq_ite]
    have huniq (ε : ↥F → Fin 3) : (∑ ξ : ↥F, sgn3 (ε ξ) • ξ.1 = 0) ↔ ε = fun _ ↦ 1 := by
      refine ⟨fun hsum ↦ ?_, by rintro rfl; exact Finset.sum_eq_zero fun ξ _ ↦ by simp [sgn3]⟩
      let ε' : (d → ℤ) → ℤ := fun ξ ↦ if h : ξ ∈ F then sgn3 (ε ⟨ξ, h⟩) else 0
      have h0 := hS F hF ε' (fun ξ hξ ↦ by
        simp only [ε', hξ, ↓reduceDIte]; rcases hfin3 (ε ⟨ξ, hξ⟩) with h | h | h <;> simp [h, sgn3])
        (by rw [← Finset.sum_coe_sort F (fun ξ ↦ ε' ξ • ξ)]; simpa [ε'] using hsum)
      ext ⟨ξ, hξ⟩; have hξ0 := h0 ξ hξ; simp only [ε', hξ, ↓reduceDIte] at hξ0
      rcases hfin3 (ε ⟨ξ, hξ⟩) with h | h | h <;> simp_all [sgn3]
    rw [Finset.sum_eq_single (fun _ : ↥F ↦ (1 : Fin 3))]
    · rw [ite_eq_left ((huniq _).2 rfl), mul_one]; exact Finset.prod_eq_one fun ξ _ ↦ by simp [α]
    · intro ε _ hne; rw [ite_eq_right (fun h ↦ hne ((huniq ε).1 h)), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨h1, fun η hη ↦ ?_⟩
  have hmul_expand : (fun x : UnitAddTorus d ↦ mFourier η x * R x) = fun x ↦ ∑ ε : ↥F → Fin 3,
      (∏ ξ : ↥F, α ξ.1 (ε ξ)) * mFourier (η + ∑ ξ : ↥F, sgn3 (ε ξ) • ξ.1) x := by
    ext x; rw [hR_expand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ε _ ↦ by rw [mFourier_add]; ring
  rw [hmul_expand, integral_finsetSum (Finset.univ : Finset (↥F → Fin 3))
    fun ε _ ↦ hint_mF (∏ ξ : ↥F, α ξ.1 (ε ξ)) (η + ∑ ξ : ↥F, sgn3 (ε ξ) • ξ.1)]
  simp_rw [integral_const_mul, integral_mFourier_eq_ite]
  let ε₀ : ↥F → Fin 3 := fun ξ ↦ if ξ.1 = η then 0 else 1
  have huniq (ε : ↥F → Fin 3) : (η + ∑ ξ : ↥F, sgn3 (ε ξ) • ξ.1 = 0) ↔ ε = ε₀ := by
    refine ⟨fun hsum ↦ ?_, ?_⟩
    · let ε' : (d → ℤ) → ℤ := fun ξ ↦
        (if h : ξ ∈ F then sgn3 (ε ⟨ξ, h⟩) else 0) + (if ξ = η then 1 else 0)
      have hsum' : ∑ ξ ∈ F, ε' ξ • ξ = 0 := by
        have h1' : ∑ ξ ∈ F, (if h : ξ ∈ F then sgn3 (ε ⟨ξ, h⟩) else 0) • ξ =
            ∑ ξ : ↥F, sgn3 (ε ξ) • ξ.1 := by
          rw [← Finset.sum_coe_sort F]; exact Finset.sum_congr rfl fun ξ _ ↦ by simp [ξ.2]
        simp_rw [ε', add_smul, Finset.sum_add_distrib, h1', show ∑ ξ ∈ F,
          (if ξ = η then (1 : ℤ) else 0) • ξ = η by simp [hη], add_comm _ η]; exact hsum
      have h0 := hS F hF ε' (fun ξ hξ ↦ by
        simp only [ε', hξ, ↓reduceDIte]
        by_cases hxy : ξ = η
        · subst hxy; rcases hfin3 (ε ⟨ξ, hξ⟩) with h | h | h <;> simp [h, sgn3]
        · rcases hfin3 (ε ⟨ξ, hξ⟩) with h | h | h <;> simp [h, sgn3, hxy]) hsum'
      ext ⟨ξ, hξ⟩; have hξ0 := h0 ξ hξ; simp only [ε', hξ, ↓reduceDIte] at hξ0
      by_cases hxy : ξ = η
      · subst hxy; simp only [↓reduceIte] at hξ0
        rcases hfin3 (ε ⟨ξ, hξ⟩) with h | h | h <;> simp_all [ε₀, sgn3]
      · simp only [hxy, ↓reduceIte, add_zero] at hξ0
        rcases hfin3 (ε ⟨ξ, hξ⟩) with h | h | h <;> simp_all [ε₀, sgn3]
    · rintro rfl
      rw [show ∑ ξ : ↥F, sgn3 (ε₀ ξ) • ξ.1 = -η from by
        rw [Finset.sum_eq_single ⟨η, hη⟩]
        · simp [ε₀, sgn3]
        · intro ξ _ hne; have hne' : ξ.1 ≠ η := fun h ↦ hne (Subtype.ext h); simp [ε₀, hne', sgn3]
        · intro hm; exact (hm (Finset.mem_univ _)).elim, add_neg_cancel]
  rw [Finset.sum_eq_single ε₀]
  · have hprod : ∏ ξ : ↥F, α ξ.1 (ε₀ ξ) = α η 0 := by
      rw [Finset.prod_eq_single ⟨η, hη⟩]
      · simp [ε₀]
      · intro ξ _ hne; have hne' : ξ.1 ≠ η := fun h ↦ hne (Subtype.ext h); simp [ε₀, hne', α]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [ite_eq_left ((huniq ε₀).2 rfl), mul_one, hprod]; simp [α]
  · intro ε _ hne; rw [ite_eq_right (fun h ↦ hne ((huniq ε).1 h)), mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Riesz product theorem**: every dissociate set in `d → ℤ` is a Sidon set with constant `2`
(hence also with the classical constant `4`). -/
theorem IsDissociateSet.isSidonSetWith_two {d : Type*} [Fintype d] {S : Set (d → ℤ)}
    (hS : IsDissociateSet S) : IsSidonSetWith S 2 := by
  classical
  intro F hF c
  let v : (d → ℤ) → ℂ := fun ξ ↦ if c ξ = 0 then 1 else c ξ / (‖c ξ‖ : ℂ)
  have hv_norm (ξ : d → ℤ) : ‖v ξ‖ = 1 := by
    by_cases hc : c ξ = 0
    · simp [v, hc]
    · dsimp only [v]; rw [ite_eq_right hc, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hc)]
  have hv_mul (ξ : d → ℤ) : starRingEnd ℂ (v ξ) * c ξ = (‖c ξ‖ : ℂ) := by
    by_cases hc : c ξ = 0
    · simp [v, hc]
    · simp only [v, hc, ↓reduceIte, map_div₀, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
      push_cast; field_simp [norm_ne_zero_iff.2 hc]
  let sgn3 : Fin 3 → ℤ := fun j ↦ if j = 0 then -1 else if j = 1 then 0 else 1
  let α : (d → ℤ) → Fin 3 → ℂ := fun ξ j ↦
    if j = 0 then (1 / 2 : ℂ) * starRingEnd ℂ (v ξ) else if j = 1 then 1 else (1 / 2 : ℂ) * v ξ
  let R : UnitAddTorus d → ℂ := fun x ↦ ∏ ξ ∈ F, ∑ j : Fin 3, α ξ j * mFourier (sgn3 j • ξ) x
  obtain ⟨hR_int, hR_coeff⟩ := rieszProduct_int hS hF v
  have hR_real (x : UnitAddTorus d) : R x = ((∏ ξ ∈ F, (1 + (v ξ * mFourier ξ x).re) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun ξ _ ↦ ?_; rw [Fin.sum_univ_three]
    simp only [sgn3, α, Fin.isValue, ↓reduceIte, Fin.reduceEq, neg_smul, one_smul, zero_smul,
      mFourier_neg, mFourier_zero, ContinuousMap.one_apply, mul_one]
    rw [show ((1 + (v ξ * mFourier ξ x).re : ℝ) : ℂ) =
      1 + (v ξ * mFourier ξ x + starRingEnd ℂ (v ξ * mFourier ξ x)) / 2 from by
      rw [Complex.add_conj]; push_cast; ring, map_mul]; ring
  have hR_nonneg (x : UnitAddTorus d) : 0 ≤ ∏ ξ ∈ F, (1 + (v ξ * mFourier ξ x).re) :=
    Finset.prod_nonneg fun ξ _ ↦ by
      have hre_le : |(v ξ * mFourier ξ x).re| ≤ 1 := by
        calc |(v ξ * mFourier ξ x).re| ≤ ‖v ξ * mFourier ξ x‖ := Complex.abs_re_le_norm _
          _ = 1 := by rw [norm_mul, hv_norm, norm_mFourier_apply, mul_one]
      linarith [neg_abs_le (v ξ * mFourier ξ x).re]
  have hR_cont : Continuous R := continuous_finsetProd F fun ξ _ ↦
    continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (mFourier _).continuous
  have hint_prod : ((∑ ξ ∈ F, ‖c ξ‖ : ℝ) : ℂ) =
      2 * ∫ x : UnitAddTorus d, trigPolyMap F c x * R x ∂haarMeasure d := by
    have hsplit : (fun x : UnitAddTorus d ↦ trigPolyMap F c x * R x) =
        fun x ↦ ∑ ξ ∈ F, c ξ * (mFourier ξ x * R x) := by
      ext x; simp only [trigPolyMap_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ξ _ ↦ by ring
    have hint (ξ : d → ℤ) (_ : ξ ∈ F) :
        Integrable (fun x : UnitAddTorus d ↦ c ξ * (mFourier ξ x * R x)) (haarMeasure d) :=
      (continuous_const.mul ((mFourier ξ).continuous.mul hR_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsplit, integral_finsetSum F hint]
    simp_rw [integral_const_mul, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    rw [hR_coeff ξ hξ, ← mul_assoc, mul_comm (2 : ℂ) (c ξ), mul_assoc,
      show (2 : ℂ) * ((1 / 2 : ℂ) * starRingEnd ℂ (v ξ)) = starRingEnd ℂ (v ξ) by ring,
      mul_comm (c ξ), hv_mul]
  have hnorm_R_int : ∫ x : UnitAddTorus d, ‖R x‖ ∂haarMeasure d = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_one]
    have hfun : (fun x : UnitAddTorus d ↦ ((‖R x‖ : ℝ) : ℂ)) = R := by
      ext x; rw [hR_real, Complex.norm_real, Real.norm_of_nonneg (hR_nonneg x)]
    rw [hfun]; exact hR_int
  calc ∑ ξ ∈ F, ‖c ξ‖
      = ‖((∑ ξ ∈ F, ‖c ξ‖ : ℝ) : ℂ)‖ := (Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm.trans (Complex.norm_real _).symm
    _ = 2 * ‖∫ x : UnitAddTorus d, trigPolyMap F c x * R x ∂haarMeasure d‖ := by
          rw [hint_prod, norm_mul]; simp
    _ ≤ 2 * ∫ x : UnitAddTorus d, ‖trigPolyMap F c x * R x‖ ∂haarMeasure d :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) zero_le_two
    _ ≤ 2 * ∫ x : UnitAddTorus d, ‖trigPolyMap F c‖ * ‖R x‖ ∂haarMeasure d :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((continuous_const.mul hR_cont.norm).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun x ↦ by
            dsimp only; rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              ((trigPolyMap F c).norm_coe_le_norm x) (norm_nonneg _)))
          zero_le_two
    _ = 2 * ‖trigPolyMap F c‖ := by rw [integral_const_mul, hnorm_R_int, mul_one]

/-- **Riesz product theorem** (classical constant `4`): every dissociate set in `d → ℤ` is a
Sidon set with constant `4`. -/
theorem IsDissociateSet.isSidonSetWith_four {d : Type*} [Fintype d] {S : Set (d → ℤ)}
    (hS : IsDissociateSet S) : IsSidonSetWith S 4 := hS.isSidonSetWith_two.mono_const (by norm_num)

/-- Every dissociate subset of `d → ℤ` is a Sidon set. -/
theorem IsDissociateSet.isSidonSet {d : Type*} [Fintype d] {S : Set (d → ℤ)}
    (hS : IsDissociateSet S) : IsSidonSet S := ⟨4, by norm_num, hS.isSidonSetWith_four⟩

/-- The canonical lacunary frequency set $\{3^k e_{i_0} : k \in \mathbb{N}\}$ in `d → ℤ`. -/
def lacunaryPowThreeSet {d : Type*} [DecidableEq d] (i₀ : d) : Set (d → ℤ) :=
  {ξ | ∃ k : ℕ, ξ = Pi.single i₀ (3 ^ k : ℤ)}

/-- Definitional unfolding of `UnitAddTorus.lacunaryPowThreeSet`. -/
theorem lacunaryPowThreeSet_def {d : Type*} [DecidableEq d] (i₀ : d) :
    lacunaryPowThreeSet i₀ = {ξ | ∃ k : ℕ, ξ = Pi.single i₀ (3 ^ k : ℤ)} := rfl

/-- Membership characterization for `UnitAddTorus.lacunaryPowThreeSet`. -/
@[simp, grind =]
theorem mem_lacunaryPowThreeSet_iff {d : Type*} [DecidableEq d] {i₀ : d} {ξ : d → ℤ} :
    ξ ∈ lacunaryPowThreeSet i₀ ↔ ∃ k : ℕ, ξ = Pi.single i₀ (3 ^ k : ℤ) := Iff.rfl

/-- `UnitAddTorus.lacunaryPowThreeSet i₀` is infinite. -/
theorem lacunaryPowThreeSet_infinite {d : Type*} [DecidableEq d] (i₀ : d) :
    (lacunaryPowThreeSet i₀).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ Pi.single i₀ ((3 : ℤ) ^ k))
    (fun k₁ k₂ h ↦ ?_) (fun k ↦ ⟨k, rfl⟩)
  have hval := congrFun h i₀; simp only [Pi.single_eq_same] at hval
  exact Nat.pow_right_injective (by decide : 2 ≤ 3) (by exact_mod_cast hval)

/-- `UnitAddTorus.lacunaryPowThreeSet i₀` is dissociate by base-3 uniqueness. -/
theorem isDissociateSet_lacunaryPowThreeSet {d : Type*} [DecidableEq d] (i₀ : d) :
    IsDissociateSet (lacunaryPowThreeSet i₀) := by
  classical
  intro F hF ε hε hsum ξ hξ
  let φ : ℕ → d → ℤ := fun k ↦ Pi.single i₀ ((3 : ℤ) ^ k)
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have hval := congrFun h i₀; simp only [φ, Pi.single_eq_same] at hval
    exact Nat.pow_right_injective (by decide : 2 ≤ 3) (by exact_mod_cast hval)
  choose idx hidx using fun (η : d → ℤ) (hη : η ∈ F) ↦ hF hη
  let K : Finset ℕ := F.attach.image fun η ↦ idx η.1 η.2
  let ε' : ℕ → ℤ := fun k ↦ if h : φ k ∈ F then ε (φ k) else 0
  have hF_eq : F = K.image φ := by
    ext η; simp only [K, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun hη ↦ ⟨idx η hη, ⟨η, hη, rfl⟩, (hidx η hη).symm⟩, ?_⟩
    rintro ⟨_, ⟨η', hη', h1⟩, h2⟩
    rw [← h2, ← h1]
    have hmem : φ (idx η' hη') = η' := by dsimp only [φ]; rw [← hidx η' hη']
    change φ (idx η' hη') ∈ F; rw [hmem]; exact hη'
  have hK_sum : ∑ k ∈ K, ε' k * (3 : ℤ) ^ k = 0 := by
    have hbij : ∑ η ∈ F, ε η * η i₀ = ∑ k ∈ K, ε' k * (3 : ℤ) ^ k := by
      conv_lhs => rw [hF_eq]
      rw [Finset.sum_image (fun a _ b _ hab ↦ hφ_inj hab)]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [ε', hF_eq ▸ Finset.mem_image_of_mem φ hk, φ]
    rw [← hbij]; simpa using congrFun hsum i₀
  by_contra hne
  let K₀ := K.filter fun k ↦ ε' k ≠ 0
  obtain ⟨k, hkK, hkeq⟩ : ∃ k ∈ K, φ k = ξ :=
    ⟨idx ξ hξ, Finset.mem_image.2 ⟨⟨ξ, hξ⟩, Finset.mem_attach _ _, rfl⟩, (hidx ξ hξ).symm⟩
  have hk_mem : k ∈ K₀ := Finset.mem_filter.2 ⟨hkK, by simpa [ε', hkeq, hξ] using hne⟩
  let k₀ := K₀.min' ⟨k, hk_mem⟩
  have hk₀_mem : k₀ ∈ K₀ := Finset.min'_mem K₀ ⟨k, hk_mem⟩
  have hK₀_sum : ∑ m ∈ K₀, ε' m * (3 : ℤ) ^ m = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not K (fun m ↦ ε' m ≠ 0)
      (fun m ↦ ε' m * (3 : ℤ) ^ m)
    have hzero : ∑ m ∈ K.filter (fun m ↦ ¬ε' m ≠ 0), ε' m * (3 : ℤ) ^ m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [not_not.1 (Finset.mem_filter.1 hm).2]
    rw [hzero, add_zero] at hsplit
    exact hsplit.trans hK_sum
  have hK₀_split : ε' k₀ * (3 : ℤ) ^ k₀ + ∑ m ∈ K₀.erase k₀, ε' m * (3 : ℤ) ^ m = 0 := by
    rw [Finset.add_sum_erase K₀ (fun m ↦ ε' m * (3 : ℤ) ^ m) hk₀_mem]; exact hK₀_sum
  have hdiv :
      (3 : ℤ) ^ k₀ * (ε' k₀ + 3 * ∑ m ∈ K₀.erase k₀, ε' m * (3 : ℤ) ^ (m - k₀ - 1)) = 0 := by
    rw [mul_add, ← hK₀_split, mul_comm ((3 : ℤ) ^ k₀) (ε' k₀), add_right_inj, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : k₀ < m := lt_of_le_of_ne (Finset.min'_le K₀ m (Finset.mem_erase.1 hm).2)
      (Finset.mem_erase.1 hm).1.symm
    have hexp : (3 : ℤ) ^ m = (3 : ℤ) ^ k₀ * (3 * (3 : ℤ) ^ (m - k₀ - 1)) := by
      rw [← pow_succ', ← pow_add, show k₀ + (m - k₀ - 1 + 1) = m by omega]
    rw [hexp]; ring
  have hsum_zero : ε' k₀ + 3 * ∑ m ∈ K₀.erase k₀, ε' m * (3 : ℤ) ^ (m - k₀ - 1) = 0 :=
    (mul_eq_zero.1 hdiv).resolve_left (by positivity)
  have hk₀_F : φ k₀ ∈ F := by
    obtain ⟨⟨η, hη⟩, _, hidx_eq⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hk₀_mem).1
    exact (by simpa only [← hidx_eq, φ] using (hidx η hη).symm : φ k₀ = η) ▸ hη
  have hmem_ε := hε (φ k₀) hk₀_F
  have hε'_val : ε' k₀ = ε (φ k₀) := by simp [ε', hk₀_F]
  have hnz_ε : ε' k₀ ≠ 0 := (Finset.mem_filter.1 hk₀_mem).2
  rw [hε'_val] at hsum_zero hnz_ε
  rcases hmem_ε with h | h | h | h | h <;> rw [h] at hsum_zero hnz_ε <;> omega

/-- `UnitAddTorus.lacunaryPowThreeSet i₀` is an infinite Sidon set in `d → ℤ`. -/
theorem isSidonSet_lacunaryPowThreeSet {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) :
    IsSidonSet (lacunaryPowThreeSet i₀) := (isDissociateSet_lacunaryPowThreeSet i₀).isSidonSet

/-- `UnitAddTorus.lacunaryPowThreeSet i₀` satisfies the subgaussian $\Lambda(p)$ estimate. -/
theorem hasSubgaussianLambda_lacunaryPowThreeSet {d : Type*} [Fintype d] [DecidableEq d]
    (i₀ : d) : HasSubgaussianLambda (lacunaryPowThreeSet i₀) :=
  (isSidonSet_lacunaryPowThreeSet i₀).hasSubgaussianLambda

/-- For any nonempty index type `d`, the full dual group `(Set.univ : Set (d → ℤ))` does not
satisfy the subgaussian $\Lambda(p)$ estimate (witnessed by the $L^4 / L^2$ ratio of Dirichlet
kernels along a single coordinate). -/
theorem not_hasSubgaussianLambda_univ {d : Type*} [Fintype d] [Nonempty d] :
    ¬ HasSubgaussianLambda (Set.univ : Set (d → ℤ)) := by
  classical
  rintro ⟨C, hC0, hC⟩
  let i₀ : d := Classical.arbitrary d
  let K : ℕ := Nat.floor (64 * C ^ 4) + 1
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hK_gt : 64 * C ^ 4 < (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (64 * C ^ 4); push_cast [K]; exact hlt
  let N : ℕ := 2 * K; let φ : ℕ → d → ℤ := fun k ↦ Pi.single i₀ (k : ℤ)
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have hval := congrFun h i₀; simp only [φ, Pi.single_eq_same] at hval; exact_mod_cast hval
  let F : Finset (d → ℤ) := (Finset.range N).image φ; let P := trigPolyMap F (fun _ ↦ 1)
  have hl2 : torusLpNorm 2 P = Real.sqrt (2 * (K : ℝ)) := by
    rw [torusLpNorm_two_trigPolyMap]
    simp only [norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, F,
      Finset.card_image_of_injective _ hφ_inj, Finset.card_range, N]; push_cast; rfl
  let F2 : Finset (d → ℤ) := (Finset.range (2 * N)).image φ
  let r : (d → ℤ) → ℝ := fun ξ ↦
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, if φ (j + k) = ξ then 1 else 0
  let c2 : (d → ℤ) → ℂ := fun ξ ↦ (r ξ : ℂ)
  have hP_sq (x : UnitAddTorus d) : P x ^ 2 = trigPolyMap F2 c2 x := by
    have hP_sum : P x = ∑ k ∈ Finset.range N, mFourier (φ k) x := by
      simp [P, trigPolyMap_apply, F, Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    calc P x ^ 2 = (∑ j ∈ Finset.range N, mFourier (φ j) x) *
            (∑ k ∈ Finset.range N, mFourier (φ k) x) := by rw [hP_sum, sq]
      _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, mFourier (φ (j + k)) x := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            have hadd : φ (j + k) = φ j + φ k := by simp [φ, Pi.single_add]
            rw [hadd, mFourier_add]
      _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ∑ ξ ∈ F2, (if φ (j + k) = ξ then mFourier ξ x else 0) := by
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          have hmem : φ (j + k) ∈ F2 := Finset.mem_image_of_mem φ (Finset.mem_range.2 (by
            have hj' := Finset.mem_range.1 hj; have hk' := Finset.mem_range.1 hk; omega))
          rw [Finset.sum_eq_single (φ (j + k)) (fun ξ _ hne ↦ by simp [hne.symm])
            (fun hnm ↦ (hnm hmem).elim)]; simp
      _ = trigPolyMap F2 c2 x := by
          rw [trigPolyMap_apply]; simp only [c2, r, Complex.ofReal_sum, Finset.sum_mul]
          rw [Finset.sum_comm (s := F2)]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm (s := F2)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Finset.sum_congr rfl fun ξ _ ↦ by split_ifs <;> simp
  have hr_lower : ∀ s ∈ Finset.Ico K (2 * K), (K : ℝ) ≤ r (φ s) := fun s hs ↦ by
    have hs_ge := (Finset.mem_Ico.1 hs).1; have hs_lt := (Finset.mem_Ico.1 hs).2
    rw [show (K : ℝ) = ∑ _j ∈ Finset.range K, (1 : ℝ) by simp]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : K ≤ N))
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hj_lt := Finset.mem_range.1 hj
    simpa [show j + (s - j) = s by omega] using Finset.single_le_sum
      (f := fun k ↦ if φ (j + k) = φ s then (1 : ℝ) else 0) (fun _ _ ↦ by positivity)
      (Finset.mem_range.2 (by omega : s - j < N))
  have hl4_lower : (K : ℝ) ^ 3 ≤ (torusLpNorm 4 P) ^ 4 := by
    have hnorm4 : (torusLpNorm 4 P) ^ 4 = ∫ x : UnitAddTorus d, ‖P x‖ ^ 4 ∂haarMeasure d := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        torusLpNorm_rpow (by norm_num : (0 : ℝ) < 4) P
    have hsq_int : ∫ x : UnitAddTorus d, ‖P x‖ ^ 4 ∂haarMeasure d = ∑ ξ ∈ F2, ‖c2 ξ‖ ^ 2 := by
      rw [show (fun x : UnitAddTorus d ↦ ‖P x‖ ^ 4) = fun x ↦ ‖trigPolyMap F2 c2 x‖ ^ 2 from
        funext fun x ↦ by rw [← hP_sq x, norm_pow]; ring, integral_norm_sq_trigPolyMap]
    calc (K : ℝ) ^ 3 = ∑ _s ∈ Finset.Ico K (2 * K), (K : ℝ) ^ 2 := by
          simp [Nat.card_Ico, show 2 * K - K = K by omega]; ring
      _ ≤ ∑ s ∈ Finset.Ico K (2 * K), r (φ s) ^ 2 :=
          Finset.sum_le_sum fun s hs ↦ pow_le_pow_left₀ hK_pos.le (hr_lower s hs) 2
      _ = ∑ ξ ∈ (Finset.Ico K (2 * K)).image φ, ‖c2 ξ‖ ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h)]
          exact Finset.sum_congr rfl fun s _ ↦ by simp [c2, Complex.norm_real, sq_abs]
      _ ≤ ∑ ξ ∈ F2, ‖c2 ξ‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_image fun s hs ↦ Finset.mem_range.2
            (by have := (Finset.mem_Ico.1 hs).2; omega)) fun _ _ _ ↦ sq_nonneg _
      _ = (torusLpNorm 4 P) ^ 4 := by rw [← hsq_int, ← hnorm4]
  have hl4_upper : torusLpNorm 4 P ≤ 2 * C * Real.sqrt (2 * (K : ℝ)) := by
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    simpa [P, hl2, hsq4, mul_comm C 2, mul_assoc] using
      hC 4 (by norm_num) F (Set.subset_univ _) (fun _ ↦ 1)
  have hpow4 : (K : ℝ) ^ 3 ≤ 64 * C ^ 4 * (K : ℝ) ^ 2 := calc
    (K : ℝ) ^ 3 ≤ (torusLpNorm 4 P) ^ 4 := hl4_lower
    _ ≤ (2 * C * Real.sqrt (2 * (K : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (torusLpNorm_nonneg _ _) hl4_upper 4
    _ = 64 * C ^ 4 * (K : ℝ) ^ 2 := by
        rw [show (2 * C * Real.sqrt (2 * (K : ℝ))) ^ 4 =
          16 * C ^ 4 * ((Real.sqrt (2 * (K : ℝ))) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]; ring
  linarith [le_of_mul_le_mul_right (by linarith :
    (K : ℝ) * (K : ℝ) ^ 2 ≤ (64 * C ^ 4) * (K : ℝ) ^ 2) (pow_pos hK_pos 2)]

/-- For any nonempty index type `d`, the full dual group `(Set.univ : Set (d → ℤ))` is not a Sidon
set. -/
theorem not_isSidonSet_univ {d : Type*} [Fintype d] [Nonempty d] :
    ¬ IsSidonSet (Set.univ : Set (d → ℤ)) :=
  fun h ↦ not_hasSubgaussianLambda_univ h.hasSubgaussianLambda

end DissociateSets

end UnitAddTorus
