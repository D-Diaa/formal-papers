module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# de la Vallée Poussin Infinite-Product Method for Critical-Line Zeros

This module develops the classical de la Vallée Poussin (1916) infinite-product method for
establishing $\Omega(T^{1/2})$ lower bounds on odd-order zeros on the critical line:

* Euler's Taylor series for $\sinh(\pi z) \sin(\pi z)$ and elementary symmetric sums
  $b_{2j} = \sum_{1 \le r_1 < \dots < r_j} r_1^{-4} \cdots r_j^{-4} = 2^{2j+1}\pi^{4j} / (4j+2)!$
  via Euler's Weierstrass product for sine;
* the elementary factorial inequality $2^{4j+2} (2j+1)! (2j)! \le 2 (4j+2)!$;
* canonical infinite products $\varphi_Z(t) = \prod'_{r \in Z} (1 - t^2 / r^2)$ for locally finite
  $Z \subseteq (0, \infty)$, their globally convergent power series, smoothness, sign-change
  behavior, and coefficient bounds against `eulerFourthPowerSymm`;
* general de la Vallée Poussin $\Omega(T^{1/2})$ lower-bound theorems (even/`cosh` and odd/`sinh`
  integral-representation versions) and extended-real `Filter.limsup` corollaries with sharp
  explicit constant $\sqrt{\alpha}/\pi$.

## Main declarations

- `PaperLib.CriticalLineZeros.eulerFourthPowerSymm`,
  `PaperLib.CriticalLineZeros.two_pow_mul_factorial_le`.
- `PaperLib.CriticalLineZeros.hasSum_sinh_mul_sin_pi`,
  `PaperLib.CriticalLineZeros.tprod_one_sub_pow_four_div`,
  `PaperLib.CriticalLineZeros.tsum_fourth_power_symm_eq`.
- `PaperLib.CriticalLineZeros.canonicalProduct`,
  `PaperLib.CriticalLineZeros.canonicalProductCoeff`,
  `PaperLib.CriticalLineZeros.canonicalProduct_singleton`,
  `PaperLib.CriticalLineZeros.hasSum_canonicalProduct`,
  `PaperLib.CriticalLineZeros.contDiff_canonicalProduct`,
  `PaperLib.CriticalLineZeros.summable_inv_sq_of_ncard_le`,
  `PaperLib.CriticalLineZeros.canonicalProductCoeff_le`,
  `PaperLib.CriticalLineZeros.canonicalProduct_sign`,
  `PaperLib.CriticalLineZeros.canonicalProduct_eq_zero_iff`,
  `PaperLib.CriticalLineZeros.canonicalProduct_mul_const_sign`.
- `PaperLib.CriticalLineZeros.vallee_poussin_even_lower_bound`,
  `PaperLib.CriticalLineZeros.vallee_poussin_even_limsup_lower_bound`,
  `PaperLib.CriticalLineZeros.vallee_poussin_even_ereal_limsup_ge`,
  `PaperLib.CriticalLineZeros.vallee_poussin_odd_lower_bound`,
  `PaperLib.CriticalLineZeros.vallee_poussin_odd_limsup_lower_bound`,
  `PaperLib.CriticalLineZeros.vallee_poussin_odd_ereal_limsup_ge`.
-/

public section

namespace PaperLib.CriticalLineZeros

open Filter Topology MeasureTheory
open Complex (I)

section EulerFourthPower

/-- The $j$-th Taylor coefficient (up to sign) of $\sinh(\pi z)\sin(\pi z)/(\pi^2 z^2)$, equal to
$2^{2j+1} \pi^{4j} / (4j+2)!$. -/
noncomputable def eulerFourthPowerSymm (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (4 * j) / ((4 * j + 2).factorial : ℝ)

/-- Definitional unfolding of `eulerFourthPowerSymm`. -/
theorem eulerFourthPowerSymm_def (j : ℕ) :
    eulerFourthPowerSymm j =
      (2 : ℝ) ^ (2 * j + 1) * Real.pi ^ (4 * j) / ((4 * j + 2).factorial : ℝ) := by rfl

/-- Normalization $b_0 = 1$ of `eulerFourthPowerSymm` at $j = 0$. -/
@[simp, grind =] theorem eulerFourthPowerSymm_zero : eulerFourthPowerSymm 0 = 1 := by
  simp [eulerFourthPowerSymm]

/-- Strict positivity of `eulerFourthPowerSymm j` for all $j \in \mathbb{N}$. -/
theorem eulerFourthPowerSymm_pos (j : ℕ) : 0 < eulerFourthPowerSymm j := by
  unfold eulerFourthPowerSymm; positivity

/-- Elementary factorial inequality $2^{4j+2} (2j+1)! (2j)! \le 2 (4j+2)!$ for all $j$. -/
theorem two_pow_mul_factorial_le (j : ℕ) :
    (2 : ℝ) ^ (4 * j + 2) * ((2 * j + 1).factorial : ℝ) * ((2 * j).factorial : ℝ) ≤
      2 * ((4 * j + 2).factorial : ℝ) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : ((4 * (j + 1) + 2).factorial : ℝ) = (4 * j + 6 : ℝ) * (4 * j + 5) *
        (4 * j + 4) * (4 * j + 3) * ((4 * j + 2).factorial : ℝ) := by
      rw [show 4 * (j + 1) + 2 = (4 * j + 2) + 4 by omega]; simp [Nat.factorial_succ]; ring
    have h2 : ((2 * (j + 1) + 1).factorial : ℝ) =
        (2 * j + 3 : ℝ) * (2 * j + 2) * ((2 * j + 1).factorial : ℝ) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]; simp [Nat.factorial_succ]; ring
    have h3 : ((2 * (j + 1)).factorial : ℝ) =
        (2 * j + 2 : ℝ) * (2 * j + 1) * ((2 * j).factorial : ℝ) := by
      rw [show 2 * (j + 1) = (2 * j) + 2 by omega]; simp [Nat.factorial_succ]; ring
    rw [h1, h2, h3, show (2 : ℝ) ^ (4 * (j + 1) + 2) = (2 : ℝ) ^ (4 * j + 2) * 16 by
      rw [show 4 * (j + 1) + 2 = (4 * j + 2) + 4 by omega, pow_add]; norm_num]
    have hp : 16 * ((2 * (j : ℝ) + 3) * (2 * j + 2)) * ((2 * j + 2) * (2 * j + 1)) ≤
        (4 * (j : ℝ) + 6) * (4 * j + 5) * (4 * j + 4) * (4 * j + 3) := by
      nlinarith [sq_nonneg (j : ℝ)]
    linarith [mul_le_mul ih hp (by positivity) (by positivity)]

private lemma one_sub_I_pow_sub_one_add_I_pow (k : ℕ) :
    ((1 - I : ℂ) ^ (2 * k) - (1 + I : ℂ) ^ (2 * k)) = (2 * I : ℂ) ^ k * ((-1 : ℂ) ^ k - 1) := by
  rw [pow_mul, pow_mul, show (1 - I : ℂ) ^ 2 = -(2 * I) by rw [sub_sq, one_pow, Complex.I_sq]; ring,
    show (1 + I : ℂ) ^ 2 = 2 * I by rw [add_sq, one_pow, Complex.I_sq]; ring, neg_pow]; ring

/-- Euler's Taylor series expansion of $\sinh(\pi z) \sin(\pi z)$ for all $z \in \mathbb{C}$. -/
theorem hasSum_sinh_mul_sin_pi (z : ℂ) :
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * (2 : ℂ) ^ (2 * j + 1) * (Real.pi : ℂ) ^ (4 * j + 2) /
      ((4 * j + 2).factorial : ℂ) * z ^ (4 * j + 2))
      (Complex.sinh (Real.pi * z) * Complex.sin (Real.pi * z)) := by
  have hdiff := ((Complex.hasSum_cos ((1 - I : ℂ) * Real.pi * z)).sub
    (Complex.hasSum_cos ((1 + I : ℂ) * Real.pi * z))).mul_left (-I / 2)
  rw [show -I / 2 * (Complex.cos ((1 - I : ℂ) * Real.pi * z) -
        Complex.cos ((1 + I : ℂ) * Real.pi * z)) =
        Complex.sinh (Real.pi * z) * Complex.sin (Real.pi * z) by
      rw [show (1 - I : ℂ) * Real.pi * z = Real.pi * z - (Real.pi * z) * I by ring,
        show (1 + I : ℂ) * Real.pi * z = Real.pi * z + (Real.pi * z) * I by ring,
        Complex.cos_sub, Complex.cos_add, Complex.sin_mul_I]; ring_nf; simp [Complex.I_sq]] at hdiff
  let F : ℕ → ℂ := fun k ↦
    -I / 2 * ((-1 : ℂ) ^ k * ((1 - I : ℂ) * Real.pi * z) ^ (2 * k) / ((2 * k).factorial : ℂ) -
      (-1 : ℂ) ^ k * ((1 + I : ℂ) * Real.pi * z) ^ (2 * k) / ((2 * k).factorial : ℂ))
  have hF_eval : ∀ k : ℕ, F k = -I / 2 * ((-1 : ℂ) ^ k * (2 * I : ℂ) ^ k * ((-1 : ℂ) ^ k - 1) *
      ((Real.pi : ℂ) * z) ^ (2 * k) / ((2 * k).factorial : ℂ)) := fun k ↦ by
    dsimp [F]; rw [← sub_div, ← mul_sub, show ((1 - I : ℂ) * Real.pi * z) ^ (2 * k) -
        ((1 + I : ℂ) * Real.pi * z) ^ (2 * k) =
        ((1 - I : ℂ) ^ (2 * k) - (1 + I : ℂ) ^ (2 * k)) * ((Real.pi : ℂ) * z) ^ (2 * k) by
      simp only [mul_assoc, mul_pow]; ring, one_sub_I_pow_sub_one_add_I_pow]; ring
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := fun a b h ↦ by dsimp at h; omega
  have hsupp : ∀ k : ℕ, k ∉ Set.range (fun j : ℕ ↦ 2 * j + 1) → F k = 0 := fun k hk ↦ by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show k = 2 * m by omega, hF_eval]; simp [pow_mul]
    · exact False.elim (hk ⟨m, by dsimp; omega⟩)
  refine ((Function.Injective.hasSum_iff hinj hsupp).mpr (by simpa [F] using hdiff)).congr_fun
    fun j ↦ ?_
  dsimp only [Function.comp_apply]; rw [hF_eval, show 2 * (2 * j + 1) = 4 * j + 2 by omega,
    show (-1 : ℂ) ^ (2 * j + 1) = -1 by simp [pow_add],
    show (2 * I : ℂ) ^ (2 * j + 1) = (2 : ℂ) ^ (2 * j + 1) * (-1 : ℂ) ^ j * I by
      rw [mul_pow, pow_add I, pow_one, pow_mul I, Complex.I_sq]; ring, mul_pow]
  ring_nf; simp [Complex.I_sq]

/-- Weierstrass product for $\sinh(\pi z)\sin(\pi z) / (\pi^2 z^2)$ when $z \neq 0$. -/
theorem tprod_one_sub_pow_four_div {z : ℂ} (hz : z ≠ 0) :
    (∏' n : ℕ, (1 - z ^ 4 / ((n : ℂ) + 1) ^ 4)) =
      Complex.sinh (Real.pi * z) * Complex.sin (Real.pi * z) / ((Real.pi : ℂ) ^ 2 * z ^ 2) := by
  have hprod_eq : (∏' n : ℕ, (1 - z ^ 4 / ((n : ℂ) + 1) ^ 4)) =
      ∏' i : ℕ, (1 + sineTerm (I * z) i) * (1 + sineTerm z i) := tprod_congr fun n ↦ by
    simp only [sineTerm]; rw [mul_pow, Complex.I_sq]
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp; ring
  rw [hprod_eq, (multipliable_sineTerm (I * z)).tprod_mul (multipliable_sineTerm z),
    euler_sineTerm_tprod (mul_ne_zero Complex.I_ne_zero hz), euler_sineTerm_tprod hz,
    show (Real.pi : ℂ) * (I * z) = (Real.pi * z) * I by ring, Complex.sin_mul_I]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private lemma hasSum_one_sub_pow_four_div_series (z : ℂ) :
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j *
      ((∑' s : {s : Finset ℕ // s.card = j}, ∏ n ∈ s.val, (((n : ℝ) + 1) ^ 4)⁻¹ : ℝ) : ℂ) *
        z ^ (4 * j)) (∏' n : ℕ, (1 - z ^ 4 / ((n : ℂ) + 1) ^ 4)) := by
  let c : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) ^ 4)⁻¹
  have hc_sum : Summable c := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4))).congr fun n ↦ by simp [c, Nat.cast_add]
  have hprod_sum : Summable (fun s : Finset ℕ ↦ ∏ n ∈ s, (-(z ^ 4 * (c n : ℂ)))) :=
    summable_finsetProd_of_summable_norm <| (hc_sum.mul_left ‖z ^ 4‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htprod : (∏' n : ℕ, (1 - z ^ 4 / ((n : ℂ) + 1) ^ 4)) =
      ∑' s : Finset ℕ, ∏ n ∈ s, (-(z ^ 4 * (c n : ℂ))) := by
    rw [show (fun n : ℕ ↦ (1 - z ^ 4 / ((n : ℂ) + 1) ^ 4)) =
        fun n : ℕ ↦ 1 + (-(z ^ 4 * (c n : ℂ))) from by
      ext n; simp [c, div_eq_mul_inv]; ring, tprod_one_add hprod_sum]
  refine ((htprod ▸ hprod_sum.hasSum).tsum_fiberwise Finset.card).congr_fun fun j ↦ ?_
  have hterm : (fun s : {s : Finset ℕ // s.card = j} ↦ ∏ n ∈ s.val, (-(z ^ 4 * (c n : ℂ)))) =
      fun s ↦ ((-1 : ℂ) ^ j * z ^ (4 * j)) * ((∏ n ∈ s.val, c n : ℝ) : ℂ) := by
    ext s; rw [show ∏ n ∈ s.val, (-(z ^ 4 * (c n : ℂ))) =
        ∏ n ∈ s.val, (-1 : ℂ) * (z ^ 4 * (c n : ℂ)) from Finset.prod_congr rfl fun _ _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      s.2, ← pow_mul, Complex.ofReal_prod]; ring
  change _ = ∑' s : {s : Finset ℕ // s.card = j}, ∏ n ∈ s.val, (-(z ^ 4 * (c n : ℂ)))
  rw [hterm, tsum_mul_left, ← Complex.ofReal_tsum]; ring

private lemma hasSum_mul_step {m : ℕ} (hm : 0 < m) {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    (g : ℕ → 𝕜) {S : 𝕜} (z : 𝕜) (hg : HasSum (fun k : ℕ ↦ g k * z ^ (m * k)) S) :
    HasSum (fun n : ℕ ↦ (if n % m = 0 then g (n / m) else 0) * z ^ n) S := by
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hm h
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ m * k) →
      (if n % m = 0 then g (n / m) else 0) * z ^ n = 0 := fun n hn ↦ by
    simp [show n % m ≠ 0 from fun h0 ↦ hn ⟨n / m, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)⟩]
  refine (Function.Injective.hasSum_iff hinj hsupp).mp (hg.congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.mul_mod_right m k) h), Nat.mul_div_right k hm]

/-- The $j$-th elementary symmetric sum of fourth powers of reciprocals of positive integers
equals `eulerFourthPowerSymm j`. -/
theorem tsum_fourth_power_symm_eq (j : ℕ) :
    (∑' s : {s : Finset ℕ // s.card = j ∧ ∀ r ∈ s, 1 ≤ r}, ∏ r ∈ s.val, ((r : ℝ) ^ 4)⁻¹) =
      eulerFourthPowerSymm j := by
  let b : ℕ → ℝ := fun k ↦ ∑' s : {s : Finset ℕ // s.card = k}, ∏ n ∈ s.val, (((n : ℝ) + 1) ^ 4)⁻¹
  let g₁ : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (b k : ℂ)
  let g₂ : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (eulerFourthPowerSymm k : ℂ)
  have hg₂_has : ∀ z : ℂ, HasSum (fun k : ℕ ↦ g₂ k * z ^ (4 * k))
      (∏' n : ℕ, (1 - z ^ 4 / ((n : ℂ) + 1) ^ 4)) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp only [zero_pow (by omega : 4 ≠ 0), zero_div, sub_zero, tprod_one]
      have h0 : (fun k : ℕ ↦ g₂ k * (0 : ℂ) ^ (4 * k)) = Pi.single 0 (1 : ℂ) := by
        ext k; rcases eq_or_ne k 0 with rfl | hk
        · simp [g₂]
        · simp [g₂, hk, show 4 * k ≠ 0 by omega]
      rw [h0]; exact hasSum_single 0 fun k hk ↦ by simp [hk]
    · rw [tprod_one_sub_pow_four_div hz]
      refine ((hasSum_sinh_mul_sin_pi z).div_const ((Real.pi : ℂ) ^ 2 * z ^ 2)).congr_fun fun k ↦ ?_
      simp only [g₂, eulerFourthPowerSymm, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [pow_add (Real.pi : ℂ), pow_add z]; field_simp
  let F : ℂ → ℂ := fun z ↦ ∏' n : ℕ, (1 - z ^ 4 / ((n : ℂ) + 1) ^ 4)
  have hball : ∀ (g : ℕ → ℂ), (∀ z : ℂ, HasSum (fun k : ℕ ↦ g k * z ^ (4 * k)) (F z)) →
      HasFPowerSeriesOnBall F
        (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ if n % 4 = 0 then g (n / 4) else 0)) 0 1 :=
    fun g hg ↦
      have hp := fun z ↦ hasSum_mul_step (by norm_num : 0 < 4) g z (hg z)
      ⟨FormalMultilinearSeries.le_radius_of_summable_norm _ (by simpa using (hp 1).summable.norm),
        zero_lt_one, fun {z} _ ↦ by
          simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hp z⟩
  have hpq := congr_arg (fun S : FormalMultilinearSeries ℂ ℂ ℂ ↦ S (4 * j) (fun _ ↦ 1))
    ((hball g₁ hasSum_one_sub_pow_four_div_series).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hball g₂ hg₂_has).hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, g₁, g₂,
    Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 4)] at hpq
  have hbj : b j = eulerFourthPowerSymm j := Complex.ofReal_injective
    (mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)) (by simpa using hpq))
  rw [← hbj]
  let e : {s : Finset ℕ // s.card = j} ≃ {s : Finset ℕ // s.card = j ∧ ∀ r ∈ s, 1 ≤ r} :=
    { toFun := fun s ↦ ⟨s.val.image Nat.succ,
        ⟨by rw [Finset.card_image_of_injective _ Nat.succ_injective, s.2],
         fun r hr ↦ by rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩; omega⟩⟩
      invFun := fun s ↦ ⟨s.val.image (· - 1), by
        rw [Finset.card_image_of_injOn (fun a ha b hb (hab : a - 1 = b - 1) ↦ by
          have := s.2.2 a ha; have := s.2.2 b hb; omega), s.2.1]⟩
      left_inv := fun s ↦ by ext x; simp
      right_inv := fun s ↦ by
        ext x; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; have := s.2.2 z hz
                  rwa [show (z - 1).succ = z by omega],
          fun hx ↦ have := s.2.2 x hx; ⟨x - 1, ⟨x, hx, rfl⟩, by omega⟩⟩ }
  refine ((e.tsum_eq (fun s ↦ ∏ r ∈ s.val, ((r : ℝ) ^ 4)⁻¹)).symm).trans (tsum_congr fun s ↦ ?_)
  change (∏ r ∈ s.val.image Nat.succ, ((r : ℝ) ^ 4)⁻¹) = _
  rw [Finset.prod_image (fun a _ b _ hab ↦ by omega)]
  exact Finset.prod_congr rfl fun n _ ↦ by simp [Nat.cast_succ]

end EulerFourthPower

section CanonicalProduct

/-- The canonical infinite product $\varphi_Z(t) = \prod'_{r \in Z} (1 - t^2 / r^2)$
associated to a subset $Z \subseteq (0, \infty)$. -/
noncomputable def canonicalProduct (Z : Set ℝ) (t : ℝ) : ℝ :=
  ∏' r : Z, (1 - t ^ 2 / (r : ℝ) ^ 2)

/-- The $j$-th Taylor coefficient (up to $(-1)^j$) of `canonicalProduct Z`. -/
noncomputable def canonicalProductCoeff (Z : Set ℝ) (j : ℕ) : ℝ :=
  ∑' s : {s : Finset Z // s.card = j}, ∏ r ∈ s.val, ((r : ℝ) ^ 2)⁻¹

/-- Definitional unfolding of `canonicalProduct`. -/
theorem canonicalProduct_def (Z : Set ℝ) (t : ℝ) :
    canonicalProduct Z t = ∏' r : Z, (1 - t ^ 2 / (r : ℝ) ^ 2) := by rfl

/-- Definitional unfolding of `canonicalProductCoeff`. -/
theorem canonicalProductCoeff_def (Z : Set ℝ) (j : ℕ) :
    canonicalProductCoeff Z j = ∑' s : {s : Finset Z // s.card = j}, ∏ r ∈ s.val, ((r : ℝ) ^ 2)⁻¹ :=
  by rfl

/-- Normalization $\varphi_Z(0) = 1$ of `canonicalProduct` at the origin. -/
@[simp, grind =] theorem canonicalProduct_zero (Z : Set ℝ) : canonicalProduct Z 0 = 1 := by
  simp [canonicalProduct]

/-- Evenness $\varphi_Z(-t) = \varphi_Z(t)$ of `canonicalProduct`. -/
@[simp, grind =] theorem canonicalProduct_neg (Z : Set ℝ) (t : ℝ) :
    canonicalProduct Z (-t) = canonicalProduct Z t := by simp [canonicalProduct]

/-- The canonical product over the empty set is identically $1$. -/
@[simp, grind =] theorem canonicalProduct_empty (t : ℝ) : canonicalProduct ∅ t = 1 := by
  simp [canonicalProduct]

/-- For a singleton $\{r\}$, `canonicalProduct` reduces to $1 - t^2 / r^2$. -/
@[simp, grind =] theorem canonicalProduct_singleton (r t : ℝ) :
    canonicalProduct {r} t = 1 - t ^ 2 / r ^ 2 :=
  tprod_singleton r fun x : ℝ ↦ 1 - t ^ 2 / x ^ 2

/-- Normalization $a_0 = 1$ of the zeroth coefficient `canonicalProductCoeff Z 0`. -/
@[simp, grind =]
theorem canonicalProductCoeff_zero (Z : Set ℝ) : canonicalProductCoeff Z 0 = 1 := by
  classical
  rw [canonicalProductCoeff_def, tsum_eq_single ⟨∅, rfl⟩]
  · simp
  · intro s hs; exact absurd (Subtype.ext (Finset.card_eq_zero.mp s.2)) hs

/-- Nonnegativity of `canonicalProductCoeff Z j` for all $Z$ and $j$. -/
theorem canonicalProductCoeff_nonneg (Z : Set ℝ) (j : ℕ) : 0 ≤ canonicalProductCoeff Z j :=
  tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Power series expansion $\varphi_Z(t) = \sum_{j=0}^\infty (-1)^j a_{2j} t^{2j}$ whenever
$\sum_{r \in Z} r^{-2} < \infty$. -/
theorem hasSum_canonicalProduct {Z : Set ℝ} (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹))
    (t : ℝ) : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * canonicalProductCoeff Z j * t ^ (2 * j))
      (canonicalProduct Z t) := by
  let c : Z → ℝ := fun r ↦ ((r : ℝ) ^ 2)⁻¹
  have hprod_sum : Summable (fun s : Finset Z ↦ ∏ r ∈ s, (-(t ^ 2 * c r))) :=
    summable_finsetProd_of_summable_norm <| (hZ_sum.mul_left (t ^ 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun r ↦ by
        rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t),
          abs_of_nonneg (by positivity)]
  have htprod : canonicalProduct Z t = ∑' s : Finset Z, ∏ r ∈ s, (-(t ^ 2 * c r)) := by
    rw [canonicalProduct_def, show (fun r : Z ↦ (1 - t ^ 2 / (r : ℝ) ^ 2)) =
        fun r : Z ↦ 1 + (-(t ^ 2 * c r)) from by ext r; simp [c, div_eq_mul_inv]; ring,
      tprod_one_add hprod_sum]
  refine ((htprod ▸ hprod_sum.hasSum).tsum_fiberwise (Finset.card (α := Z))).congr_fun fun j ↦ ?_
  have hterm : (fun s : {s : Finset Z // s.card = j} ↦ ∏ r ∈ s.val, (-(t ^ 2 * c r))) =
      fun s ↦ ((-1 : ℝ) ^ j * t ^ (2 * j)) * (∏ r ∈ s.val, c r) := by
    ext s; rw [show ∏ r ∈ s.val, (-(t ^ 2 * c r)) = ∏ r ∈ s.val, (-1 : ℝ) * (t ^ 2 * c r) from
        Finset.prod_congr rfl fun _ _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      s.2, ← pow_mul]; ring
  change _ = ∑' s : {s : Finset Z // s.card = j}, ∏ r ∈ s.val, (-(t ^ 2 * c r))
  rw [hterm, tsum_mul_left]; dsimp [canonicalProductCoeff]; ring

/-- The canonical product $\varphi_Z$ is $C^\infty$ on $\mathbb{R}$ when
$\sum_{r \in Z} r^{-2} < \infty$. -/
theorem contDiff_canonicalProduct {Z : Set ℝ} (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹)) :
    ContDiff ℝ ⊤ (canonicalProduct Z) := by
  let p : ℕ → ℝ :=
    fun n ↦ if n % 2 = 0 then (-1 : ℝ) ^ (n / 2) * canonicalProductCoeff Z (n / 2) else 0
  have hp_has : ∀ t : ℝ, HasSum (fun n : ℕ ↦ p n * t ^ n) (canonicalProduct Z t) := fun t ↦
    hasSum_mul_step (by norm_num : 0 < 2) (fun j ↦ (-1 : ℝ) ^ j * canonicalProductCoeff Z j) t
      (hasSum_canonicalProduct hZ_sum t)
  have hp_rad : (FormalMultilinearSeries.ofScalars ℝ p).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    have hsum_abs : Summable (fun j : ℕ ↦ canonicalProductCoeff Z j * (r : ℝ) ^ (2 * j)) := by
      have hsub_sum : Summable (fun s : Finset Z ↦ ∏ x ∈ s, ((r : ℝ) ^ 2 * ((x.1 : ℝ) ^ 2)⁻¹)) :=
        summable_finsetProd_of_summable_nonneg (fun _ ↦ by positivity) (hZ_sum.mul_left _)
      refine (hsub_sum.hasSum.tsum_fiberwise (Finset.card (α := Z))).summable.congr fun j ↦ ?_
      have hterm : (fun s : {s : Finset Z // s.card = j} ↦
          ∏ x ∈ s.val, ((r : ℝ) ^ 2 * ((x.1 : ℝ) ^ 2)⁻¹)) =
          fun s ↦ (r : ℝ) ^ (2 * j) * ∏ x ∈ s.val, ((x.1 : ℝ) ^ 2)⁻¹ := by
        ext s; simp only [Finset.prod_mul_distrib, Finset.prod_const, s.2, ← pow_mul]
      change (∑' s : {s : Finset Z // s.card = j},
          ∏ x ∈ s.val, ((r : ℝ) ^ 2 * ((x.1 : ℝ) ^ 2)⁻¹)) = _
      rw [hterm, tsum_mul_left, mul_comm]; rfl
    refine (hasSum_mul_step (by norm_num : 0 < 2) (canonicalProductCoeff Z) (r : ℝ)
      hsum_abs.hasSum).summable.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]; split_ifs with hn
    · simp [p, hn, Real.norm_eq_abs, abs_of_nonneg (canonicalProductCoeff_nonneg Z (n / 2))]
    · simp [p, hn]
  have hball : HasFPowerSeriesOnBall (canonicalProduct Z)
      (FormalMultilinearSeries.ofScalars ℝ p) 0 ⊤ :=
    ⟨hp_rad.ge, ENNReal.coe_lt_top, fun {t} _ ↦ by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hp_has t⟩
  exact (by simpa [Metric.eball_top] using hball.analyticOnNhd :
    AnalyticOnNhd ℝ (canonicalProduct Z) Set.univ).contDiff

private noncomputable def rankZ (Z : Set ℝ) (r : Z) : ℕ := (Z ∩ Set.Ioc 0 (r : ℝ)).ncard

private lemma rankZ_pos {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0)
    (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite) (r : Z) : 1 ≤ rankZ Z r :=
  (Set.ncard_pos (hZ_fin (r : ℝ) (hZ_pos r.2))).mpr ⟨(r : ℝ), r.2, hZ_pos r.2, le_rfl⟩

private lemma rankZ_strictMono {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0)
    (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite) : StrictMono (rankZ Z) := fun r₁ r₂ hlt ↦ by
  refine Set.ncard_lt_ncard
    ⟨fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans (Subtype.coe_lt_coe.mpr hlt).le⟩, fun hsub ↦ ?_⟩
    (hZ_fin (r₂ : ℝ) (hZ_pos r₂.2))
  linarith [(hsub ⟨r₂.2, hZ_pos r₂.2, le_rfl⟩).2.2, show (r₁ : ℝ) < (r₂ : ℝ) from hlt]

private lemma inv_sq_le_bound_of_ncard_le {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0)
    (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite) {h T₁ : ℝ} (hh : 0 < h)
    (hZ_bound : ∀ T ≥ T₁, ((Z ∩ Set.Ioc 0 T).ncard : ℝ) ≤ Real.sqrt (T / h)) :
    ∃ s₀ : Finset Z, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      (∀ r ∈ s₀, ((r : ℝ) ^ 2)⁻¹ ≤ C₀ * (h ^ 2)⁻¹ * ((rankZ Z r : ℝ) ^ 4)⁻¹) ∧
      (∀ r ∉ s₀, ((r : ℝ) ^ 2)⁻¹ ≤ (h ^ 2)⁻¹ * ((rankZ Z r : ℝ) ^ 4)⁻¹) := by
  have hZ₀_fin : {r : Z | (r : ℝ) ≤ max T₁ 1}.Finite :=
    ((hZ_fin (max T₁ 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).preimage
      Subtype.coe_injective.injOn).subset fun r hr ↦ ⟨r.2, hZ_pos r.2, hr⟩
  let s₀ : Finset Z := hZ₀_fin.toFinset
  let C₀ : ℝ := 1 + ∑ r ∈ s₀, h ^ 2 * (rankZ Z r : ℝ) ^ 4 / (r : ℝ) ^ 2
  have hC₀_ge : 1 ≤ C₀ := by
    dsimp [C₀]; linarith [Finset.sum_nonneg (s := s₀) (f := fun r : Z ↦
      h ^ 2 * (rankZ Z r : ℝ) ^ 4 / (r : ℝ) ^ 2) (fun _ _ ↦ by positivity)]
  have haux : ∀ {r : Z} {M : ℝ}, 0 < (r : ℝ) → h ^ 2 * (rankZ Z r : ℝ) ^ 4 ≤ M * (r : ℝ) ^ 2 →
      ((r : ℝ) ^ 2)⁻¹ ≤ M * (h ^ 2)⁻¹ * ((rankZ Z r : ℝ) ^ 4)⁻¹ := fun {r M} hr_pos hle ↦ by
    have hrank_pos : (0 : ℝ) < rankZ Z r := by exact_mod_cast rankZ_pos hZ_pos hZ_fin r
    rw [← one_div, div_le_iff₀ (sq_pos_of_pos hr_pos)]
    calc (1 : ℝ) = (h ^ 2 * (rankZ Z r : ℝ) ^ 4) * ((h ^ 2)⁻¹ * ((rankZ Z r : ℝ) ^ 4)⁻¹) := by
          field_simp
      _ ≤ (M * (r : ℝ) ^ 2) * ((h ^ 2)⁻¹ * ((rankZ Z r : ℝ) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = M * (h ^ 2)⁻¹ * ((rankZ Z r : ℝ) ^ 4)⁻¹ * (r : ℝ) ^ 2 := by ring
  refine ⟨s₀, C₀, hC₀_ge, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hsingle : h ^ 2 * (rankZ Z r : ℝ) ^ 4 / (r : ℝ) ^ 2 ≤ C₀ := by
      have := Finset.single_le_sum (f := fun x : Z ↦ h ^ 2 * (rankZ Z x : ℝ) ^ 4 / (x : ℝ) ^ 2)
        (fun _ _ ↦ by positivity) hr
      dsimp [C₀]; linarith
    exact haux (hZ_pos r.2) ((div_le_iff₀ (sq_pos_of_pos (hZ_pos r.2))).mp hsingle)
  · have hr_gt : T₁ ≤ (r : ℝ) :=
      (le_max_left T₁ 1).trans (lt_of_not_ge fun hle ↦ hr (hZ₀_fin.mem_toFinset.mpr hle)).le
    have hsq1 : (rankZ Z r : ℝ) ^ 2 ≤ (r : ℝ) / h :=
      (pow_le_pow_left₀ (by positivity) (hZ_bound (r : ℝ) hr_gt) 2).trans_eq
        (Real.sq_sqrt (div_nonneg (hZ_pos r.2).le hh.le))
    have hmul1 : h * (rankZ Z r : ℝ) ^ 2 ≤ (r : ℝ) := by
      simpa [mul_comm] using (le_div_iff₀ hh).mp hsq1
    have hsq2 : h ^ 2 * (rankZ Z r : ℝ) ^ 4 ≤ 1 * (r : ℝ) ^ 2 := by
      simpa [mul_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity) hmul1 2
    simpa only [one_mul] using haux (hZ_pos r.2) hsq2

/-- Summability of $\sum_{r \in Z} r^{-2}$ from a $\sqrt{T/h}$ upper bound on `Z ∩ Ioc 0 T`. -/
theorem summable_inv_sq_of_ncard_le {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0)
    (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite) {h T₁ : ℝ} (hh : 0 < h)
    (hZ_bound : ∀ T ≥ T₁, ((Z ∩ Set.Ioc 0 T).ncard : ℝ) ≤ Real.sqrt (T / h)) :
    Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹) := by
  obtain ⟨s₀, C₀, hC₀, hs₀, hns₀⟩ := inv_sq_le_bound_of_ncard_le hZ_pos hZ_fin hh hZ_bound
  have hsum_rank : Summable (fun r : Z ↦ C₀ * (h ^ 2)⁻¹ * ((rankZ Z r : ℝ) ^ 4)⁻¹) :=
    (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4)).comp_injective
      (rankZ_strictMono hZ_pos hZ_fin).injective).mul_left (C₀ * (h ^ 2)⁻¹)).congr fun r ↦ by
        simp [mul_assoc]
  refine hsum_rank.of_nonneg_of_le (fun _ ↦ by positivity) fun r ↦ ?_
  by_cases hr : r ∈ s₀
  · exact hs₀ r hr
  · exact (hns₀ r hr).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hC₀) (by positivity))

/-- Upper bound `canonicalProductCoeff Z j ≤ K * eulerFourthPowerSymm j / h ^ (2 * j)` under
a $\sqrt{T/h}$ counting bound for $Z \subseteq (0, \infty)$. -/
theorem canonicalProductCoeff_le {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0)
    (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite) {h T₁ : ℝ} (hh : 0 < h)
    (hZ_bound : ∀ T ≥ T₁, ((Z ∩ Set.Ioc 0 T).ncard : ℝ) ≤ Real.sqrt (T / h)) :
    ∃ K > 0, ∀ j : ℕ, canonicalProductCoeff Z j ≤ K * eulerFourthPowerSymm j / h ^ (2 * j) := by
  classical
  obtain ⟨s₀, C₀, hC₀, hs₀, hns₀⟩ := inv_sq_le_bound_of_ncard_le hZ_pos hZ_fin hh hZ_bound
  refine ⟨C₀ ^ s₀.card, pow_pos (lt_of_lt_of_le zero_lt_one hC₀) _, fun j ↦ ?_⟩
  let fZ : {s : Finset Z // s.card = j} → ℝ := fun s ↦ ∏ r ∈ s.val, ((r : ℝ) ^ 2)⁻¹
  let gN : {t : Finset ℕ // t.card = j ∧ ∀ n ∈ t, 1 ≤ n} → ℝ :=
    fun t ↦ C₀ ^ s₀.card / h ^ (2 * j) * ∏ n ∈ t.val, ((n : ℝ) ^ 4)⁻¹
  have hsum_Z : Summable fZ := (summable_finsetProd_of_summable_nonneg (fun _ ↦ by positivity)
    (summable_inv_sq_of_ncard_le hZ_pos hZ_fin hh hZ_bound)).subtype _
  have hsum_N_base : Summable (fun t : {t : Finset ℕ // t.card = j ∧ ∀ n ∈ t, 1 ≤ n} ↦
      ∏ n ∈ t.val, ((n : ℝ) ^ 4)⁻¹) :=
    (summable_finsetProd_of_summable_nonneg (fun _ ↦ by positivity)
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4))).subtype _
  let ι : {s : Finset Z // s.card = j} → {t : Finset ℕ // t.card = j ∧ ∀ n ∈ t, 1 ≤ n} :=
    fun s ↦ ⟨s.val.image (rankZ Z),
      ⟨by rw [Finset.card_image_of_injective _ (rankZ_strictMono hZ_pos hZ_fin).injective, s.2],
       fun n hn ↦ by
         rcases Finset.mem_image.mp hn with ⟨r, _, rfl⟩; exact rankZ_pos hZ_pos hZ_fin r⟩⟩
  have hι_inj : Function.Injective ι := fun s₁ s₂ hs ↦ Subtype.ext <| by
    have hval := congr_arg Subtype.val hs; dsimp [ι] at hval; ext r
    have hmem : rankZ Z r ∈ s₁.val.image (rankZ Z) ↔ rankZ Z r ∈ s₂.val.image (rankZ Z) := by
      rw [hval]
    simpa only [Finset.mem_image, (rankZ_strictMono hZ_pos hZ_fin).injective.eq_iff,
      exists_eq_right] using hmem
  have hle : ∀ s : {s : Finset Z // s.card = j}, fZ s ≤ gN (ι s) := fun s ↦ by
    have hsplit : s.val = (s.val.filter (· ∈ s₀)) ∪ (s.val.filter (· ∉ s₀)) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (s.val.filter (· ∈ s₀)) (s.val.filter (· ∉ s₀)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hprod_mul : fZ s ≤ (C₀ ^ (s.val.filter (· ∈ s₀)).card * ((h ^ 2)⁻¹) ^ s.val.card) *
        ∏ r ∈ s.val, ((rankZ Z r : ℝ) ^ 4)⁻¹ := by
      dsimp [fZ]; nth_rw 1 [hsplit]; rw [Finset.prod_union hdisj]
      refine (mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦
          hs₀ r (Finset.mem_filter.mp hr).2)
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦
          hns₀ r (Finset.mem_filter.mp hr).2)
        (by positivity) (by positivity)).trans_eq ?_
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      calc _ = (C₀ ^ (s.val.filter (· ∈ s₀)).card *
            ((h ^ 2)⁻¹) ^ ((s.val.filter (· ∈ s₀)).card + (s.val.filter (· ∉ s₀)).card)) *
          ((∏ r ∈ s.val.filter (· ∈ s₀), ((rankZ Z r : ℝ) ^ 4)⁻¹) *
            (∏ r ∈ s.val.filter (· ∉ s₀), ((rankZ Z r : ℝ) ^ 4)⁻¹)) := by rw [pow_add]; ring
        _ = _ := by
          rw [← Finset.prod_union hdisj, ← hsplit, ← Finset.card_union_of_disjoint hdisj, ← hsplit]
    refine hprod_mul.trans ?_; dsimp [gN, ι]
    rw [Finset.prod_image (fun a _ b _ hab ↦ (rankZ_strictMono hZ_pos hZ_fin).injective hab), s.2]
    have hC_pow : C₀ ^ (s.val.filter (· ∈ s₀)).card ≤ C₀ ^ s₀.card :=
      pow_le_pow_right₀ hC₀ (Finset.card_le_card fun r hr ↦ (Finset.mem_filter.mp hr).2)
    have hh_pow : ((h ^ 2)⁻¹) ^ j = (h ^ (2 * j))⁻¹ := by rw [inv_pow, ← pow_mul, ← inv_pow]
    rw [hh_pow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_pow (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  refine (hsum_Z.tsum_le_tsum_of_inj ι hι_inj (fun _ _ ↦ by
    dsimp [gN]; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
    hle (hsum_N_base.mul_left _)).trans_eq ?_
  dsimp [gN]; rw [tsum_mul_left, tsum_fourth_power_symm_eq j]; ring

private lemma canonicalProduct_factor_summable {Z : Set ℝ} (S : Set Z)
    (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹)) (t : ℝ) :
    Summable (fun r : S ↦ ‖-(t ^ 2 / ((r : Z) : ℝ) ^ 2)‖) :=
  ((hZ_sum.comp_injective Subtype.val_injective).mul_left (t ^ 2)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun r ↦ by
    dsimp [Function.comp_def]
    rw [abs_neg, abs_div, abs_of_nonneg (sq_nonneg t),
      abs_of_nonneg (sq_nonneg ((r : Z) : ℝ)), div_eq_mul_inv]

/-- Sign of `canonicalProduct Z t` away from `Z`: it alternates at every point of `Z`. -/
theorem canonicalProduct_sign {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0)
    (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite)
    (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹)) {t : ℝ} (ht : 0 < t) (htZ : t ∉ Z) :
    0 < (-1 : ℝ) ^ (Z ∩ Set.Ioc 0 t).ncard * canonicalProduct Z t := by
  have hfin_sub : {r : Z | (r : ℝ) ≤ t}.Finite :=
    ((hZ_fin t ht).preimage Subtype.coe_injective.injOn).subset fun r hr ↦ ⟨r.2, hZ_pos r.2, hr⟩
  obtain ⟨s_le, hs_le⟩ : ∃ s_le : Finset Z, (s_le : Set Z) = {r : Z | (r : ℝ) ≤ t} :=
    ⟨hfin_sub.toFinset, hfin_sub.coe_toFinset⟩
  have hmem_s : ∀ r : Z, r ∈ s_le ↔ (r : ℝ) ≤ t := fun r ↦ by
    simpa only [Finset.mem_coe, Set.mem_ofPred_eq] using Set.ext_iff.mp hs_le r
  have hcard : s_le.card = (Z ∩ Set.Ioc 0 t).ncard := by
    have himg : Subtype.val '' (s_le : Set Z) = Z ∩ Set.Ioc 0 t := by
      rw [hs_le]; ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioc]
      exact ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨r.2, hZ_pos r.2, hr⟩,
        fun ⟨hxZ, _, hxt⟩ ↦ ⟨⟨x, hxZ⟩, hxt, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_coe_finset]
  have hprod_le_sign : 0 < (-1 : ℝ) ^ s_le.card * ∏ r ∈ s_le, (1 - t ^ 2 / (r : ℝ) ^ 2) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib,
      show ∏ r ∈ s_le, (-1 : ℝ) * (1 - t ^ 2 / (r : ℝ) ^ 2) =
        ∏ r ∈ s_le, (t ^ 2 / (r : ℝ) ^ 2 - 1) from Finset.prod_congr rfl fun _ _ ↦ by ring]
    refine Finset.prod_pos fun r hr ↦ ?_
    have hr0 : 0 < (r : ℝ) := hZ_pos r.2
    have hr_lt : (r : ℝ) < t := lt_of_le_of_ne ((hmem_s r).mp hr) (fun h ↦ htZ (h ▸ r.2))
    rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hr0), one_mul]
    exact sq_lt_sq' (by linarith) hr_lt
  have hm_on : ∀ S : Set Z, Multipliable ((fun r : Z ↦ (1 - t ^ 2 / (r : ℝ) ^ 2)) ∘ (↑) : S → ℝ) :=
    fun S ↦ multipliable_one_add_of_summable (canonicalProduct_factor_summable S hZ_sum t)
  have hsplit : canonicalProduct Z t = (∏ r ∈ s_le, (1 - t ^ 2 / (r : ℝ) ^ 2)) *
      ∏' r : ↑(s_le : Set Z)ᶜ, (1 - t ^ 2 / ((r : Z) : ℝ) ^ 2) := by
    rw [canonicalProduct_def, ← Multipliable.tprod_mul_tprod_compl (s := (s_le : Set Z))
      (hm_on (s_le : Set Z)) (hm_on (s_le : Set Z)ᶜ),
      Finset.tprod_subtype' s_le (fun r : Z ↦ (1 - t ^ 2 / (r : ℝ) ^ 2))]
  have htail_pos : 0 < ∏' r : ↑(s_le : Set Z)ᶜ, (1 - t ^ 2 / ((r : Z) : ℝ) ^ 2) := by
    have hgt : ∀ r : ↑(s_le : Set Z)ᶜ, t < ((r : Z) : ℝ) := fun r ↦
      by_contra fun hle ↦ r.2 (by simpa [Finset.mem_coe] using (hmem_s r.1).mpr (not_lt.mp hle))
    have hne : (∏' r : ↑(s_le : Set Z)ᶜ, (1 - t ^ 2 / ((r : Z) : ℝ) ^ 2)) ≠ 0 := by
      have := tprod_one_add_ne_zero_of_summable (f := fun r : ↑(s_le : Set Z)ᶜ ↦
        -(t ^ 2 / ((r : Z) : ℝ) ^ 2)) (fun r ↦ by
        have hr0 : 0 < ((r : Z) : ℝ) := hZ_pos r.1.2
        linarith [(div_lt_one (sq_pos_of_pos hr0)).mpr (sq_lt_sq' (by linarith) (hgt r))])
        (canonicalProduct_factor_summable (s_le : Set Z)ᶜ hZ_sum t)
      simpa only [← sub_eq_add_neg] using this
    refine lt_of_le_of_ne (tprod_nonneg fun r ↦ ?_) hne.symm
    have hr0 : 0 < ((r : Z) : ℝ) := hZ_pos r.1.2
    linarith [(div_le_one (sq_pos_of_pos hr0)).mpr (sq_le_sq' (by linarith) (hgt r).le)]
  rw [hsplit, ← hcard, ← mul_assoc]; exact mul_pos hprod_le_sign htail_pos

/-- Zero-set characterization of `canonicalProduct Z` on $(0, \infty)$. -/
theorem canonicalProduct_eq_zero_iff {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0)
    (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite)
    (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹)) {t : ℝ} (ht : 0 < t) :
    canonicalProduct Z t = 0 ↔ t ∈ Z := by
  refine ⟨fun hzero ↦ by_contra fun htZ ↦ ?_, fun htZ ↦
    tprod_of_exists_eq_zero ⟨⟨t, htZ⟩, by simp [div_self (pow_ne_zero 2 ht.ne')]⟩⟩
  have hs := canonicalProduct_sign hZ_pos hZ_fin hZ_sum ht htZ
  rw [hzero, mul_zero] at hs; exact lt_irrefl 0 hs

/-- If $R$ is continuous on $(0,\infty)$, nowhere identically zero on open intervals, keeps sign off
$Z$, and changes sign across every $r \in Z$, then $R \cdot \varphi_Z$ has constant sign on
$(0, \infty)$. -/
theorem canonicalProduct_mul_const_sign {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0)
    (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite)
    (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹)) {R : ℝ → ℝ}
    (hR_cont : ContinuousOn R (Set.Ioi 0))
    (hR_nz : ∀ a b, 0 < a → a < b → ∃ t ∈ Set.Ioo a b, R t ≠ 0)
    (hR_nosign : ∀ a b, 0 < a → a < b → Disjoint Z (Set.Ioo a b) →
      (∀ t ∈ Set.Ioo a b, 0 ≤ R t) ∨ (∀ t ∈ Set.Ioo a b, R t ≤ 0))
    (hR_sign : ∀ r ∈ Z, ∃ ε > 0,
      ∀ t₁ ∈ Set.Ioo (r - ε) r, ∀ t₂ ∈ Set.Ioo r (r + ε), R t₁ * R t₂ ≤ 0) :
    (∀ t > 0, 0 ≤ R t * canonicalProduct Z t) ∨ (∀ t > 0, R t * canonicalProduct Z t ≤ 0) := by
  let φ := canonicalProduct Z
  have hpair_base : ∀ t₁ t₂, 0 < t₁ → t₁ < t₂ → t₁ ∉ Z → t₂ ∉ Z →
      Disjoint Z (Set.Ioo t₁ t₂) → 0 ≤ (R t₁ * φ t₁) * (R t₂ * φ t₂) := by
    intro t₁ t₂ ht₁ ht₁₂ ht₁Z ht₂Z hdisj
    have hnb1 : (𝓝[Set.Ioo t₁ t₂] t₁).NeBot := nhdsWithin_Ioo_eq_nhdsGT ht₁₂ ▸ nhdsGT_neBot t₁
    have hnb2 : (𝓝[Set.Ioo t₁ t₂] t₂).NeBot := nhdsWithin_Ioo_eq_nhdsLT ht₁₂ ▸ nhdsLT_neBot t₂
    have hc1 := (hR_cont.continuousAt (Ioi_mem_nhds ht₁)).continuousWithinAt (s := Set.Ioo t₁ t₂)
    have hc2 := (hR_cont.continuousAt (Ioi_mem_nhds (ht₁.trans ht₁₂))).continuousWithinAt
      (s := Set.Ioo t₁ t₂)
    have hR_same : 0 ≤ R t₁ * R t₂ := by
      rcases hR_nosign t₁ t₂ ht₁ ht₁₂ hdisj with hp | hn
      · exact mul_nonneg
          (le_of_tendsto_of_tendsto tendsto_const_nhds hc1 (eventually_nhdsWithin_of_forall hp))
          (le_of_tendsto_of_tendsto tendsto_const_nhds hc2 (eventually_nhdsWithin_of_forall hp))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (le_of_tendsto_of_tendsto hc1 tendsto_const_nhds (eventually_nhdsWithin_of_forall hn))
          (le_of_tendsto_of_tendsto hc2 tendsto_const_nhds (eventually_nhdsWithin_of_forall hn))
    have hIoc_eq : Z ∩ Set.Ioc 0 t₁ = Z ∩ Set.Ioc 0 t₂ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc]
      exact ⟨fun ⟨hrZ, hr0, hr1⟩ ↦ ⟨hrZ, hr0, hr1.trans ht₁₂.le⟩, fun ⟨hrZ, hr0, hr2⟩ ↦
        ⟨hrZ, hr0, by_contra fun hgt ↦ Set.disjoint_left.mp hdisj hrZ
          ⟨lt_of_not_ge hgt, lt_of_le_of_ne hr2 (fun heq ↦ ht₂Z (heq ▸ hrZ))⟩⟩⟩
    have hmul := mul_pos (canonicalProduct_sign hZ_pos hZ_fin hZ_sum ht₁ ht₁Z)
      (canonicalProduct_sign hZ_pos hZ_fin hZ_sum (ht₁.trans ht₁₂) ht₂Z)
    rw [← hIoc_eq] at hmul
    have hsq1 : ((-1 : ℝ) ^ (Z ∩ Set.Ioc 0 t₁).ncard) ^ 2 = 1 := by rw [← pow_mul]; norm_num
    have hφ_same : 0 < φ t₁ * φ t₂ := by
      rwa [show ((-1 : ℝ) ^ (Z ∩ Set.Ioc 0 t₁).ncard * φ t₁) *
          ((-1 : ℝ) ^ (Z ∩ Set.Ioc 0 t₁).ncard * φ t₂) =
          ((-1 : ℝ) ^ (Z ∩ Set.Ioc 0 t₁).ncard) ^ 2 * (φ t₁ * φ t₂) by ring, hsq1, one_mul] at hmul
    nlinarith [mul_nonneg hR_same hφ_same.le]
  have hpair_ind : ∀ n : ℕ, ∀ t₁ t₂, 0 < t₁ → t₁ < t₂ → t₁ ∉ Z → t₂ ∉ Z →
      (Z ∩ Set.Ioo t₁ t₂).ncard = n → 0 ≤ (R t₁ * φ t₁) * (R t₂ * φ t₂) := by
    intro n; induction n with
    | zero =>
      intro t₁ t₂ ht₁ ht₁₂ ht₁Z ht₂Z hcard
      have hfin : (Z ∩ Set.Ioo t₁ t₂).Finite :=
        (hZ_fin t₂ (ht₁.trans ht₁₂)).subset fun x hx ↦ ⟨hx.1, ht₁.trans hx.2.1, hx.2.2.le⟩
      exact hpair_base t₁ t₂ ht₁ ht₁₂ ht₁Z ht₂Z
        (Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero hfin).mp hcard))
    | succ m ih =>
      intro t₁ t₂ ht₁ ht₁₂ ht₁Z ht₂Z hcard
      have hfin : (Z ∩ Set.Ioo t₁ t₂).Finite :=
        (hZ_fin t₂ (ht₁.trans ht₁₂)).subset fun x hx ↦ ⟨hx.1, ht₁.trans hx.2.1, hx.2.2.le⟩
      have hF_ne : hfin.toFinset.Nonempty := by
        rw [← Finset.card_pos, ← Set.ncard_coe_finset, hfin.coe_toFinset, hcard]; omega
      let r : ℝ := hfin.toFinset.min' hF_ne
      have hr_mem : r ∈ Z ∩ Set.Ioo t₁ t₂ := hfin.mem_toFinset.mp (Finset.min'_mem _ hF_ne)
      have hdisj_left : Disjoint Z (Set.Ioo t₁ r) := Set.disjoint_left.mpr fun x hxZ hxIoo ↦
        absurd (Finset.min'_le _ x (hfin.mem_toFinset.mpr
          ⟨hxZ, hxIoo.1, hxIoo.2.trans hr_mem.2.2⟩)) (not_le.mpr hxIoo.2)
      obtain ⟨ε₀, hε₀_pos, hR_flip⟩ := hR_sign r hr_mem.1
      let F_gt : Finset ℝ := hfin.toFinset.filter (r < ·)
      let δ_right : ℝ := if hgt : F_gt.Nonempty then F_gt.min' hgt - r else t₂ - r
      have hδ_right_pos : 0 < δ_right := by
        dsimp [δ_right]; split_ifs with hgt
        · exact sub_pos.mpr (Finset.mem_filter.mp (Finset.min'_mem F_gt hgt)).2
        · exact sub_pos.mpr hr_mem.2.2
      let ε : ℝ := min (min ε₀ (r - t₁)) (min (t₂ - r) δ_right)
      have hε_pos : 0 < ε := lt_min (lt_min hε₀_pos (sub_pos.mpr hr_mem.2.1))
        (lt_min (sub_pos.mpr hr_mem.2.2) hδ_right_pos)
      have hε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
      have hε_t1 : ε ≤ r - t₁ := (min_le_left _ _).trans (min_le_right _ _)
      have hε_t2 : ε ≤ t₂ - r := (min_le_right _ _).trans (min_le_left _ _)
      have hε_dr : ε ≤ δ_right := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨a, ha_mem, ha_nz⟩ := hR_nz (r - ε) r (by linarith) (sub_lt_self r hε_pos)
      obtain ⟨b, hb_mem, hb_nz⟩ :=
        hR_nz r (r + ε) (ht₁.trans hr_mem.2.1) (lt_add_of_pos_right r hε_pos)
      have ha_gt_t₁ : t₁ < a := by linarith [ha_mem.1]
      have hb_lt_t₂ : b < t₂ := by linarith [hb_mem.2]
      have hRab_neg : R a * R b < 0 := lt_of_le_of_ne
        (hR_flip a ⟨by linarith [ha_mem.1], ha_mem.2⟩ b ⟨hb_mem.1, by linarith [hb_mem.2]⟩)
        (mul_ne_zero ha_nz hb_nz)
      have haZ : a ∉ Z := fun haZ ↦ Set.disjoint_left.mp hdisj_left haZ ⟨ha_gt_t₁, ha_mem.2⟩
      have hleft := hpair_base t₁ a ht₁ ha_gt_t₁ ht₁Z haZ
        (hdisj_left.mono_right (Set.Ioo_subset_Ioo_right ha_mem.2.le))
      have hdisj_rb : Disjoint Z (Set.Ioc r b) := Set.disjoint_left.mpr fun x hxZ hxIoc ↦ by
        have hxF_gt : x ∈ F_gt := Finset.mem_filter.mpr
          ⟨hfin.mem_toFinset.mpr ⟨hxZ, hr_mem.2.1.trans hxIoc.1, hxIoc.2.trans_lt hb_lt_t₂⟩,
            hxIoc.1⟩
        have hδ_le : δ_right ≤ F_gt.min' ⟨x, hxF_gt⟩ - r := by
          dsimp [δ_right]; split_ifs with hgt <;> [exact le_rfl; exact absurd ⟨x, hxF_gt⟩ hgt]
        linarith [Finset.min'_le F_gt x hxF_gt, hb_mem.2, hxIoc.2]
      have hbZ : b ∉ Z := fun hbZ ↦ Set.disjoint_left.mp hdisj_rb hbZ ⟨hb_mem.1, le_rfl⟩
      have hIoo_bt2 : Z ∩ Set.Ioo b t₂ = (Z ∩ Set.Ioo t₁ t₂) \ {r} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxZ, hbx, hxt₂⟩ ↦ ⟨⟨hxZ, (ha_gt_t₁.trans (ha_mem.2.trans hb_mem.1)).trans hbx,
          hxt₂⟩, fun hxr ↦ by subst hxr; linarith [hb_mem.1]⟩, fun ⟨⟨hxZ, ht₁x, hxt₂⟩, hxr⟩ ↦ ?_⟩
        have hr_lt_x : r < x := lt_of_le_of_ne
          (not_lt.mp fun hlt ↦ Set.disjoint_left.mp hdisj_left hxZ ⟨ht₁x, hlt⟩) (Ne.symm hxr)
        exact ⟨hxZ, by_contra fun hle ↦
          Set.disjoint_left.mp hdisj_rb hxZ ⟨hr_lt_x, not_lt.mp hle⟩, hxt₂⟩
      have hb_pos := ht₁.trans (ha_gt_t₁.trans (ha_mem.2.trans hb_mem.1))
      have hright := ih b t₂ hb_pos hb_lt_t₂ hbZ ht₂Z
        (by rw [hIoo_bt2, Set.ncard_sdiff_singleton_of_mem hr_mem, hcard]; omega)
      have hIoc_ab : Z ∩ Set.Ioc 0 b = insert r (Z ∩ Set.Ioc 0 a) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_insert_iff]
        refine ⟨fun ⟨hxZ, hx0, hxb⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy x r with hlt | rfl | hgt
          · exact Or.inr ⟨hxZ, hx0, by_contra fun hgt_a ↦ Set.disjoint_left.mp hdisj_left hxZ
              ⟨ha_gt_t₁.trans (lt_of_not_ge hgt_a), hlt⟩⟩
          · exact Or.inl rfl
          · exact False.elim (Set.disjoint_left.mp hdisj_rb hxZ ⟨hgt, hxb⟩)
        · rcases h with rfl | ⟨hxZ, hx0, hxa⟩
          · exact ⟨hr_mem.1, hZ_pos hr_mem.1, hb_mem.1.le⟩
          · exact ⟨hxZ, hx0, hxa.trans (ha_mem.2.trans hb_mem.1).le⟩
      have hncard_b : (Z ∩ Set.Ioc 0 b).ncard = (Z ∩ Set.Ioc 0 a).ncard + 1 := by
        have hr_not : r ∉ Z ∩ Set.Ioc 0 a := fun hx ↦ absurd hx.2.2 (not_le.mpr ha_mem.2)
        rw [hIoc_ab, Set.ncard_insert_of_notMem hr_not (hZ_fin a (ht₁.trans ha_gt_t₁))]
      have hφ_ab : φ a * φ b < 0 := by
        have hmul := mul_pos (canonicalProduct_sign hZ_pos hZ_fin hZ_sum (ht₁.trans ha_gt_t₁) haZ)
          (canonicalProduct_sign hZ_pos hZ_fin hZ_sum hb_pos hbZ)
        rw [hncard_b, pow_succ] at hmul
        have hsq1 : ((-1 : ℝ) ^ (Z ∩ Set.Ioc 0 a).ncard) ^ 2 = 1 := by rw [← pow_mul]; norm_num
        rw [show ((-1 : ℝ) ^ (Z ∩ Set.Ioc 0 a).ncard * φ a) *
            (((-1 : ℝ) ^ (Z ∩ Set.Ioc 0 a).ncard * -1) * φ b) =
            -(((((-1 : ℝ) ^ (Z ∩ Set.Ioc 0 a).ncard) ^ 2) * (φ a * φ b))) by ring,
          hsq1, one_mul] at hmul
        linarith
      exact nonneg_of_mul_nonneg_left (by nlinarith [mul_nonneg hleft hright])
        (by linarith [mul_pos_of_neg_of_neg hRab_neg hφ_ab] : 0 < (R a * φ a) * (R b * φ b))
  have hpair_all : ∀ t₁ > 0, ∀ t₂ > 0, 0 ≤ (R t₁ * φ t₁) * (R t₂ * φ t₂) := fun t₁ ht₁ t₂ ht₂ ↦ by
    by_cases h1 : t₁ ∈ Z
    · simp [φ, (canonicalProduct_eq_zero_iff hZ_pos hZ_fin hZ_sum ht₁).mpr h1]
    · by_cases h2 : t₂ ∈ Z
      · simp [φ, (canonicalProduct_eq_zero_iff hZ_pos hZ_fin hZ_sum ht₂).mpr h2]
      · rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · exact hpair_ind _ t₁ t₂ ht₁ hlt h1 h2 rfl
        · exact mul_self_nonneg _
        · rw [mul_comm]; exact hpair_ind _ t₂ t₁ ht₂ hgt h2 h1 rfl
  by_cases hall : ∀ t > 0, R t * φ t = 0
  · exact Or.inl fun t ht ↦ (hall t ht).ge
  · push Not at hall; obtain ⟨t₀, ht₀, hne₀⟩ := hall
    rcases lt_or_gt_of_ne hne₀ with hlt | hgt
    · exact Or.inr fun t ht ↦ by nlinarith [hpair_all t₀ ht₀ t ht]
    · exact Or.inl fun t ht ↦ by nlinarith [hpair_all t₀ ht₀ t ht]

end CanonicalProduct

section ValleePoussin

private lemma abs_cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : |Real.cosh x| ≤ Real.exp x := by
  rw [abs_of_pos (Real.cosh_pos x), Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

private lemma abs_sinh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : |Real.sinh x| ≤ Real.exp x := by
  rw [Real.sinh_eq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
    (by linarith))) (by norm_num))]
  linarith [Real.exp_pos (-x), Real.exp_pos x]

private lemma integrableOn_pow_mul_one_add_rpow_mul_exp_neg (k : ℕ) {A b : ℝ} (hA : 0 ≤ A)
    (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * (1 + t) ^ A * Real.exp (-b * t)) (Set.Ioi 0) := by
  let N : ℕ := Nat.ceil A
  have hpow_int : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-b * t)) (Set.Ioi 0) :=
    fun m ↦ (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : (-1 : ℝ) < m) one_pos
      hb).congr_fun (fun t _ ↦ by simp [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi
  refine (((hpow_int k).add (hpow_int (k + N))).const_mul ((2 : ℝ) ^ N)).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mono_measure Measure.restrict_le_self)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_)
  have h1t : (1 + t) ^ A ≤ (2 : ℝ) ^ N * (1 + t ^ N) := by
    have h1 := (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + t)
      (Nat.le_ceil A)).trans_eq (Real.rpow_natCast (1 + t) N)
    have hmax : 1 + t ≤ 2 * max 1 t := by
      rcases le_total t 1 with h | h <;> [rw [max_eq_left h]; rw [max_eq_right h]] <;> linarith
    refine h1.trans ((pow_le_pow_left₀ (by positivity) hmax N).trans ?_)
    rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total t 1 with h | h <;> [rw [max_eq_left h, one_pow]; rw [max_eq_right h]] <;>
      linarith [pow_nonneg ht0.le N]
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1t (pow_nonneg ht0.le k))
    (Real.exp_pos _).le).trans_eq (by dsimp only [Pi.add_apply]; rw [pow_add]; ring)

private noncomputable def I_cosh (R : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ n * R t * Real.cosh ((Real.pi / 2 - u) * t)

private noncomputable def I_sinh (R : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ n * R t * Real.sinh ((Real.pi / 2 - u) * t)

private lemma integrableOn_I_hyper {R : ℝ → ℝ} (hR_cont : ContinuousOn R (Set.Ioi 0))
    {C_R A_R : ℝ} (hCR : 0 < C_R) (hAR : 0 ≤ A_R)
    (hR_bound : ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t)) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_le : ∀ x ≥ 0, |f x| ≤ Real.exp x) :
    IntegrableOn (fun t ↦ t ^ n * R t * f ((Real.pi / 2 - u) * t)) (Set.Ioi 0) := by
  refine ((integrableOn_pow_mul_one_add_rpow_mul_exp_neg n hAR hu.1).const_mul C_R).mono'
    (((continuousOn_pow n).mul hR_cont).mul (hf_cont.comp ((continuous_const.sub
      continuous_const).mul continuous_id)).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_)
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hR_bound t ht0) (pow_nonneg ht0.le n))
    (hf_le _ (mul_nonneg (sub_pos.mpr hu.2).le ht0.le)) (abs_nonneg _) (by positivity)
  have h2 : Real.exp (-(Real.pi / 2) * t) * Real.exp ((Real.pi / 2 - u) * t) =
      Real.exp (-u * t) := by rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0.le n)]
  exact h1.trans_eq (by rw [← h2]; ring)

private lemma hasDerivAt_I_hyper {R : ℝ → ℝ} (hR_cont : ContinuousOn R (Set.Ioi 0))
    {C_R A_R : ℝ} (hCR : 0 < C_R) (hAR : 0 ≤ A_R)
    (hR_bound : ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t)) (n : ℕ)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo 0 (Real.pi / 2)) {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf'_cont : Continuous f') (hf_deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf_le : ∀ x ≥ 0, |f x| ≤ Real.exp x) (hf'_le : ∀ x ≥ 0, |f' x| ≤ Real.exp x) :
    HasDerivAt (fun u ↦ ∫ t in Set.Ioi (0 : ℝ), t ^ n * R t * f ((Real.pi / 2 - u) * t))
      (-∫ t in Set.Ioi (0 : ℝ), t ^ (n + 1) * R t * f' ((Real.pi / 2 - u₀) * t)) u₀ := by
  let δ : ℝ := min u₀ (Real.pi / 2 - u₀) / 2
  have hδ_pos : 0 < δ := by positivity [hu₀.1, sub_pos.mpr hu₀.2]
  have hs_sub : Metric.ball u₀ δ ⊆ Set.Ioo 0 (Real.pi / 2) ∧
      ∀ u ∈ Metric.ball u₀ δ, u₀ / 2 ≤ u := by
    have h1 : δ ≤ u₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : δ ≤ (Real.pi / 2 - u₀) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
      have hdist := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hu)
    · exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
    · linarith [hdist.1]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := fun u t ↦ t ^ n * R t * f ((Real.pi / 2 - u) * t))
    (F' := fun u t ↦ -(t ^ (n + 1) * R t * f' ((Real.pi / 2 - u) * t)))
    (Metric.ball_mem_nhds u₀ hδ_pos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ hδ_pos) fun u hu ↦
      (integrableOn_I_hyper hR_cont hCR hAR hR_bound n (hs_sub.1 hu) hf_cont
        hf_le).aestronglyMeasurable)
    (integrableOn_I_hyper hR_cont hCR hAR hR_bound n hu₀ hf_cont hf_le)
    (integrableOn_I_hyper hR_cont hCR hAR hR_bound (n + 1) hu₀ hf'_cont
      hf'_le).neg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) u hu ↦ by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hR_bound t ht0) (pow_nonneg ht0.le (n + 1)))
        (hf'_le _ (mul_nonneg (sub_pos.mpr (hs_sub.1 hu).2).le ht0.le))
        (abs_nonneg _) (by positivity)
      have h2 : Real.exp (-(Real.pi / 2) * t) * Real.exp ((Real.pi / 2 - u) * t) ≤
          Real.exp (-(u₀ / 2) * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hs_sub.2 u hu])
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0.le (n + 1))]
      refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (by positivity)) hCR.le))
      ring_nf; exact le_rfl)
    ((integrableOn_pow_mul_one_add_rpow_mul_exp_neg (n + 1) hAR (half_pos hu₀.1)).const_mul C_R)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ u _ ↦ by
      have hd : HasDerivAt (fun v ↦ (Real.pi / 2 - v) * t) (-t) u := by
        simpa using ((hasDerivAt_const u (Real.pi / 2)).sub (hasDerivAt_id u)).mul_const t
      have hc := (hf_deriv ((Real.pi / 2 - u) * t)).comp u hd
      dsimp only [Function.comp_def] at hc
      convert hc.const_mul (t ^ n * R t) using 1; rw [pow_succ]; ring)).2
  rwa [integral_neg] at hres

private lemma hasDerivAt_I_cosh_and_sinh {R : ℝ → ℝ} (hR_cont : ContinuousOn R (Set.Ioi 0))
    {C_R A_R : ℝ} (hCR : 0 < C_R) (hAR : 0 ≤ A_R)
    (hR_bound : ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t)) (n : ℕ)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (I_cosh R n) (-I_sinh R (n + 1) u₀) u₀ ∧
    HasDerivAt (I_sinh R n) (-I_cosh R (n + 1) u₀) u₀ :=
  ⟨hasDerivAt_I_hyper hR_cont hCR hAR hR_bound n hu₀ Real.continuous_cosh Real.continuous_sinh
      Real.hasDerivAt_cosh (fun _ ↦ abs_cosh_le_exp_of_nonneg) (fun _ ↦ abs_sinh_le_exp_of_nonneg),
    hasDerivAt_I_hyper hR_cont hCR hAR hR_bound n hu₀ Real.continuous_sinh Real.continuous_cosh
      Real.hasDerivAt_sinh (fun _ ↦ abs_sinh_le_exp_of_nonneg) (fun _ ↦ abs_cosh_le_exp_of_nonneg)⟩

private lemma iteratedDeriv_I_cosh_sinh {R : ℝ → ℝ} (hR_cont : ContinuousOn R (Set.Ioi 0))
    {C_R A_R : ℝ} (hCR : 0 < C_R) (hAR : 0 ≤ A_R)
    (hR_bound : ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t)) (m : ℕ) :
    ∀ n : ℕ, ∀ u ∈ Set.Ioo 0 (Real.pi / 2),
      (m % 2 = 0 → iteratedDeriv m (I_cosh R n) u = I_cosh R (n + m) u ∧
        iteratedDeriv m (I_sinh R n) u = I_sinh R (n + m) u) ∧
      (m % 2 = 1 → iteratedDeriv m (I_cosh R n) u = -I_sinh R (n + m) u ∧
        iteratedDeriv m (I_sinh R n) u = -I_cosh R (n + m) u) := by
  induction m with
  | zero => intro n u _; simp
  | succ m ih =>
    intro n u hu
    have hc_ev : deriv (I_cosh R n) =ᶠ[𝓝 u] -I_sinh R (n + 1) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv ↦
        (hasDerivAt_I_cosh_and_sinh hR_cont hCR hAR hR_bound n hv).1.deriv
    have hs_ev : deriv (I_sinh R n) =ᶠ[𝓝 u] -I_cosh R (n + 1) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv ↦
        (hasDerivAt_I_cosh_and_sinh hR_cont hCR hAR hR_bound n hv).2.deriv
    rw [iteratedDeriv_succ', hc_ev.iteratedDeriv_eq m, iteratedDeriv_neg,
      iteratedDeriv_succ', hs_ev.iteratedDeriv_eq m, iteratedDeriv_neg]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · obtain ⟨h1, h2⟩ := (ih (n + 1) u hu).1 hm
      exact ⟨fun h ↦ by omega, fun _ ↦ ⟨by rw [h2, add_assoc, add_comm 1 m],
        by rw [h1, add_assoc, add_comm 1 m]⟩⟩
    · obtain ⟨h1, h2⟩ := (ih (n + 1) u hu).2 hm
      exact ⟨fun _ ↦ ⟨by rw [h2, neg_neg, add_assoc, add_comm 1 m],
        by rw [h1, neg_neg, add_assoc, add_comm 1 m]⟩, fun h ↦ by omega⟩

private lemma iteratedDeriv_ofReal_eq {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ k : ℕ, ∀ v ∈ s, DifferentiableAt ℝ (iteratedDeriv k f) v) (p : ℕ) {u : ℝ}
    (hu : u ∈ s) : iteratedDeriv p (fun v ↦ (f v : ℂ)) u = ((iteratedDeriv p f u : ℝ) : ℂ) := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    have hev : deriv (fun w ↦ (f w : ℂ)) =ᶠ[𝓝 u] fun v ↦ ((deriv f v : ℝ) : ℂ) :=
      Filter.eventually_of_mem (hs.mem_nhds hu) fun v hv ↦ (hf 0 v hv).hasDerivAt.ofReal_comp.deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq p,
      ih (fun k v hv ↦ by simpa only [← iteratedDeriv_succ'] using hf (k + 1) v hv),
      ← iteratedDeriv_succ']

private lemma canonicalProduct_term_le {Z : Set ℝ} {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (ha_bound : ∀ j : ℕ, canonicalProductCoeff Z j ≤ K * eulerFourthPowerSymm j / h ^ (2 * j))
    {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    ‖(-1 : ℝ) ^ j * canonicalProductCoeff Z j * t ^ (2 * j)‖ ≤
      2 * K * ((Real.pi * Real.sqrt (2 * t / h)) ^ (4 * j) / ((4 * j).factorial : ℝ)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (canonicalProductCoeff_nonneg Z j), abs_of_nonneg (pow_nonneg ht _)]
  have hsqrt_pow : (Real.sqrt (2 * t / h)) ^ (4 * j) = (2 * t / h) ^ (2 * j) := by
    rw [show 4 * j = 2 * (2 * j) by omega, pow_mul, Real.sq_sqrt (by positivity)]
  have hfac : ((4 * j).factorial : ℝ) ≤ ((4 * j + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have heul : eulerFourthPowerSymm j * t ^ (2 * j) / h ^ (2 * j) ≤
      2 * ((Real.pi * Real.sqrt (2 * t / h)) ^ (4 * j) / ((4 * j).factorial : ℝ)) := by
    rw [eulerFourthPowerSymm_def, mul_pow, hsqrt_pow, div_pow, mul_pow, pow_add (2 : ℝ), pow_one,
      show (2 : ℝ) ^ (2 * j) * 2 * Real.pi ^ (4 * j) / ↑(4 * j + 2).factorial *
        t ^ (2 * j) / h ^ (2 * j) =
        2 * (Real.pi ^ (4 * j) * ((2 : ℝ) ^ (2 * j) * t ^ (2 * j) / h ^ (2 * j)) /
          ↑(4 * j + 2).factorial) by ring]
    gcongr
  have h1 : canonicalProductCoeff Z j * t ^ (2 * j) ≤
      K * (eulerFourthPowerSymm j * t ^ (2 * j) / h ^ (2 * j)) :=
    (mul_le_mul_of_nonneg_right (ha_bound j) (pow_nonneg ht _)).trans_eq (by ring)
  linarith [mul_le_mul_of_nonneg_left heul hK.le]

private lemma canonicalProduct_subsum_and_tsum_le (K h t : ℝ) :
    Summable (fun j : ℕ ↦ 2 * K * ((Real.pi * Real.sqrt (2 * t / h)) ^ (4 * j) /
      ((4 * j).factorial : ℝ))) ∧
    (0 ≤ K → (∑' j : ℕ, 2 * K * ((Real.pi * Real.sqrt (2 * t / h)) ^ (4 * j) /
      ((4 * j).factorial : ℝ))) ≤ 2 * K * Real.exp (Real.pi * Real.sqrt (2 * t / h))) := by
  let x := Real.pi * Real.sqrt (2 * t / h)
  have hinj2 : Function.Injective (fun j : ℕ ↦ 2 * j) := fun a b e ↦ by dsimp at e; omega
  have hcosh := Real.hasSum_cosh x
  have hsub : Summable (fun j : ℕ ↦ x ^ (4 * j) / ((4 * j).factorial : ℝ)) := by
    convert hcosh.summable.comp_injective hinj2 using 1
    ext j; simp [show 2 * (2 * j) = 4 * j by omega]
  refine ⟨hsub.mul_left _, fun hK ↦ ?_⟩
  have hle1 : (∑' j : ℕ, x ^ (4 * j) / ((4 * j).factorial : ℝ)) ≤ Real.cosh x := by
    have := hsub.tsum_le_tsum_of_inj (fun j : ℕ ↦ 2 * j) hinj2 (fun _ _ ↦ by positivity)
      (fun j ↦ le_of_eq (by simp [show 2 * (2 * j) = 4 * j by omega])) hcosh.summable
    rwa [hcosh.tsum_eq] at this
  rw [tsum_mul_left]; refine mul_le_mul_of_nonneg_left (hle1.trans ?_) (by positivity)
  rw [← abs_of_pos (Real.cosh_pos x)]; exact abs_cosh_le_exp_of_nonneg (by positivity)

private lemma amgm_pi_sqrt_bound {h u t : ℝ} (hh : 0 < h) (hu : 0 < u) (ht : 0 ≤ t) :
    Real.pi * Real.sqrt (2 * t / h) ≤ (u / 2) * t + Real.pi ^ 2 / (h * u) := by
  rw [show 2 * t / h = (2 / h) * t by ring, Real.sqrt_mul (by positivity)]
  have hu2 : Real.sqrt (u / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos hu)).ne'
  have hsq : 0 ≤ (Real.sqrt (u / 2) * Real.sqrt t -
      (Real.pi * Real.sqrt (2 / h)) / (2 * Real.sqrt (u / 2))) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt (u / 2) * Real.sqrt t -
      (Real.pi * Real.sqrt (2 / h)) / (2 * Real.sqrt (u / 2))) ^ 2 =
      Real.sqrt (u / 2) ^ 2 * Real.sqrt t ^ 2 - Real.pi * Real.sqrt (2 / h) * Real.sqrt t +
      Real.pi ^ 2 * Real.sqrt (2 / h) ^ 2 / (4 * Real.sqrt (u / 2) ^ 2) := by field_simp; ring
  rw [hexp, Real.sq_sqrt (half_pos hu).le, Real.sq_sqrt ht, Real.sq_sqrt (by positivity)] at hsq
  have hdiv : Real.pi ^ 2 * (2 / h) / (4 * (u / 2)) = Real.pi ^ 2 / (h * u) := by field_simp; ring
  linarith

private lemma prod_bound_cosh_exp {R : ℝ → ℝ} {C_R A_R K h u t : ℝ} (m : ℕ) (hCR : 0 < C_R)
    (hK : 0 < K) (hh : 0 < h) (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) (ht0 : 0 < t)
    (hRb : |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t)) :
    (t ^ m * |R t| * Real.cosh ((Real.pi / 2 - u) * t)) *
      (2 * K * Real.exp (Real.pi * Real.sqrt (2 * t / h))) ≤
      (2 * K * C_R * Real.exp (Real.pi ^ 2 / (h * u))) *
        (t ^ m * (1 + t) ^ A_R * Real.exp (-(u / 2) * t)) := by
  have hcosh : Real.cosh ((Real.pi / 2 - u) * t) ≤ Real.exp ((Real.pi / 2 - u) * t) := by
    rw [← abs_of_pos (Real.cosh_pos _)]
    exact abs_cosh_le_exp_of_nonneg (mul_nonneg (sub_pos.mpr hu.2).le ht0.le)
  have hexp1 := Real.exp_le_exp.mpr (amgm_pi_sqrt_bound hh hu.1 ht0.le)
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hRb (pow_nonneg ht0.le m)) hcosh
      (Real.cosh_pos _).le (mul_nonneg (pow_nonneg ht0.le m) (by positivity)))
      (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [Real.exp_add]
  have hexp2 : Real.exp (-(Real.pi / 2) * t) * Real.exp ((Real.pi / 2 - u) * t) *
      Real.exp ((u / 2) * t) = Real.exp (-(u / 2) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = (2 * K * C_R * Real.exp (Real.pi ^ 2 / (h * u))) * (t ^ m * (1 + t) ^ A_R *
      (Real.exp (-(Real.pi / 2) * t) * Real.exp ((Real.pi / 2 - u) * t) *
        Real.exp ((u / 2) * t))) := by ring
    _ = _ := by rw [hexp2]

private lemma vallee_poussin_lower_bound_const {R : ℝ → ℝ} {m : ℕ}
    (hR_cont : ContinuousOn R (Set.Ioi 0)) {C_R A_R : ℝ} (hCR : 0 < C_R) (hAR : 0 ≤ A_R)
    (hRb : ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t))
    {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0) (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite)
    (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹)) {K h : ℝ} (hK : 0 < K) (hh_pos : 0 < h)
    (ha_bound : ∀ j : ℕ, canonicalProductCoeff Z j ≤ K * eulerFourthPowerSymm j / h ^ (2 * j))
    (hR_nz : ∀ a b, 0 < a → a < b → ∃ t ∈ Set.Ioo a b, R t ≠ 0)
    (hR_nosign : ∀ a b, 0 < a → a < b → Disjoint Z (Set.Ioo a b) →
      (∀ t ∈ Set.Ioo a b, 0 ≤ R t) ∨ (∀ t ∈ Set.Ioo a b, R t ≤ 0))
    (hR_sign : ∀ r ∈ Z, ∃ ε > 0,
      ∀ t₁ ∈ Set.Ioo (r - ε) r, ∀ t₂ ∈ Set.Ioo r (r + ε), R t₁ * R t₂ ≤ 0) :
    ∃ c₀ > 0, ∀ u ∈ Set.Ioo 0 (Real.pi / 2),
      c₀ ≤ |∫ t in Set.Ioi (0 : ℝ),
        t ^ m * R t * canonicalProduct Z t * Real.cosh ((Real.pi / 2 - u) * t)| := by
  classical
  let φ := canonicalProduct Z
  have hφ_cont : Continuous φ := (contDiff_canonicalProduct hZ_sum).continuous
  have hfin12 : (Z ∩ Set.Ioo 1 2).Finite :=
    (hZ_fin 2 zero_lt_two).subset fun x hx ↦ ⟨hx.1, zero_lt_one.trans hx.2.1, hx.2.2.le⟩
  let b' : ℝ := if hne : (Z ∩ Set.Ioo 1 2).Nonempty then hfin12.toFinset.min' (by
    simpa [Set.Finite.coe_toFinset] using hne) else 2
  have hb'_gt : 1 < b' := by
    dsimp [b']; split_ifs with hne
    · exact (hfin12.mem_toFinset.mp (Finset.min'_mem _ _)).2.1
    · norm_num
  have hdisj1b : Disjoint Z (Set.Ioo 1 b') := by
    dsimp [b']; split_ifs with hne
    · exact Set.disjoint_left.mpr fun x hxZ hxI ↦ absurd (Finset.min'_le _ x
        (hfin12.mem_toFinset.mpr ⟨hxZ, hxI.1,
          hxI.2.trans (hfin12.mem_toFinset.mp (Finset.min'_mem _ _)).2.2⟩)) (not_le.mpr hxI.2)
    · exact Set.disjoint_left.mpr fun x hxZ hxI ↦ hne ⟨x, hxZ, hxI⟩
  obtain ⟨t₀, ht₀_mem, ht₀_nz⟩ := hR_nz 1 b' zero_lt_one hb'_gt
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_mem.1
  have hφ_nz : φ t₀ ≠ 0 := fun h0 ↦ Set.disjoint_left.mp hdisj1b
    ((canonicalProduct_eq_zero_iff hZ_pos hZ_fin hZ_sum ht₀_pos).mp h0) ht₀_mem
  let g : ℝ → ℝ := fun t ↦ t ^ m * R t * φ t
  have hg_cont : ContinuousAt g t₀ :=
    (((continuous_pow m).continuousAt).mul (hR_cont.continuousAt (Ioi_mem_nhds ht₀_pos))).mul
      hφ_cont.continuousAt
  have hg_nz : 0 < |g t₀| :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero m ht₀_pos.ne') ht₀_nz) hφ_nz)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg_cont (|g t₀| / 2) (half_pos hg_nz)
  let δ : ℝ := min (t₀ / 2) (δ₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht₀_pos) (half_pos hδ₁_pos)
  have hIcc_pos : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ Set.Ioi 0 := fun t ht ↦
    show 0 < t by linarith [(Set.mem_Icc.mp ht).1, min_le_left (t₀ / 2) (δ₁ / 2), ht₀_pos]
  have hg_lower : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), |g t₀| / 2 ≤ |g t| := fun t ht ↦ by
    have hdiff := @hδ₁ t <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(Set.mem_Icc.mp ht).1, min_le_right (t₀ / 2) (δ₁ / 2), hδ₁_pos],
        by linarith [(Set.mem_Icc.mp ht).2, min_le_right (t₀ / 2) (δ₁ / 2), hδ₁_pos]⟩
    rw [Real.dist_eq, abs_sub_comm] at hdiff; linarith [abs_sub_abs_le_abs_sub (g t₀) (g t)]
  refine ⟨δ * |g t₀|, mul_pos hδ_pos hg_nz, fun u hu ↦ ?_⟩
  have hint_g : IntegrableOn (fun t ↦ g t * Real.cosh ((Real.pi / 2 - u) * t)) (Set.Ioi 0) := by
    refine ((integrableOn_pow_mul_one_add_rpow_mul_exp_neg m hAR (half_pos hu.1)).const_mul
      (2 * K * C_R * Real.exp (Real.pi ^ 2 / (h * u)))).mono'
      ((((continuousOn_pow m).mul hR_cont).mul hφ_cont.continuousOn |>.mul
        (Real.continuous_cosh.comp ((continuous_const.sub continuous_const).mul
          continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_)
    have ⟨hsub, htsum⟩ := canonicalProduct_subsum_and_tsum_le K h t
    have hs_norm := hsub.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (canonicalProduct_term_le hK hh_pos ha_bound ht0.le)
    have hφt : |φ t| ≤ 2 * K * Real.exp (Real.pi * Real.sqrt (2 * t / h)) := by
      dsimp [φ]; rw [← (hasSum_canonicalProduct hZ_sum t).tsum_eq, ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hs_norm).trans
        ((hs_norm.tsum_le_tsum (canonicalProduct_term_le hK hh_pos ha_bound ht0.le) hsub).trans
          (htsum hK.le))
    rw [show ‖g t * Real.cosh ((Real.pi / 2 - u) * t)‖ =
        (t ^ m * |R t| * Real.cosh ((Real.pi / 2 - u) * t)) * |φ t| by
      simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0.le m),
        abs_of_pos (Real.cosh_pos _)]; ring]
    exact (mul_le_mul_of_nonneg_left hφt (by positivity)).trans
      (prod_bound_cosh_exp m hCR hK hh_pos hu ht0 (hRb t ht0))
  have hint_c : (∫ _ in Set.Icc (t₀ - δ) (t₀ + δ), |g t₀| / 2) = δ * |g t₀| := by
    have hvol : (volume (Set.Icc (t₀ - δ) (t₀ + δ))).toReal = 2 * δ := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    simp only [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]; ring
  have hint_c_int : IntegrableOn (fun _ : ℝ ↦ |g t₀| / 2) (Set.Icc (t₀ - δ) (t₀ + δ)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hmono : ∀ (s : ℝ), |s| = 1 → (∀ t > 0, 0 ≤ s * (R t * φ t)) →
      δ * |g t₀| ≤ s * ∫ t in Set.Ioi (0 : ℝ), g t * Real.cosh ((Real.pi / 2 - u) * t) :=
    fun s hs_abs hs_pos ↦ by
      have hs_gt : ∀ t > 0, 0 ≤ s * g t := fun t ht0 ↦ by
        rw [show s * g t = t ^ m * (s * (R t * φ t)) by dsimp [g]; ring]
        exact mul_nonneg (pow_nonneg ht0.le m) (hs_pos t ht0)
      have hge_Icc : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
          |g t₀| / 2 ≤ s * (g t * Real.cosh ((Real.pi / 2 - u) * t)) := fun t ht ↦ by
        have hsg_abs : |g t| = s * g t := by
          rw [← abs_of_nonneg (hs_gt t (hIcc_pos ht)), abs_mul s (g t), hs_abs, one_mul]
        exact ((hsg_abs ▸ hg_lower t ht).trans
          (le_mul_of_one_le_right (hs_gt t (hIcc_pos ht)) (Real.one_le_cosh _))).trans_eq
          (mul_assoc _ _ _)
      have hint_sg : IntegrableOn (fun t ↦ s * (g t * Real.cosh ((Real.pi / 2 - u) * t)))
          (Set.Ioi 0) := hint_g.const_mul s
      exact ((hint_c ▸ setIntegral_mono_on hint_c_int (hint_sg.mono_set hIcc_pos)
        measurableSet_Icc hge_Icc).trans (setIntegral_mono_set hint_sg
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) ↦ by
          dsimp only; rw [← mul_assoc]; exact mul_nonneg (hs_gt t ht0) (Real.cosh_pos _).le)
        hIcc_pos.eventuallySubset)).trans_eq (integral_const_mul s _)
  rcases canonicalProduct_mul_const_sign hZ_pos hZ_fin hZ_sum hR_cont hR_nz hR_nosign hR_sign with
    hpos | hneg
  · have h1 := hmono 1 (by simp) fun t ht0 ↦ by simpa [φ] using hpos t ht0
    rw [one_mul] at h1; exact h1.trans (le_abs_self _)
  · have h1 := hmono (-1) (by simp) fun t ht0 ↦ by linarith [hneg t ht0]
    rw [neg_one_mul] at h1; exact h1.trans (neg_le_abs _)

private lemma vallee_poussin_series_eq {R : ℝ → ℝ} {m : ℕ}
    (hR_cont : ContinuousOn R (Set.Ioi 0)) {C_R A_R : ℝ} (hCR : 0 < C_R) (hAR : 0 ≤ A_R)
    (hRb : ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t))
    {Z : Set ℝ} (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹))
    {K h u : ℝ} (hK : 0 < K) (hh_pos : 0 < h) (huI : u ∈ Set.Ioo 0 (Real.pi / 2))
    (ha_bound : ∀ j : ℕ, canonicalProductCoeff Z j ≤ K * eulerFourthPowerSymm j / h ^ (2 * j))
    (hsum_F_int : Summable (fun j : ℕ ↦
      (-1 : ℝ) ^ j * canonicalProductCoeff Z j * I_cosh R (2 * j + m) u)) :
    (∫ t in Set.Ioi (0 : ℝ),
        t ^ m * R t * canonicalProduct Z t * Real.cosh ((Real.pi / 2 - u) * t)) =
      ∑' j : ℕ, (-1 : ℝ) ^ j * canonicalProductCoeff Z j * I_cosh R (2 * j + m) u := by
  let F : ℕ → ℝ → ℝ := fun j t ↦ (-1 : ℝ) ^ j * canonicalProductCoeff Z j *
    (t ^ (2 * j + m) * R t * Real.cosh ((Real.pi / 2 - u) * t))
  have hF_int : ∀ j : ℕ, IntegrableOn (F j) (Set.Ioi 0) := fun j ↦
    (integrableOn_I_hyper hR_cont hCR hAR hRb (2 * j + m) huI Real.continuous_cosh
      (fun _ hx ↦ abs_cosh_le_exp_of_nonneg hx)).const_mul _
  let B : ℝ → ℝ := fun t ↦ (2 * K * C_R * Real.exp (Real.pi ^ 2 / (h * u))) *
    (t ^ m * (1 + t) ^ A_R * Real.exp (-(u / 2) * t))
  have hS_lim : Tendsto (fun N : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ∑ j ∈ Finset.range N, F j t)
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        t ^ m * R t * canonicalProduct Z t * Real.cosh ((Real.pi / 2 - u) * t))) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hF_int j).aestronglyMeasurable)
      ((integrableOn_pow_mul_one_add_rpow_mul_exp_neg m hAR (half_pos huI.1)).const_mul _)
      (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    · have ⟨hsub, htsum⟩ := canonicalProduct_subsum_and_tsum_le K h t
      have hterm_pt : ∀ j : ℕ, ‖F j t‖ ≤ (t ^ m * |R t| * Real.cosh ((Real.pi / 2 - u) * t)) *
          (2 * K * ((Real.pi * Real.sqrt (2 * t / h)) ^ (4 * j) / ((4 * j).factorial : ℝ))) :=
        fun j ↦ by
          have h1 : ‖F j t‖ = ‖(-1 : ℝ) ^ j * canonicalProductCoeff Z j * t ^ (2 * j)‖ *
              (t ^ m * |R t| * Real.cosh ((Real.pi / 2 - u) * t)) := by
            dsimp [F]; simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (pow_nonneg ht0.le _), abs_of_pos (Real.cosh_pos _), pow_add]; ring
          exact h1 ▸ (mul_le_mul_of_nonneg_right
            (canonicalProduct_term_le hK hh_pos ha_bound ht0.le j)
            (by positivity)).trans_eq (mul_comm _ _)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm_pt j).trans ?_)
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left ((hsub.sum_le_tsum (Finset.range N)
        fun _ _ ↦ by positivity).trans (htsum hK.le)) (by positivity)).trans
        (prod_bound_cosh_exp m hCR hK hh_pos huI ht0 (hRb t ht0))
    · have hlim := ((hasSum_canonicalProduct hZ_sum t).tendsto_sum_nat).const_mul
        (t ^ m * R t * Real.cosh ((Real.pi / 2 - u) * t))
      rw [show (t ^ m * R t * Real.cosh ((Real.pi / 2 - u) * t)) * canonicalProduct Z t =
          t ^ m * R t * canonicalProduct Z t * Real.cosh ((Real.pi / 2 - u) * t) by ring] at hlim
      refine hlim.congr fun N ↦ ?_
      dsimp [F]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
  refine tendsto_nhds_unique hS_lim (hsum_F_int.hasSum.tendsto_sum_nat.congr'
    (Eventually.of_forall fun N ↦ ?_))
  dsimp only; rw [integral_finsetSum _ fun j _ ↦ hF_int j]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [F, I_cosh]; rw [integral_const_mul]

private lemma euler_deriv_term_le {K C_G h u U E : ℝ} (m j : ℕ) (hm_le : m ≤ 1)
    (hK : 0 < K) (hCG : 0 < C_G) (hh : 0 < h) (hu : 0 < u) (hU : 0 < U) (hE : 0 < E) :
    (K * eulerFourthPowerSymm j / h ^ (2 * j)) *
      (C_G * (2 : ℝ) ^ (2 * j + m) * ((2 * j + m).factorial : ℝ) / (u ^ (2 * j) * U) * E) ≤
      (K * C_G * (2 : ℝ) ^ m / U * E) *
        ((Real.pi ^ 2 / (h * u)) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
  have hm_fac : ((2 * j + m).factorial : ℝ) ≤ ((2 * j + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h1 : (2 : ℝ) ^ (4 * j + 1) * ((2 * j + m).factorial : ℝ) * ((2 * j).factorial : ℝ) ≤
      ((4 * j + 2).factorial : ℝ) := by
    have h0 := two_pow_mul_factorial_le j
    rw [show (2 : ℝ) ^ (4 * j + 2) = 2 * (2 : ℝ) ^ (4 * j + 1) by rw [pow_succ']] at h0
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_fac (by positivity))
      (by positivity)).trans (by linarith)
  have hfac_ratio : (2 : ℝ) ^ (4 * j + 1) * ((2 * j + m).factorial : ℝ) /
      ((4 * j + 2).factorial : ℝ) ≤ 1 / ((2 * j).factorial : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact h1
  have h2a : (2 : ℝ) ^ (2 * j + 1) * (2 : ℝ) ^ (2 * j) = (2 : ℝ) ^ (4 * j + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpi4 : Real.pi ^ (4 * j) = (Real.pi ^ 2) ^ (2 * j) := by rw [← pow_mul]; congr 1; omega
  have hid : (K * eulerFourthPowerSymm j / h ^ (2 * j)) *
      (C_G * (2 : ℝ) ^ (2 * j + m) * ((2 * j + m).factorial : ℝ) / (u ^ (2 * j) * U) * E) =
      (K * C_G * (2 : ℝ) ^ m / U * E) * ((Real.pi ^ 2 / (h * u)) ^ (2 * j)) *
        ((2 : ℝ) ^ (4 * j + 1) * ((2 * j + m).factorial : ℝ) / ((4 * j + 2).factorial : ℝ)) := by
    rw [eulerFourthPowerSymm_def, hpi4, pow_add (2 : ℝ) (2 * j) m, div_pow, mul_pow]
    simp only [div_eq_mul_inv]; rw [← h2a, mul_inv]; ring
  rw [hid, show (K * C_G * (2 : ℝ) ^ m / U * E) *
      ((Real.pi ^ 2 / (h * u)) ^ (2 * j) / ((2 * j).factorial : ℝ)) =
      (K * C_G * (2 : ℝ) ^ m / U * E) * ((Real.pi ^ 2 / (h * u)) ^ (2 * j)) *
        (1 / ((2 * j).factorial : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left hfac_ratio (by positivity)

private lemma vallee_poussin_upper_bound {R : ℝ → ℝ} {m : ℕ} (hm_le : m ≤ 1)
    (hR_cont : ContinuousOn R (Set.Ioi 0)) {C_R A_R : ℝ} (hCR : 0 < C_R) (hAR : 0 ≤ A_R)
    (hRb : ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t))
    {G : ℝ → ℂ} {α C_G β u_max : ℝ} (hCG : 0 < C_G) (hu_max : u_max ∈ Set.Ioo 0 (Real.pi / 2))
    (hGd : ∀ u ∈ Set.Ioo 0 u_max, ∀ p : ℕ,
      ‖iteratedDeriv p G u‖ ≤ C_G * (2 : ℝ) ^ p * (p.factorial : ℝ) / u ^ (p + β) *
        Real.exp (-α / u))
    (hG_iter : ∀ u ∈ Set.Ioo 0 (Real.pi / 2), ∀ j : ℕ,
      |I_cosh R (2 * j + m) u| ≤ ‖iteratedDeriv (2 * j + m) G u‖)
    {Z : Set ℝ} (hZ_sum : Summable (fun r : Z ↦ ((r : ℝ) ^ 2)⁻¹)) {K h : ℝ} (hK : 0 < K)
    (hh_pos : 0 < h)
    (ha_bound : ∀ j : ℕ, canonicalProductCoeff Z j ≤ K * eulerFourthPowerSymm j / h ^ (2 * j))
    {u : ℝ} (hu : u ∈ Set.Ioo 0 u_max) :
    |∫ t in Set.Ioi (0 : ℝ),
        t ^ m * R t * canonicalProduct Z t * Real.cosh ((Real.pi / 2 - u) * t)| ≤
      (K * C_G * (2 : ℝ) ^ m) / u ^ ((m : ℝ) + β) * Real.exp ((Real.pi ^ 2 / h - α) / u) := by
  have hu_pow_pos : 0 < u ^ ((m : ℝ) + β) := Real.rpow_pos_of_pos hu.1 _
  have huI : u ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hu.1, hu.2.trans hu_max.2⟩
  obtain ⟨M, hM_eq, hM_pos⟩ : ∃ M : ℝ,
      M = (K * C_G * (2 : ℝ) ^ m) / u ^ ((m : ℝ) + β) * Real.exp (-α / u) ∧ 0 < M :=
    ⟨_, rfl, by positivity⟩
  have hterm_bound : ∀ j : ℕ,
      ‖(-1 : ℝ) ^ j * canonicalProductCoeff Z j * I_cosh R (2 * j + m) u‖ ≤
        M * ((Real.pi ^ 2 / (h * u)) ^ (2 * j) / ((2 * j).factorial : ℝ)) := fun j ↦ by
    have hG := (hG_iter u huI j).trans (hGd u hu (2 * j + m))
    rw [show u ^ (((2 * j + m : ℕ) : ℝ) + β) = u ^ (2 * j) * u ^ ((m : ℝ) + β) by
      rw [Nat.cast_add, add_assoc, Real.rpow_add hu.1, Real.rpow_natCast]] at hG
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (canonicalProductCoeff_nonneg Z j), hM_eq]
    exact (mul_le_mul (ha_bound j) hG (abs_nonneg _)
      (by have := eulerFourthPowerSymm_pos j; positivity)).trans
      (euler_deriv_term_le m j hm_le hK hCG hh_pos hu.1 hu_pow_pos (Real.exp_pos _))
  have hcosh_sum := Real.hasSum_cosh (Real.pi ^ 2 / (h * u))
  have hsum_bound := hcosh_sum.summable.mul_left M
  have hsum_norm : Summable (fun j : ℕ ↦
      ‖(-1 : ℝ) ^ j * canonicalProductCoeff Z j * I_cosh R (2 * j + m) u‖) :=
    hsum_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound
  rw [vallee_poussin_series_eq hR_cont hCR hAR hRb hZ_sum hK hh_pos huI ha_bound hsum_norm.of_norm,
    ← Real.norm_eq_abs]
  have h1 := (norm_tsum_le_tsum_norm hsum_norm).trans
    (hsum_norm.tsum_le_tsum hterm_bound hsum_bound)
  rw [tsum_mul_left, hcosh_sum.tsum_eq] at h1
  have hcosh_exp : Real.cosh (Real.pi ^ 2 / (h * u)) ≤ Real.exp (Real.pi ^ 2 / (h * u)) := by
    rw [← abs_of_pos (Real.cosh_pos _)]
    exact abs_cosh_le_exp_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hh_pos hu.1).le)
  refine h1.trans ((mul_le_mul_of_nonneg_left hcosh_exp hM_pos.le).trans_eq ?_)
  rw [hM_eq, mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring

private lemma vallee_poussin_core_contradiction {R : ℝ → ℝ} {m : ℕ} (hm_le : m ≤ 1)
    (hR_cont : ContinuousOn R (Set.Ioi 0))
    (hR_bound : ∃ C_R > 0, ∃ A_R ≥ (0 : ℝ),
      ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t))
    {G : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (hG_deriv : ∃ C_G > 0, ∃ β : ℝ, ∃ u_max ∈ Set.Ioo 0 (Real.pi / 2),
      ∀ u ∈ Set.Ioo 0 u_max, ∀ p : ℕ,
        ‖iteratedDeriv p G u‖ ≤ C_G * (2 : ℝ) ^ p * (p.factorial : ℝ) / u ^ (p + β) *
          Real.exp (-α / u))
    (hG_iter : ∀ u ∈ Set.Ioo 0 (Real.pi / 2), ∀ j : ℕ,
      |I_cosh R (2 * j + m) u| ≤ ‖iteratedDeriv (2 * j + m) G u‖)
    {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0) (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite)
    (hR_nz : ∀ a b, 0 < a → a < b → ∃ t ∈ Set.Ioo a b, R t ≠ 0)
    (hR_nosign : ∀ a b, 0 < a → a < b → Disjoint Z (Set.Ioo a b) →
      (∀ t ∈ Set.Ioo a b, 0 ≤ R t) ∨ (∀ t ∈ Set.Ioo a b, R t ≤ 0))
    (hR_sign : ∀ r ∈ Z, ∃ ε > 0,
      ∀ t₁ ∈ Set.Ioo (r - ε) r, ∀ t₂ ∈ Set.Ioo r (r + ε), R t₁ * R t₂ ≤ 0)
    {h T₁ : ℝ} (hh_gt : Real.pi ^ 2 / α < h)
    (hZ_bound : ∀ T ≥ T₁, ((Z ∩ Set.Ioc 0 T).ncard : ℝ) ≤ Real.sqrt (T / h)) : False := by
  have hh_pos : 0 < h := lt_trans (div_pos (sq_pos_of_pos Real.pi_pos) hα) hh_gt
  obtain ⟨C_R, hCR, A_R, hAR, hRb⟩ := hR_bound
  obtain ⟨C_G, hCG, β, u_max, hu_max, hGd⟩ := hG_deriv
  have hZ_sum := summable_inv_sq_of_ncard_le hZ_pos hZ_fin hh_pos hZ_bound
  obtain ⟨K, hK, ha_bound⟩ := canonicalProductCoeff_le hZ_pos hZ_fin hh_pos hZ_bound
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := vallee_poussin_lower_bound_const hR_cont hCR hAR hRb hZ_pos
    hZ_fin hZ_sum hK hh_pos ha_bound hR_nz hR_nosign hR_sign (m := m)
  let C_tot : ℝ := K * C_G * (2 : ℝ) ^ m
  have hlim0 : Tendsto (fun u : ℝ ↦
      C_tot / u ^ ((m : ℝ) + β) * Real.exp ((Real.pi ^ 2 / h - α) / u)) (𝓝[>] 0) (𝓝 0) := by
    have hgap : 0 < α - Real.pi ^ 2 / h := sub_pos.mpr ((div_lt_iff₀ hh_pos).mpr (by
      simpa [mul_comm] using (div_lt_iff₀ hα).mp hh_gt))
    have hmul0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) + β)
      (α - Real.pi ^ 2 / h) hgap).comp tendsto_inv_nhdsGT_zero).const_mul C_tot
    rw [mul_zero] at hmul0
    refine hmul0.congr' (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.inv_rpow hu.le, show -(α - Real.pi ^ 2 / h) * u⁻¹ = (Real.pi ^ 2 / h - α) / u by ring,
      div_eq_mul_inv]; ring
  obtain ⟨u, hu_mem, hu_lt⟩ := ((eventually_nhdsWithin_of_forall (fun _ hu ↦ hu)).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hu_max.1)) |>.and
    (hlim0.eventually (gt_mem_nhds hc₀_pos))).exists
  linarith [hc₀_le u ⟨hu_mem.1, hu_mem.2.trans hu_max.2⟩,
    vallee_poussin_upper_bound hm_le hR_cont hCR hAR hRb hCG hu_max hGd hG_iter hZ_sum hK hh_pos
      ha_bound hu_mem]

private lemma limsup_ncard_of_sqrt_bound {Z : Set ℝ} {α d : ℝ} (hα : 0 < α)
    (hd : d < Real.sqrt α / Real.pi) (T₀ : ℝ)
    (hstep : ∀ h > Real.pi ^ 2 / α,
      ∃ T ≥ T₀, 0 < T ∧ Real.sqrt (T / h) < ((Z ∩ Set.Ioc 0 T).ncard : ℝ)) :
    ∃ T ≥ T₀, 0 < T ∧ d < ((Z ∩ Set.Ioc 0 T).ncard : ℝ) / Real.sqrt T := by
  let d' : ℝ := max d (Real.sqrt α / (2 * Real.pi))
  have hd'_pos : 0 < d' := lt_of_lt_of_le (by positivity [Real.sqrt_pos.mpr hα]) (le_max_right _ _)
  have hd'_lt : d' < Real.sqrt α / Real.pi := max_lt hd <| by
    have : 0 < Real.sqrt α / Real.pi := div_pos (Real.sqrt_pos.mpr hα) Real.pi_pos
    linarith [show Real.sqrt α / (2 * Real.pi) = (Real.sqrt α / Real.pi) / 2 by ring]
  have hh_gt : Real.pi ^ 2 / α < 1 / d' ^ 2 := by
    have hsq : d' ^ 2 < α / Real.pi ^ 2 := by
      have := pow_lt_pow_left₀ hd'_lt hd'_pos.le (by norm_num : 2 ≠ 0)
      rwa [div_pow, Real.sq_sqrt hα.le] at this
    rw [div_lt_div_iff₀ hα (sq_pos_of_pos hd'_pos), one_mul]
    exact (mul_lt_mul_of_pos_left hsq (sq_pos_of_pos Real.pi_pos)).trans_eq
      (mul_div_cancel₀ α (sq_pos_of_pos Real.pi_pos).ne')
  obtain ⟨T, hT, hT0, hsqrt⟩ := hstep (1 / d' ^ 2) hh_gt
  refine ⟨T, hT, hT0, (le_max_left d (Real.sqrt α / (2 * Real.pi))).trans_lt
    ((lt_div_iff₀ (Real.sqrt_pos.mpr hT0)).mpr ?_)⟩
  rwa [div_div_eq_mul_div, div_one, Real.sqrt_mul hT0.le, Real.sqrt_sq hd'_pos.le, mul_comm]
    at hsqrt

private lemma ereal_limsup_ge_of_forall_lt {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ d < c, ∀ T₀ : ℝ, ∃ T ≥ T₀, d < f T) :
    (c : EReal) ≤ Filter.limsup (fun T : ℝ ↦ (f T : EReal)) atTop := by
  have hd_le : ∀ d < c, (d : EReal) ≤ Filter.limsup (fun T : ℝ ↦ (f T : EReal)) atTop :=
    fun d hd ↦ Filter.le_limsup_of_frequently_le <| Filter.frequently_atTop.mpr fun T₀ ↦ by
      obtain ⟨T, hT, hlt⟩ := h d hd T₀; exact ⟨T, hT, EReal.coe_le_coe_iff.mpr hlt.le⟩
  induction hL : Filter.limsup (fun T : ℝ ↦ (f T : EReal)) atTop using EReal.rec with
  | bot => exact absurd (hL ▸ hd_le (c - 1) (by linarith)) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe r =>
    rw [EReal.coe_le_coe_iff]; by_contra hlt
    linarith [EReal.coe_le_coe_iff.mp (hL ▸ hd_le ((r + c) / 2) (by linarith))]
  | top => exact le_top

section ValleePoussinEven

variable {R : ℝ → ℝ} (hR_cont : ContinuousOn R (Set.Ioi 0))
  (hR_bound : ∃ C_R > 0, ∃ A_R ≥ (0 : ℝ),
    ∀ t > 0, |R t| ≤ C_R * (1 + t) ^ A_R * Real.exp (-(Real.pi / 2) * t))
  {G : ℝ → ℂ} (hG_eq : ∀ u ∈ Set.Ioo 0 (Real.pi / 2),
    ((∫ t in Set.Ioi (0 : ℝ), R t * Real.cosh ((Real.pi / 2 - u) * t) : ℝ) : ℂ) = G u)
  {α : ℝ} (hα : 0 < α)
  (hG_deriv : ∃ C_G > 0, ∃ β : ℝ, ∃ u_max ∈ Set.Ioo 0 (Real.pi / 2),
    ∀ u ∈ Set.Ioo 0 u_max, ∀ p : ℕ,
      ‖iteratedDeriv p G u‖ ≤ C_G * (2 : ℝ) ^ p * (p.factorial : ℝ) / u ^ (p + β) *
        Real.exp (-α / u))
  {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0) (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite)
  (hR_nz : ∀ a b, 0 < a → a < b → ∃ t ∈ Set.Ioo a b, R t ≠ 0)
  (hR_nosign : ∀ a b, 0 < a → a < b → Disjoint Z (Set.Ioo a b) →
    (∀ t ∈ Set.Ioo a b, 0 ≤ R t) ∨ (∀ t ∈ Set.Ioo a b, R t ≤ 0))
  (hR_sign : ∀ r ∈ Z, ∃ ε > 0,
    ∀ t₁ ∈ Set.Ioo (r - ε) r, ∀ t₂ ∈ Set.Ioo r (r + ε), R t₁ * R t₂ ≤ 0)

include hR_cont hR_bound hG_eq hα hG_deriv hZ_pos hZ_fin hR_nz hR_nosign hR_sign

/-- General de la Vallée Poussin $\Omega(T^{1/2})$ lower bound for even (`cosh`) integral
representations, with sharp explicit constant $\sqrt{\alpha}/\pi$. -/
theorem vallee_poussin_even_lower_bound {h : ℝ} (hh_gt : Real.pi ^ 2 / α < h) (T₀ : ℝ) :
    ∃ T ≥ T₀, 0 < T ∧ Real.sqrt (T / h) < ((Z ∩ Set.Ioc 0 T).ncard : ℝ) := by
  by_contra hcon; push Not at hcon; obtain ⟨C_R, hCR, A_R, hAR, hRb⟩ := hR_bound
  have hZ_bound : ∀ T ≥ max T₀ 1, ((Z ∩ Set.Ioc 0 T).ncard : ℝ) ≤ Real.sqrt (T / h) :=
    fun T hT ↦ hcon T ((le_max_left T₀ 1).trans hT)
      (lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hT))
  have hdiff : ∀ k : ℕ, ∀ v ∈ Set.Ioo 0 (Real.pi / 2),
      DifferentiableAt ℝ (iteratedDeriv k (I_cosh R 0)) v := fun k v hv ↦ by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · exact (hasDerivAt_I_cosh_and_sinh hR_cont hCR hAR hRb k hv).1.differentiableAt
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun w hw ↦ by
          simpa using ((iteratedDeriv_I_cosh_sinh hR_cont hCR hAR hRb k) 0 w hw).1 hk |>.1)
    · exact (hasDerivAt_I_cosh_and_sinh hR_cont hCR hAR hRb k hv).2.differentiableAt.neg
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun w hw ↦ by
          simpa using ((iteratedDeriv_I_cosh_sinh hR_cont hCR hAR hRb k) 0 w hw).2 hk |>.1)
  have hG_iter : ∀ u ∈ Set.Ioo 0 (Real.pi / 2), ∀ j : ℕ,
      |I_cosh R (2 * j + 0) u| ≤ ‖iteratedDeriv (2 * j + 0) G u‖ := fun u hu j ↦ by
    have hev_G : (fun v ↦ (I_cosh R 0 v : ℂ)) =ᶠ[𝓝 u] G :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv ↦ by
        simpa [I_cosh] using hG_eq v hv
    have hid := (iteratedDeriv_I_cosh_sinh hR_cont hCR hAR hRb (2 * j) 0 u hu).1
      (Nat.mul_mod_right 2 j) |>.1
    rw [zero_add] at hid; rw [add_zero, ← hid, ← Real.norm_eq_abs, ← Complex.norm_real,
      ← iteratedDeriv_ofReal_eq isOpen_Ioo hdiff (2 * j) hu, hev_G.iteratedDeriv_eq (2 * j)]
  exact vallee_poussin_core_contradiction (m := 0) (by omega) hR_cont ⟨C_R, hCR, A_R, hAR, hRb⟩
    hα hG_deriv hG_iter hZ_pos hZ_fin hR_nz hR_nosign hR_sign hh_gt hZ_bound

/-- Ratio corollary of `vallee_poussin_even_lower_bound`: for any $d < \sqrt{\alpha}/\pi$,
$|Z \cap (0, T]| > d \sqrt{T}$ holds for arbitrarily large $T$. -/
theorem vallee_poussin_even_limsup_lower_bound {d : ℝ} (hd : d < Real.sqrt α / Real.pi)
    (T₀ : ℝ) : ∃ T ≥ T₀, 0 < T ∧ d < ((Z ∩ Set.Ioc 0 T).ncard : ℝ) / Real.sqrt T :=
  limsup_ncard_of_sqrt_bound hα hd T₀ fun _ hh ↦ vallee_poussin_even_lower_bound hR_cont
    hR_bound hG_eq hα hG_deriv hZ_pos hZ_fin hR_nz hR_nosign hR_sign hh T₀

/-- Extended-real `Filter.limsup` lower bound for even (`cosh`) integral representations:
$\limsup_{T \to \infty} |Z \cap (0, T]| / \sqrt{T} \ge \sqrt{\alpha}/\pi$ in `EReal`. -/
theorem vallee_poussin_even_ereal_limsup_ge :
    ((Real.sqrt α / Real.pi : ℝ) : EReal) ≤
      Filter.limsup (fun T : ℝ ↦ ((((Z ∩ Set.Ioc 0 T).ncard : ℝ) / Real.sqrt T : ℝ) : EReal))
        atTop :=
  ereal_limsup_ge_of_forall_lt fun _ hd T₀ ↦
    let ⟨T, hT, _, hlt⟩ := vallee_poussin_even_limsup_lower_bound hR_cont hR_bound hG_eq hα
      hG_deriv hZ_pos hZ_fin hR_nz hR_nosign hR_sign hd T₀
    ⟨T, hT, hlt⟩

end ValleePoussinEven

section ValleePoussinOdd

variable {S : ℝ → ℝ} (hS_cont : ContinuousOn S (Set.Ioi 0))
  (hS_bound : ∃ C_S > 0, ∃ A_S ≥ (0 : ℝ),
    ∀ t > 0, |S t| ≤ C_S * (1 + t) ^ A_S * Real.exp (-(Real.pi / 2) * t))
  {G : ℝ → ℂ} (hG_eq : ∀ u ∈ Set.Ioo 0 (Real.pi / 2),
    ((∫ t in Set.Ioi (0 : ℝ), S t * Real.sinh ((Real.pi / 2 - u) * t) : ℝ) : ℂ) = G u)
  {α : ℝ} (hα : 0 < α)
  (hG_deriv : ∃ C_G > 0, ∃ β : ℝ, ∃ u_max ∈ Set.Ioo 0 (Real.pi / 2),
    ∀ u ∈ Set.Ioo 0 u_max, ∀ p : ℕ,
      ‖iteratedDeriv p G u‖ ≤ C_G * (2 : ℝ) ^ p * (p.factorial : ℝ) / u ^ (p + β) *
        Real.exp (-α / u))
  {Z : Set ℝ} (hZ_pos : Z ⊆ Set.Ioi 0) (hZ_fin : ∀ T > 0, (Z ∩ Set.Ioc 0 T).Finite)
  (hS_nz : ∀ a b, 0 < a → a < b → ∃ t ∈ Set.Ioo a b, S t ≠ 0)
  (hS_nosign : ∀ a b, 0 < a → a < b → Disjoint Z (Set.Ioo a b) →
    (∀ t ∈ Set.Ioo a b, 0 ≤ S t) ∨ (∀ t ∈ Set.Ioo a b, S t ≤ 0))
  (hS_sign : ∀ r ∈ Z, ∃ ε > 0,
    ∀ t₁ ∈ Set.Ioo (r - ε) r, ∀ t₂ ∈ Set.Ioo r (r + ε), S t₁ * S t₂ ≤ 0)

include hS_cont hS_bound hG_eq hα hG_deriv hZ_pos hZ_fin hS_nz hS_nosign hS_sign

/-- General de la Vallée Poussin $\Omega(T^{1/2})$ lower bound for odd (`sinh`) integral
representations, with sharp explicit constant $\sqrt{\alpha}/\pi$. -/
theorem vallee_poussin_odd_lower_bound {h : ℝ} (hh_gt : Real.pi ^ 2 / α < h) (T₀ : ℝ) :
    ∃ T ≥ T₀, 0 < T ∧ Real.sqrt (T / h) < ((Z ∩ Set.Ioc 0 T).ncard : ℝ) := by
  by_contra hcon; push Not at hcon; obtain ⟨C_S, hCS, A_S, hAS, hSb⟩ := hS_bound
  have hZ_bound : ∀ T ≥ max T₀ 1, ((Z ∩ Set.Ioc 0 T).ncard : ℝ) ≤ Real.sqrt (T / h) :=
    fun T hT ↦ hcon T ((le_max_left T₀ 1).trans hT)
      (lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans hT))
  have hdiff : ∀ k : ℕ, ∀ v ∈ Set.Ioo 0 (Real.pi / 2),
      DifferentiableAt ℝ (iteratedDeriv k (I_sinh S 0)) v := fun k v hv ↦ by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · exact (hasDerivAt_I_cosh_and_sinh hS_cont hCS hAS hSb k hv).2.differentiableAt
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun w hw ↦ by
          simpa using ((iteratedDeriv_I_cosh_sinh hS_cont hCS hAS hSb k) 0 w hw).1 hk |>.2)
    · exact (hasDerivAt_I_cosh_and_sinh hS_cont hCS hAS hSb k hv).1.differentiableAt.neg
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun w hw ↦ by
          simpa using ((iteratedDeriv_I_cosh_sinh hS_cont hCS hAS hSb k) 0 w hw).2 hk |>.2)
  have hG_iter : ∀ u ∈ Set.Ioo 0 (Real.pi / 2), ∀ j : ℕ,
      |I_cosh S (2 * j + 1) u| ≤ ‖iteratedDeriv (2 * j + 1) G u‖ := fun u hu j ↦ by
    have hev_G : (fun v ↦ (I_sinh S 0 v : ℂ)) =ᶠ[𝓝 u] G :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun v hv ↦ by
        simpa [I_sinh] using hG_eq v hv
    have hid := (iteratedDeriv_I_cosh_sinh hS_cont hCS hAS hSb (2 * j + 1) 0 u hu).2
      (by omega) |>.2
    rw [zero_add] at hid; rw [← abs_neg, ← hid, ← Real.norm_eq_abs, ← Complex.norm_real,
      ← iteratedDeriv_ofReal_eq isOpen_Ioo hdiff (2 * j + 1) hu, hev_G.iteratedDeriv_eq (2 * j + 1)]
  exact vallee_poussin_core_contradiction (m := 1) le_rfl hS_cont ⟨C_S, hCS, A_S, hAS, hSb⟩
    hα hG_deriv hG_iter hZ_pos hZ_fin hS_nz hS_nosign hS_sign hh_gt hZ_bound

/-- Ratio corollary of `vallee_poussin_odd_lower_bound`: for any $d < \sqrt{\alpha}/\pi$,
$|Z \cap (0, T]| > d \sqrt{T}$ holds for arbitrarily large $T$. -/
theorem vallee_poussin_odd_limsup_lower_bound {d : ℝ} (hd : d < Real.sqrt α / Real.pi)
    (T₀ : ℝ) : ∃ T ≥ T₀, 0 < T ∧ d < ((Z ∩ Set.Ioc 0 T).ncard : ℝ) / Real.sqrt T :=
  limsup_ncard_of_sqrt_bound hα hd T₀ fun _ hh ↦ vallee_poussin_odd_lower_bound hS_cont
    hS_bound hG_eq hα hG_deriv hZ_pos hZ_fin hS_nz hS_nosign hS_sign hh T₀

/-- Extended-real `Filter.limsup` lower bound for odd (`sinh`) integral representations:
$\limsup_{T \to \infty} |Z \cap (0, T]| / \sqrt{T} \ge \sqrt{\alpha}/\pi$ in `EReal`. -/
theorem vallee_poussin_odd_ereal_limsup_ge :
    ((Real.sqrt α / Real.pi : ℝ) : EReal) ≤
      Filter.limsup (fun T : ℝ ↦ ((((Z ∩ Set.Ioc 0 T).ncard : ℝ) / Real.sqrt T : ℝ) : EReal))
        atTop :=
  ereal_limsup_ge_of_forall_lt fun _ hd T₀ ↦
    let ⟨T, hT, _, hlt⟩ := vallee_poussin_odd_limsup_lower_bound hS_cont hS_bound hG_eq hα
      hG_deriv hZ_pos hZ_fin hS_nz hS_nosign hS_sign hd T₀
    ⟨T, hT, hlt⟩

end ValleePoussinOdd

end ValleePoussin

end PaperLib.CriticalLineZeros
