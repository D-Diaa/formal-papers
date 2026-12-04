module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-!
# Legendre Symbol Partial Sums, Exact DFT Variance, Range Bounds, and Prefix-Sum Recurrences

Shifted Legendre symbol prefix sums $\Psi_p(a, t) = \sum_{j=0}^{t} \chi_{\mathbb{F}_p}(a + j)$ and
moving interval sums $\Phi_p(u, L) = \sum_{t=0}^{L-1} \chi_{\mathbb{F}_p}(u - t)$ over
$\mathbb{Z}/p\mathbb{Z}$:
1. Sharp prime-modulus Pólya–Vinogradov bound
   (`DirichletCharacter.norm_sum_Ioc_le_sqrt_mul_log_of_prime`).
2. `ZMod.legendrePartialSum` & `ZMod.legendreIntervalSum`, $p$-periodicity, $a = 0$ reflection,
   and interval image `Finset.Icc` (`ZMod.image_legendrePartialSum_range_eq_Icc`).
3. Exact DFT and variance `ZMod.legendrePartialSumVariance_eq` ($(p^2 - 1)/(12p)$) and
   `ZMod.sum_inv_four_mul_sin_sq_eq`.
4. Sárközy–Sokolovskiĭ lower bounds ($\mathrm{range} \ge \sqrt{p}/2$ and
   $\max |\Psi_p| \ge \sqrt{(p^2 - 1)/(12p)} \ge \sqrt{p}/4 \ge \sqrt{p}/(2\pi)$),
   Pólya–Vinogradov upper bounds ($\le \sqrt{p}\,\log p$), and $p = 2$ sharpness.
5. `ZMod.legendrePartialSumFiber`, pigeonhole bound
   (`ZMod.exists_card_legendrePartialSumFiber_ge_div_polyaVinogradov`), canonical open conjectures
   (`ZMod.PrefixSumRecurrenceConjecture`, `ZMod.PrefixSumRecurrenceAtZero`,
   `ZMod.StrongPrefixSumRecurrenceConjecture`), and unconditional $p = 5, 7$ evaluations.
-/

@[expose] public section

open Finset

namespace DirichletCharacter

/-! ### 1. Sharp Prime-Modulus Pólya–Vinogradov Bound on Integer Intervals -/

private lemma three_le_of_prime_of_ne_one {p : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) : 3 ≤ p := by
  by_contra hlt; have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2; have hx1 : ∀ x : (ZMod 2)ˣ, x = 1 := by decide
  exact hχ (MulChar.ext fun x ↦ by rw [hx1 x, Units.val_one, map_one, MulChar.one_apply isUnit_one])

private lemma sum_Icc_inv_half_prime_le_log {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹ ≤ Real.log p := by
  have hodd : 2 * (p / 2) + 1 = p := by rcases hp.eq_two_or_odd with rfl | hmod <;> omega
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ⟨_, _⟩ ↦ by
    have h1p : 1 + t ≠ 0 := by linarith
    have h1m : 1 - t ≠ 0 := by linarith
    have hprod : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    field_simp [h1p, h1m, hprod]; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hg_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
        have ⟨_, _⟩ := Set.Ioo_subset_Icc_self ht; exact div_nonneg (by positivity) (by nlinarith)
  have hstep : ∀ {a : ℕ}, 1 ≤ a →
      (a : ℝ)⁻¹ ≤ Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) := by
    intro a ha
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
    set t : ℝ := (2 * (a : ℝ))⁻¹
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by positivity, by dsimp [t]; rw [inv_eq_one_div]; gcongr; linarith⟩
    have hg0 : g 0 ≤ g t := hg_mono ⟨le_rfl, by norm_num⟩ ht_mem ht_mem.1
    have hg0_val : g 0 = 0 := by simp [g]
    have hgt_eq : g t = Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1) - (a : ℝ)⁻¹ := by
      dsimp [g, t]; have h2a_pos : (0 : ℝ) < 2 * a := by positivity
      rw [show 1 + (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) + 1) / (2 * (a : ℝ)) by field_simp,
        show 1 - (2 * (a : ℝ))⁻¹ = (2 * (a : ℝ) - 1) / (2 * (a : ℝ)) by field_simp,
        Real.log_div (by linarith) h2a_pos.ne', Real.log_div (by linarith) h2a_pos.ne']
      field_simp [ha_pos.ne']; ring
    linarith
  have htele : ∀ K : ℕ, ∑ a ∈ Icc 1 K,
      (Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1)) = Real.log (2 * (K : ℝ) + 1) :=
    fun K ↦ by
      induction K with
      | zero => simp
      | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]; push_cast; ring_nf
  calc ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹
      ≤ ∑ a ∈ Icc 1 (p / 2), (Real.log (2 * (a : ℝ) + 1) - Real.log (2 * (a : ℝ) - 1)) :=
        Finset.sum_le_sum fun a ha ↦ hstep (mem_Icc.mp ha).1
    _ = Real.log (2 * ((p / 2 : ℕ) : ℝ) + 1) := htele (p / 2)
    _ = Real.log p := congr_arg Real.log (by exact_mod_cast hodd)

private lemma norm_stdAddChar_zmod (d : ℕ) [NeZero d] (x : ZMod d) :
    ‖ZMod.stdAddChar x‖ = 1 := by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

private lemma norm_stdAddChar_sub_one {d : ℕ} [NeZero d] {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ d - 1) :
    ‖ZMod.stdAddChar (a : ZMod d) - 1‖ = 2 * Real.sin (Real.pi * a / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have had : (a : ℝ) < d := by exact_mod_cast (by omega : a < d)
  have hsin_pos : 0 < Real.sin (Real.pi * a / d) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr ha1)) hd_pos)
    ((div_lt_iff₀ hd_pos).mpr (by nlinarith [Real.pi_pos]))
  rw [show ZMod.stdAddChar (a : ZMod d) =
      Complex.exp (Complex.I * ((2 * (Real.pi * a / d) : ℝ) : ℂ)) by
    rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]; congr 1; push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * (Real.pi * ↑a / ↑d) / 2 = Real.pi * ↑a / ↑d by ring,
    Real.norm_of_nonneg (mul_pos zero_lt_two hsin_pos).le]

private lemma norm_sum_Ioc_stdAddChar_le_inv_sin {p a : ℕ} [NeZero p] (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 1) (A B : ℤ) :
    ‖∑ n ∈ Ioc A B, ZMod.stdAddChar ((n : ZMod p) * (a : ZMod p))‖ ≤
      (Real.sin (Real.pi * a / p))⁻¹ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hap : (a : ℝ) < p := by exact_mod_cast (by omega : a < p)
  have hsin_pos : 0 < Real.sin (Real.pi * a / p) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr ha1)) hp_pos)
    ((div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))
  by_cases hAB : B ≤ A
  · rw [Ioc_eq_empty_of_le hAB, sum_empty, norm_zero]; positivity
  · push Not at hAB; let N : ℕ := (B - A).toNat
    have hreindex : ∑ n ∈ Ioc A B, ZMod.stdAddChar ((n : ZMod p) * (a : ZMod p)) =
        ZMod.stdAddChar (((A + 1 : ℤ) : ZMod p) * (a : ZMod p)) *
          ∑ k ∈ range N, (ZMod.stdAddChar (a : ZMod p)) ^ k := by
      rw [mul_sum]; symm; refine sum_nbij (fun k : ℕ ↦ A + 1 + (k : ℤ))
        (fun k hk ↦ by simp only [mem_range, N] at hk; simp only [mem_Ioc]; omega)
        (fun _ _ _ _ h ↦ by dsimp at h; omega)
        (fun n hn ↦ by simp only [mem_coe, mem_Ioc] at hn; exact ⟨(n - (A + 1)).toNat,
          by simp only [mem_coe, mem_range, N]; omega, by dsimp; omega⟩)
        fun k _ ↦ by
          rw [show (((A + 1 + (k : ℤ) : ℤ) : ZMod p) * (a : ZMod p)) =
            ((A + 1 : ℤ) : ZMod p) * (a : ZMod p) + k • (a : ZMod p) by
              rw [nsmul_eq_mul]; push_cast; ring,
            AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
    have hea_ne : ZMod.stdAddChar (a : ZMod p) ≠ 1 := fun h1 ↦ by
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
      have := Nat.le_of_dvd ha1 ((ZMod.natCast_eq_zero_iff a p).mp (ZMod.injective_stdAddChar h1))
      omega
    rw [hreindex, norm_mul, norm_stdAddChar_zmod, one_mul, geom_sum_eq hea_ne, norm_div,
      norm_stdAddChar_sub_one (d := p) ha1 ha2]
    have hnum : ‖(ZMod.stdAddChar (a : ZMod p)) ^ N - 1‖ ≤ 2 := (norm_sub_le _ _).trans_eq
      (by rw [norm_pow, norm_stdAddChar_zmod, one_pow, norm_one]; norm_num)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [hsin_pos.ne'])

private lemma sum_Icc_inv_sin_prime_le_mul_log {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤ p * Real.log p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsp : Icc 1 (p - 1) = Icc 1 (p / 2) ∪ Icc (p / 2 + 1) (p - 1) := by
    ext a; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (p / 2)) (Icc (p / 2 + 1) (p - 1)) :=
    Finset.disjoint_left.mpr fun a h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega
  have hup : ∑ a ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ ≤
      ∑ b ∈ Icc 1 (p / 2), (Real.sin (Real.pi * b / p))⁻¹ := by
    rw [show ∑ a ∈ Icc (p / 2 + 1) (p - 1), (Real.sin (Real.pi * a / p))⁻¹ =
        ∑ b ∈ Icc 1 (p - 1 - p / 2), (Real.sin (Real.pi * b / p))⁻¹ from
      Finset.sum_nbij (p - ·) (fun a ha ↦ by simp only [mem_Icc] at ha ⊢; omega)
        (fun a₁ h₁ a₂ h₂ h ↦ by simp only [mem_coe, mem_Icc] at h₁ h₂; dsimp at h; omega)
        (fun b hb ↦ ⟨p - b, by simp only [mem_coe, mem_Icc] at hb ⊢; omega, by
          simp only [mem_coe, mem_Icc] at hb; dsimp; omega⟩)
        fun a ha ↦ by
          simp only [mem_Icc] at ha
          rw [show Real.pi * ((p - a : ℕ) : ℝ) / p = Real.pi - Real.pi * a / p by
            rw [Nat.cast_sub (by omega)]; field_simp, Real.sin_pi_sub]]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ by simp only [mem_Icc] at hb ⊢; omega) fun b hb _ ↦ ?_
    simp only [mem_Icc] at hb; have hbp : (b : ℝ) ≤ p := Nat.cast_le.mpr (by omega)
    exact inv_nonneg.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])))
  have hjord : ∑ a ∈ Icc 1 (p / 2), (Real.sin (Real.pi * a / p))⁻¹ ≤
      ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * a) := Finset.sum_le_sum fun a ha ↦ by
    simp only [mem_Icc] at ha; have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
    have h2ap : 2 * (a : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * a ≤ p)
    have hx2 : Real.pi * a / p ≤ Real.pi / 2 :=
      (div_le_div_iff₀ hp_pos two_pos).mpr (by nlinarith [Real.pi_pos])
    have hs : 2 * (a : ℝ) / p ≤ Real.sin (Real.pi * a / p) := by
      linarith [Real.mul_le_sin (by positivity) hx2,
        show 2 / Real.pi * (Real.pi * a / p) = 2 * (a : ℝ) / p by field_simp [Real.pi_ne_zero]]
    simpa only [inv_div] using inv_anti₀ (by positivity) hs
  calc ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹
      = (∑ a ∈ Icc 1 (p / 2), _) + ∑ a ∈ Icc (p / 2 + 1) (p - 1), _ := by
        rw [hsp, Finset.sum_union hdisj]
    _ ≤ 2 * ∑ a ∈ Icc 1 (p / 2), (p : ℝ) / (2 * a) := by linarith
    _ = (p : ℝ) * ∑ a ∈ Icc 1 (p / 2), (a : ℝ)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (p : ℝ) * Real.log p :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_half_prime_le_log hp hp3) hp_pos.le

private lemma isPrimitive_of_ne_one_of_prime {p : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero p := ⟨hp.ne_zero⟩; rw [isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with h1 | hp'
  · exact absurd (eq_one_iff_conductor_eq_one.mpr h1) hχ
  · exact hp'

/-- **Sharp prime-modulus Pólya–Vinogradov inequality on integer intervals**: for every prime $p$,
nonprincipal Dirichlet character $\chi \ne 1$ modulo $p$, and $A, B \in \mathbb{Z}$,
$\bigl\|\sum_{A < n \le B} \chi(n)\bigr\| \le \sqrt{p}\,\log p$. -/
theorem norm_sum_Ioc_le_sqrt_mul_log_of_prime {p : ℕ} (hp : p.Prime)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (A B : ℤ) :
    ‖∑ n ∈ Ioc A B, χ (n : ZMod p)‖ ≤ Real.sqrt p * Real.log p := by
  have hp3 : 3 ≤ p := three_le_of_prime_of_ne_one hp hχ
  have : NeZero p := ⟨hp.ne_zero⟩
  have hprim : χ.IsPrimitive := isPrimitive_of_ne_one_of_prime hp hχ
  let e : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hg_norm : ‖gaussSum χ⁻¹ e‖ = Real.sqrt p :=
    hprim.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar p)
  have hident : (∑ n ∈ Ioc A B, χ (n : ZMod p)) * gaussSum χ⁻¹ e = ∑ a ∈ Icc 1 (p - 1),
      χ⁻¹ (a : ZMod p) * ∑ n ∈ Ioc A B, e ((n : ZMod p) * (a : ZMod p)) := by
    calc (∑ n ∈ Ioc A B, χ (n : ZMod p)) * gaussSum χ⁻¹ e
        = ∑ n ∈ Ioc A B, ∑ x : ZMod p, χ⁻¹ x * e ((n : ZMod p) * x) := by
          rw [Finset.sum_mul]; refine sum_congr rfl fun n _ ↦ ?_
          have hgs := gaussSum_mulShift_of_isPrimitive e hprim.inv (n : ZMod p)
          rw [inv_inv] at hgs; simpa [gaussSum, AddChar.mulShift_apply] using hgs.symm
      _ = ∑ x : ZMod p, χ⁻¹ x * ∑ n ∈ Ioc A B, e ((n : ZMod p) * x) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ range p, χ⁻¹ (a : ZMod p) * ∑ n ∈ Ioc A B, e ((n : ZMod p) * (a : ZMod p)) :=
          Finset.sum_nbij ZMod.val (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
            (fun _ _ _ _ h ↦ ZMod.val_injective p h)
            (fun a ha ↦ ⟨(a : ZMod p), mem_coe.mpr (mem_univ _),
              ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp ha))⟩)
            fun _ _ ↦ by rw [ZMod.natCast_zmod_val]
      _ = _ := by
          rw [show range p = insert 0 (Icc 1 (p - 1)) by
              ext a; simp only [mem_range, mem_insert, mem_Icc]; omega,
            sum_insert (by simp), Nat.cast_zero, DirichletCharacter.map_zero' χ⁻¹ (by omega)]
          simp
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos))
  calc ‖∑ n ∈ Ioc A B, χ (n : ZMod p)‖ * Real.sqrt p
      = ‖(∑ n ∈ Ioc A B, χ (n : ZMod p)) * gaussSum χ⁻¹ e‖ := by rw [norm_mul, hg_norm]
    _ ≤ ∑ a ∈ Icc 1 (p - 1), (Real.sin (Real.pi * a / p))⁻¹ := by
        rw [hident]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
        rw [norm_mul]
        exact (mul_le_mul (DirichletCharacter.norm_le_one χ⁻¹ _)
          (norm_sum_Ioc_stdAddChar_le_inv_sin (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 A B)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ (p : ℝ) * Real.log p := sum_Icc_inv_sin_prime_le_mul_log hp hp3
    _ = Real.sqrt p * Real.log p * Real.sqrt p := by
        nth_rw 1 [← Real.mul_self_sqrt (Nat.cast_nonneg p)]; ring

end DirichletCharacter

namespace ZMod

/-! ### 2. Legendre Prefix Sums and Moving Interval Sums -/

section PartialSumDefs

variable {p : ℕ} [Fact p.Prime]

/-- The shifted Legendre symbol prefix sum
$\Psi_p(a, t) = \sum_{j=0}^{t} \chi_{\mathbb{F}_p}(a + j)$. -/
def legendrePartialSum (a : ZMod p) (t : ℕ) : ℤ :=
  ∑ j ∈ Icc 0 t, quadraticChar (ZMod p) (a + (j : ZMod p))

/-- Definitional formula for `ZMod.legendrePartialSum`. -/
theorem legendrePartialSum_def (a : ZMod p) (t : ℕ) :
    legendrePartialSum a t = ∑ j ∈ Icc 0 t, quadraticChar (ZMod p) (a + (j : ZMod p)) := rfl

/-- At $t = 0$, `ZMod.legendrePartialSum a 0` equals `quadraticChar (ZMod p) a`. -/
@[simp, grind =] theorem legendrePartialSum_zero (a : ZMod p) :
    legendrePartialSum a 0 = quadraticChar (ZMod p) a := by simp [legendrePartialSum_def]

/-- One-step recurrence for `ZMod.legendrePartialSum`. -/
theorem legendrePartialSum_succ (a : ZMod p) (t : ℕ) : legendrePartialSum a (t + 1) =
    legendrePartialSum a t + quadraticChar (ZMod p) (a + ((t + 1 : ℕ) : ZMod p)) := by
  rw [legendrePartialSum_def, sum_Icc_succ_top (Nat.zero_le (t + 1)), legendrePartialSum_def]

/-- Expression of `ZMod.legendrePartialSum a t` as a `Finset.range (t + 1)` sum. -/
theorem legendrePartialSum_eq_sum_range (a : ZMod p) (t : ℕ) :
    legendrePartialSum a t = ∑ j ∈ range (t + 1), quadraticChar (ZMod p) (a + (j : ZMod p)) := by
  rw [legendrePartialSum_def, Nat.range_succ_eq_Icc_zero]

/-- Bridge expressing `ZMod.legendrePartialSum a t` in terms of `legendreSym`. -/
theorem legendrePartialSum_eq_sum_legendreSym (a : ZMod p) (t : ℕ) :
    legendrePartialSum a t = ∑ j ∈ Icc 0 t, legendreSym p ((a.val + j : ℕ) : ℤ) := by
  rw [legendrePartialSum_def]
  exact sum_congr rfl fun j _ ↦ by
    rw [legendreSym, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]

/-- Difference of `ZMod.legendrePartialSum` at endpoints $t_1 \le t_2$. -/
theorem legendrePartialSum_sub_of_le (a : ZMod p) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    legendrePartialSum a t₂ - legendrePartialSum a t₁ =
      ∑ j ∈ Ioc t₁ t₂, quadraticChar (ZMod p) (a + (j : ZMod p)) := by
  have hsplit : Icc 0 t₂ = Icc 0 t₁ ∪ Ioc t₁ t₂ := by
    ext j; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 0 t₁) (Ioc t₁ t₂) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [legendrePartialSum_def, legendrePartialSum_def, hsplit, sum_union hdisj, add_sub_cancel_left]

/-- Adjacent values of `ZMod.legendrePartialSum` differ by at most $1$. -/
theorem abs_legendrePartialSum_succ_sub_le (a : ZMod p) (t : ℕ) :
    |legendrePartialSum a (t + 1) - legendrePartialSum a t| ≤ 1 := by
  rw [legendrePartialSum_succ, add_sub_cancel_left]
  set x : ZMod p := a + ((t + 1 : ℕ) : ZMod p)
  by_cases hx : x = 0; · simp [hx]
  · rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

/-- For every odd prime $p \ne 2$, `legendrePartialSum a (p - 1) = 0`. -/
theorem legendrePartialSum_pred_prime (hp : p ≠ 2) (a : ZMod p) :
    legendrePartialSum a (p - 1) = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [legendrePartialSum_def,
    show Icc 0 (p - 1) = range p by rw [← Nat.range_succ_eq_Icc_zero, Nat.sub_add_cancel hp_pos],
    show ∑ j ∈ range p, quadraticChar (ZMod p) (a + (j : ZMod p)) =
        ∑ x : ZMod p, quadraticChar (ZMod p) (Equiv.addLeft a x) from
      (sum_nbij ZMod.val (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
        (fun _ _ _ _ h ↦ ZMod.val_injective p h)
        (fun j hj ↦ ⟨(j : ZMod p), mem_coe.mpr (mem_univ _),
          ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp hj))⟩)
        fun _ _ ↦ by rw [Equiv.coe_addLeft, ZMod.natCast_zmod_val]).symm,
    Equiv.sum_comp (Equiv.addLeft a) (quadraticChar (ZMod p)), quadraticChar_sum_zero hchar]

/-- For every odd prime $p \ne 2$, `legendrePartialSum a (t + p) = legendrePartialSum a t`. -/
theorem legendrePartialSum_add_prime (hp : p ≠ 2) (a : ZMod p) (t : ℕ) :
    legendrePartialSum a (t + p) = legendrePartialSum a t := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hsub := legendrePartialSum_sub_of_le a (Nat.le_add_right t p)
  have hzero : ∑ j ∈ Ioc t (t + p), quadraticChar (ZMod p) (a + (j : ZMod p)) = 0 := by
    rw [show ∑ j ∈ Ioc t (t + p), quadraticChar (ZMod p) (a + (j : ZMod p)) =
        ∑ k ∈ range p, quadraticChar (ZMod p) (a + ((t + 1 : ℕ) : ZMod p) + (k : ZMod p)) from
      sum_nbij (fun j ↦ j - (t + 1))
        (fun j hj ↦ by simp only [mem_Ioc, mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [mem_coe, mem_Ioc] at hj₁ hj₂; dsimp at h; omega)
        (fun k hk ↦ ⟨t + 1 + k, by simp only [mem_coe, mem_range, mem_Ioc] at hk ⊢; omega,
          by dsimp; omega⟩)
        fun j hj ↦ by
          simp only [mem_Ioc] at hj
          nth_rw 1 [show j = t + 1 + (j - (t + 1)) by omega]; push_cast; ring_nf,
      show range p = Icc 0 (p - 1) by rw [← Nat.range_succ_eq_Icc_zero, Nat.sub_add_cancel hp_pos],
      ← legendrePartialSum_def]
    exact legendrePartialSum_pred_prime hp (a + ((t + 1 : ℕ) : ZMod p))
  linarith

/-- For every odd prime $p \ne 2$, `ZMod.legendrePartialSum a` is $p$-periodic. -/
theorem periodic_legendrePartialSum (hp : p ≠ 2) (a : ZMod p) :
    Function.Periodic (legendrePartialSum a) p := fun t ↦ legendrePartialSum_add_prime hp a t

/-- Periodicity reduction of `ZMod.legendrePartialSum` modulo an odd prime $p \ne 2$. -/
theorem legendrePartialSum_mod_prime (hp : p ≠ 2) (a : ZMod p) (t : ℕ) :
    legendrePartialSum a (t % p) = legendrePartialSum a t :=
  (periodic_legendrePartialSum hp a).map_mod_nat t

/-- Reflection symmetry at $a = 0$: $\Psi_p(0, p - 1 - t) = -\chi_{\mathbb{F}_p}(-1)\,\Psi_p(0, t)$
for $t < p$. -/
theorem legendrePartialSum_zero_pred_sub (hp : p ≠ 2) {t : ℕ} (ht : t < p) :
    legendrePartialSum (0 : ZMod p) (p - 1 - t) =
      -(quadraticChar (ZMod p) (-1)) * legendrePartialSum (0 : ZMod p) t := by
  have hfull : legendrePartialSum (0 : ZMod p) (p - 1) =
      legendrePartialSum (0 : ZMod p) (p - 1 - t) +
        ∑ j ∈ Ioc (p - 1 - t) (p - 1), quadraticChar (ZMod p) (j : ZMod p) := by
    have h := legendrePartialSum_sub_of_le (0 : ZMod p) (Nat.sub_le (p - 1) t)
    simp only [zero_add] at h; linarith
  rw [legendrePartialSum_pred_prime hp (0 : ZMod p)] at hfull
  have htail : ∑ j ∈ Ioc (p - 1 - t) (p - 1), quadraticChar (ZMod p) (j : ZMod p) =
      quadraticChar (ZMod p) (-1) * legendrePartialSum (0 : ZMod p) t := by
    have h0 : Icc 0 t = insert 0 (Icc 1 t) := by ext k; simp only [mem_Icc, mem_insert]; omega
    rw [show ∑ j ∈ Ioc (p - 1 - t) (p - 1), quadraticChar (ZMod p) (j : ZMod p) =
        ∑ k ∈ Icc 1 t, quadraticChar (ZMod p) (-(k : ZMod p)) from
      sum_nbij (fun j ↦ p - j) (fun j hj ↦ by simp only [mem_Ioc, mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [mem_coe, mem_Ioc] at hj₁ hj₂; dsimp at h; omega)
        (fun k hk ↦ ⟨p - k, by simp only [mem_coe, mem_Icc, mem_Ioc] at hk ⊢; omega,
          by simp only [mem_coe, mem_Icc] at hk; dsimp; omega⟩)
        fun j hj ↦ by
          simp only [mem_Ioc] at hj
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_neg],
      legendrePartialSum_def, h0, sum_insert (by simp), zero_add, Nat.cast_zero,
      MulChar.map_zero, zero_add, mul_sum]
    exact sum_congr rfl fun k _ ↦ by rw [zero_add, ← map_mul, neg_one_mul]
  linarith

/-- The moving Legendre interval sum $\Phi_p(u, L) = \sum_{t=0}^{L-1} \chi_{\mathbb{F}_p}(u - t)$.
-/
def legendreIntervalSum (u : ZMod p) (len : ℕ) : ℤ :=
  ∑ t ∈ range len, quadraticChar (ZMod p) (u - (t : ZMod p))

/-- Definitional formula for `ZMod.legendreIntervalSum`. -/
theorem legendreIntervalSum_def (u : ZMod p) (len : ℕ) :
    legendreIntervalSum u len = ∑ t ∈ range len, quadraticChar (ZMod p) (u - (t : ZMod p)) := rfl

/-- At length $0$, `ZMod.legendreIntervalSum u 0` vanishes. -/
@[simp, grind =] theorem legendreIntervalSum_zero (u : ZMod p) :
    legendreIntervalSum u 0 = 0 := by simp [legendreIntervalSum_def]

/-- One-step recurrence for `ZMod.legendreIntervalSum`. -/
theorem legendreIntervalSum_succ (u : ZMod p) (len : ℕ) : legendreIntervalSum u (len + 1) =
    legendreIntervalSum u len + quadraticChar (ZMod p) (u - (len : ZMod p)) := by
  rw [legendreIntervalSum_def, sum_range_succ, legendreIntervalSum_def]

/-- Conversion $\Phi_p(u, t + 1) = \Psi_p(u - t, t)$. -/
theorem legendreIntervalSum_succ_eq_legendrePartialSum (u : ZMod p) (t : ℕ) :
    legendreIntervalSum u (t + 1) = legendrePartialSum (u - (t : ZMod p)) t := by
  rw [legendreIntervalSum_def, legendrePartialSum_eq_sum_range]
  refine sum_nbij (fun k ↦ t - k) (fun k hk ↦ by simp only [mem_range] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [mem_coe, mem_range] at hk₁ hk₂; dsimp at h; omega)
    (fun j hj ↦ ⟨t - j, by simp only [mem_coe, mem_range] at hj ⊢; omega,
      by simp only [mem_coe, mem_range] at hj; dsimp; omega⟩)
    fun k hk ↦ by rw [Nat.cast_sub (by have := mem_range.mp hk; omega)]; congr 1; ring

/-- Conversion $\Psi_p(a, t) = \Phi_p(a + t, t + 1)$. -/
theorem legendrePartialSum_eq_legendreIntervalSum (a : ZMod p) (t : ℕ) :
    legendrePartialSum a t = legendreIntervalSum (a + (t : ZMod p)) (t + 1) := by
  rw [legendreIntervalSum_succ_eq_legendrePartialSum, add_sub_cancel_right]

/-- For an odd prime $p \ne 2$, `legendreIntervalSum u p = 0`. -/
theorem legendreIntervalSum_prime (hp : p ≠ 2) (u : ZMod p) : legendreIntervalSum u p = 0 := by
  rw [show legendreIntervalSum u p = legendreIntervalSum u ((p - 1) + 1) by
      rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos],
    legendreIntervalSum_succ_eq_legendrePartialSum, legendrePartialSum_pred_prime hp]

/-- For an odd prime $p \ne 2$, `ZMod.legendreIntervalSum u` is $p$-periodic in its length. -/
theorem legendreIntervalSum_add_prime (hp : p ≠ 2) (u : ZMod p) (len : ℕ) :
    legendreIntervalSum u (len + p) = legendreIntervalSum u len := by
  rw [legendreIntervalSum_def, add_comm len p, sum_range_add,
    ← legendreIntervalSum_def, legendreIntervalSum_prime hp, zero_add, legendreIntervalSum_def]
  exact sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, ZMod.natCast_self, zero_add]

end PartialSumDefs

/-! ### 3. Extremal Values, Range, and Discrete Interval Image -/

section RangeAndImage

variable {p : ℕ} [Fact p.Prime]

/-- Maximum value of $\Psi_p(a, t)$ over $0 \le t < p$. -/
def legendrePartialSumMax (a : ZMod p) : ℤ :=
  (range p).sup' (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero) (legendrePartialSum a)

/-- Minimum value of $\Psi_p(a, t)$ over $0 \le t < p$. -/
def legendrePartialSumMin (a : ZMod p) : ℤ :=
  (range p).inf' (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero) (legendrePartialSum a)

/-- Range $\max_{0 \le t < p} \Psi_p(a, t) - \min_{0 \le t < p} \Psi_p(a, t)$. -/
def legendrePartialSumRange (a : ZMod p) : ℕ :=
  (legendrePartialSumMax a - legendrePartialSumMin a).toNat

/-- Maximum absolute value $\max_{0 \le t < p} |\Psi_p(a, t)|$. -/
def legendrePartialSumMaxAbs (a : ZMod p) : ℕ :=
  (range p).sup' (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero)
    (fun t ↦ (legendrePartialSum a t).natAbs)

/-- Definitional formula for `ZMod.legendrePartialSumMax`. -/
theorem legendrePartialSumMax_def (a : ZMod p) : legendrePartialSumMax a =
    (range p).sup' (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero)
      (legendrePartialSum a) := rfl

/-- Definitional formula for `ZMod.legendrePartialSumMin`. -/
theorem legendrePartialSumMin_def (a : ZMod p) : legendrePartialSumMin a =
    (range p).inf' (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero)
      (legendrePartialSum a) := rfl

/-- Definitional formula for `ZMod.legendrePartialSumRange`. -/
theorem legendrePartialSumRange_def (a : ZMod p) :
    legendrePartialSumRange a = (legendrePartialSumMax a - legendrePartialSumMin a).toNat := rfl

/-- Definitional formula for `ZMod.legendrePartialSumMaxAbs`. -/
theorem legendrePartialSumMaxAbs_def (a : ZMod p) : legendrePartialSumMaxAbs a =
    (range p).sup' (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero)
      (fun t ↦ (legendrePartialSum a t).natAbs) := rfl

/-- Lower bound `legendrePartialSumMin a ≤ legendrePartialSum a t` for $t < p$. -/
theorem legendrePartialSumMin_le_of_lt (a : ZMod p) {t : ℕ} (ht : t < p) :
    legendrePartialSumMin a ≤ legendrePartialSum a t := inf'_le _ (mem_range.mpr ht)

/-- Upper bound `legendrePartialSum a t ≤ legendrePartialSumMax a` for $t < p$. -/
theorem le_legendrePartialSumMax_of_lt (a : ZMod p) {t : ℕ} (ht : t < p) :
    legendrePartialSum a t ≤ legendrePartialSumMax a := le_sup' _ (mem_range.mpr ht)

/-- Global lower bound `legendrePartialSumMin a ≤ legendrePartialSum a t` for $p \ne 2$. -/
theorem legendrePartialSumMin_le (hp : p ≠ 2) (a : ZMod p) (t : ℕ) :
    legendrePartialSumMin a ≤ legendrePartialSum a t :=
  (legendrePartialSum_mod_prime hp a t) ▸
    legendrePartialSumMin_le_of_lt a (Nat.mod_lt t (Fact.out : p.Prime).pos)

/-- Global upper bound `legendrePartialSum a t ≤ legendrePartialSumMax a` for $p \ne 2$. -/
theorem le_legendrePartialSumMax (hp : p ≠ 2) (a : ZMod p) (t : ℕ) :
    legendrePartialSum a t ≤ legendrePartialSumMax a :=
  (legendrePartialSum_mod_prime hp a t) ▸
    le_legendrePartialSumMax_of_lt a (Nat.mod_lt t (Fact.out : p.Prime).pos)

/-- There exists $t < p$ attaining `ZMod.legendrePartialSumMax a`. -/
theorem exists_lt_legendrePartialSum_eq_max (a : ZMod p) :
    ∃ t < p, legendrePartialSum a t = legendrePartialSumMax a :=
  let ⟨t, ht, hmax⟩ := exists_mem_eq_sup'
    (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero) (legendrePartialSum a)
  ⟨t, mem_range.mp ht, hmax.symm⟩

/-- There exists $t < p$ attaining `ZMod.legendrePartialSumMin a`. -/
theorem exists_lt_legendrePartialSum_eq_min (a : ZMod p) :
    ∃ t < p, legendrePartialSum a t = legendrePartialSumMin a :=
  let ⟨t, ht, hmin⟩ := exists_mem_eq_inf'
    (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero) (legendrePartialSum a)
  ⟨t, mem_range.mp ht, hmin.symm⟩

/-- For an odd prime $p \ne 2$, `legendrePartialSumMin a ≤ 0`. -/
theorem legendrePartialSumMin_le_zero (hp : p ≠ 2) (a : ZMod p) :
    legendrePartialSumMin a ≤ 0 :=
  (legendrePartialSum_pred_prime hp a) ▸
    legendrePartialSumMin_le_of_lt a (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)

/-- For an odd prime $p \ne 2$, `0 ≤ legendrePartialSumMax a`. -/
theorem zero_le_legendrePartialSumMax (hp : p ≠ 2) (a : ZMod p) :
    0 ≤ legendrePartialSumMax a :=
  (legendrePartialSum_pred_prime hp a) ▸
    le_legendrePartialSumMax_of_lt a (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)

/-- Always `legendrePartialSumMin a ≤ legendrePartialSumMax a`. -/
theorem legendrePartialSumMin_le_legendrePartialSumMax (a : ZMod p) :
    legendrePartialSumMin a ≤ legendrePartialSumMax a :=
  (legendrePartialSumMin_le_of_lt a (Fact.out : p.Prime).pos).trans
    (le_legendrePartialSumMax_of_lt a (Fact.out : p.Prime).pos)

/-- Integer cast of `ZMod.legendrePartialSumRange a`. -/
theorem coe_legendrePartialSumRange (a : ZMod p) :
    (legendrePartialSumRange a : ℤ) = legendrePartialSumMax a - legendrePartialSumMin a :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (legendrePartialSumMin_le_legendrePartialSumMax a))

/-- Bound `(legendrePartialSum a t).natAbs ≤ legendrePartialSumMaxAbs a` for $t < p$. -/
theorem natAbs_legendrePartialSum_le_maxAbs_of_lt (a : ZMod p) {t : ℕ} (ht : t < p) :
    (legendrePartialSum a t).natAbs ≤ legendrePartialSumMaxAbs a :=
  le_sup' (fun k ↦ (legendrePartialSum a k).natAbs) (mem_range.mpr ht)

/-- Global bound `(legendrePartialSum a t).natAbs ≤ legendrePartialSumMaxAbs a` for $p \ne 2$. -/
theorem natAbs_legendrePartialSum_le_maxAbs (hp : p ≠ 2) (a : ZMod p) (t : ℕ) :
    (legendrePartialSum a t).natAbs ≤ legendrePartialSumMaxAbs a :=
  (legendrePartialSum_mod_prime hp a t) ▸
    natAbs_legendrePartialSum_le_maxAbs_of_lt a (Nat.mod_lt t (Fact.out : p.Prime).pos)

/-- There exists $t < p$ attaining `ZMod.legendrePartialSumMaxAbs a`. -/
theorem exists_lt_natAbs_legendrePartialSum_eq_maxAbs (a : ZMod p) :
    ∃ t < p, (legendrePartialSum a t).natAbs = legendrePartialSumMaxAbs a :=
  let ⟨t, ht, hmax⟩ := exists_mem_eq_sup'
    (nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero)
    (fun k ↦ (legendrePartialSum a k).natAbs)
  ⟨t, mem_range.mp ht, hmax.symm⟩

/-- Range-to-modulus comparison `legendrePartialSumRange a ≤ 2 * legendrePartialSumMaxAbs a`. -/
theorem legendrePartialSumRange_le_two_mul_maxAbs (a : ZMod p) :
    legendrePartialSumRange a ≤ 2 * legendrePartialSumMaxAbs a := by
  obtain ⟨tmax, hmax_lt, hmax⟩ := exists_lt_legendrePartialSum_eq_max a
  obtain ⟨tmin, hmin_lt, hmin⟩ := exists_lt_legendrePartialSum_eq_min a
  have h1 : legendrePartialSumMax a ≤ (legendrePartialSumMaxAbs a : ℤ) :=
    hmax ▸ Int.le_natAbs.trans
      (Int.ofNat_le.mpr (natAbs_legendrePartialSum_le_maxAbs_of_lt a hmax_lt))
  have h2 : -(legendrePartialSumMaxAbs a : ℤ) ≤ legendrePartialSumMin a := by
    rw [← hmin]; have habs := natAbs_legendrePartialSum_le_maxAbs_of_lt a hmin_lt; omega
  have hcoe := coe_legendrePartialSumRange a; omega

private lemma discrete_ivt {f : ℕ → ℤ} (hf : ∀ n : ℕ, |f (n + 1) - f n| ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) {z : ℤ} (hmz : f m ≤ z) (hzn : z ≤ f n) :
    ∃ k, m ≤ k ∧ k ≤ n ∧ f k = z := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    exact ⟨0, hm0.le, le_rfl, le_antisymm (hm0 ▸ hmz) hzn⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact ⟨_, le_rfl, le_rfl, le_antisymm hmz hzn⟩
    · by_cases hzn' : z ≤ f n
      · obtain ⟨k, hmk, hkn, hfk⟩ := ih (by omega) hzn'
        exact ⟨k, hmk, hkn.trans (Nat.le_succ n), hfk⟩
      · have hstep := abs_le.mp (hf n); exact ⟨n + 1, hmn, le_rfl, by omega⟩

/-- **Interval image theorem**: for every odd prime $p \ne 2$ and every
$a \in \mathbb{Z}/p\mathbb{Z}$, the image of `ZMod.legendrePartialSum a` on $\{0, \dots, p - 1\}$
equals `Finset.Icc (legendrePartialSumMin a) (legendrePartialSumMax a)`. -/
theorem image_legendrePartialSum_range_eq_Icc (hp : p ≠ 2) (a : ZMod p) :
    (range p).image (legendrePartialSum a) =
      Icc (legendrePartialSumMin a) (legendrePartialSumMax a) := by
  ext z; simp only [mem_image, mem_range, mem_Icc]; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨legendrePartialSumMin_le_of_lt a ht, le_legendrePartialSumMax_of_lt a ht⟩
  · rintro ⟨hmin_le, hle_max⟩
    obtain ⟨tmin, _, hmin⟩ := exists_lt_legendrePartialSum_eq_min a
    obtain ⟨tmax, _, hmax⟩ := exists_lt_legendrePartialSum_eq_max a
    by_cases hle : tmin ≤ tmax
    · obtain ⟨k, _, _, hfk⟩ := discrete_ivt (abs_legendrePartialSum_succ_sub_le a) hle
        (hmin ▸ hmin_le) (hmax ▸ hle_max)
      exact ⟨k % p, Nat.mod_lt k (Fact.out : p.Prime).pos, by rwa [legendrePartialSum_mod_prime hp]⟩
    · have hmax' : legendrePartialSum a (tmax + p) = legendrePartialSumMax a := by
        rw [legendrePartialSum_add_prime hp, hmax]
      obtain ⟨k, _, _, hfk⟩ := discrete_ivt (abs_legendrePartialSum_succ_sub_le a) (by omega)
        (hmin ▸ hmin_le) (hmax' ▸ hle_max)
      exact ⟨k % p, Nat.mod_lt k (Fact.out : p.Prime).pos, by rwa [legendrePartialSum_mod_prime hp]⟩

/-- Cardinality of the image $\{\Psi_p(a, t) \mid 0 \le t < p\}$ equals
`legendrePartialSumRange a + 1`. -/
theorem card_image_legendrePartialSum_range (hp : p ≠ 2) (a : ZMod p) :
    ((range p).image (legendrePartialSum a)).card = legendrePartialSumRange a + 1 := by
  rw [image_legendrePartialSum_range_eq_Icc hp a, Int.card_Icc]
  have hcoe := coe_legendrePartialSumRange a; omega

end RangeAndImage

/-! ### 4. Exact Discrete Fourier Transform and Exact Variance Identity -/

section DFTAndVariance

variable {p : ℕ} [Fact p.Prime]

/-- Empirical mean $\overline{\Psi}_p(a) = \frac{1}{p}\sum_{t=0}^{p-1} \Psi_p(a, t)$. -/
noncomputable def legendrePartialSumMean (a : ZMod p) : ℝ :=
  (∑ t ∈ range p, (legendrePartialSum a t : ℝ)) / p

/-- Definitional formula for `ZMod.legendrePartialSumMean`. -/
theorem legendrePartialSumMean_def (a : ZMod p) :
    legendrePartialSumMean a = (∑ t ∈ range p, (legendrePartialSum a t : ℝ)) / p := rfl

/-- Variance $\frac{1}{p}\sum_{t=0}^{p-1} (\Psi_p(a, t) - \overline{\Psi}_p(a))^2$. -/
noncomputable def legendrePartialSumVariance (a : ZMod p) : ℝ :=
  (∑ t ∈ range p, ((legendrePartialSum a t : ℝ) - legendrePartialSumMean a) ^ 2) / p

/-- Definitional formula for `ZMod.legendrePartialSumVariance`. -/
theorem legendrePartialSumVariance_def (a : ZMod p) : legendrePartialSumVariance a =
    (∑ t ∈ range p, ((legendrePartialSum a t : ℝ) - legendrePartialSumMean a) ^ 2) / p := rfl

/-- At $k = 0$, the DFT of $j \mapsto \chi_{\mathbb{F}_p}(a + j)$ vanishes for $p \ne 2$. -/
theorem dft_quadraticChar_add_zero (hp : p ≠ 2) (a : ZMod p) :
    ZMod.dft (fun j : ZMod p ↦ (quadraticChar (ZMod p) (a + j) : ℂ)) 0 = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [ZMod.dft_apply_zero]
  change ∑ j : ZMod p, (fun y : ZMod p ↦ (quadraticChar (ZMod p) y : ℂ)) (Equiv.addLeft a j) = 0
  rw [Equiv.sum_comp (Equiv.addLeft a) (fun y : ZMod p ↦ (quadraticChar (ZMod p) y : ℂ)),
    ← Int.cast_sum, quadraticChar_sum_zero hchar, Int.cast_zero]

/-- Exact DFT of $j \mapsto \chi_{\mathbb{F}_p}(a + j)$ at every nonzero frequency $k \ne 0$:
$\mathcal{F}(\chi_{\mathbb{F}_p}(a + \cdot))(k) = e_p(ak)\,\chi_{\mathbb{F}_p}(-k)\,
i^{\frac{p-1}{2}\bmod 2}\sqrt{p}$. -/
theorem dft_quadraticChar_add_of_ne_zero (hp : p ≠ 2) (a : ZMod p) {k : ZMod p} (hk : k ≠ 0) :
    ZMod.dft (fun j : ZMod p ↦ (quadraticChar (ZMod p) (a + j) : ℂ)) k =
      ZMod.stdAddChar (a * k) * (quadraticChar (ZMod p) (-k) : ℂ) *
        Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) := by
  rw [ZMod.dft_apply]
  have hterm (j : ZMod p) : ZMod.stdAddChar (-(j * k)) • (quadraticChar (ZMod p) (a + j) : ℂ) =
      ZMod.stdAddChar (a * k) *
        ((quadraticChar (ZMod p) (a + j) : ℂ) * ZMod.stdAddChar (-((a + j) * k))) := by
    calc ZMod.stdAddChar (-(j * k)) • (quadraticChar (ZMod p) (a + j) : ℂ)
        = (quadraticChar (ZMod p) (a + j) : ℂ) * ZMod.stdAddChar (-(j * k)) := by
          rw [smul_eq_mul, mul_comm]
      _ = (quadraticChar (ZMod p) (a + j) : ℂ) *
            (ZMod.stdAddChar (a * k) * ZMod.stdAddChar (-((a + j) * k))) := by
          rw [← AddChar.map_add_eq_mul]; congr 2; ring
      _ = _ := by ring
  simp_rw [hterm, ← mul_sum]
  change ZMod.stdAddChar (a * k) * ∑ j : ZMod p,
    (fun y : ZMod p ↦ (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar (-(y * k)))
      (Equiv.addLeft a j) = _
  rw [Equiv.sum_comp (Equiv.addLeft a)
    (fun y : ZMod p ↦ (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar (-(y * k)))]
  let c : ℤ := ((-k).val : ℤ); have hc_cast : (c : ZMod p) = -k := by simp [c]
  have hc_ne : (c : ZMod p) ≠ 0 := hc_cast ▸ neg_ne_zero.mpr hk
  have hsum : (∑ y : ZMod p, (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar (-(y * k))) =
      ∑ y : ZMod p, (legendreSym p y.val : ℂ) * ZMod.stdAddChar ((c : ZMod p) * y) :=
    sum_congr rfl fun y _ ↦ by
      have hy : (legendreSym p y.val : ℂ) = (quadraticChar (ZMod p) y : ℂ) := by
        congr 1; change quadraticChar (ZMod p) ((y.val : ℤ) : ZMod p) = _
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hy, hc_cast, neg_mul, mul_comm k y]
  rw [hsum, ZMod.sum_legendreSym_mul_stdAddChar_prime_eq hp hc_ne]
  have hleg : (legendreSym p c : ℂ) = (quadraticChar (ZMod p) (-k) : ℂ) := by
    change ((quadraticChar (ZMod p) (c : ZMod p) : ℤ) : ℂ) = _; rw [hc_cast]
  rw [hleg]; ring

/-- Every nonzero Fourier mode of $j \mapsto \chi_{\mathbb{F}_p}(a + j)$ has norm $\sqrt{p}$. -/
theorem norm_dft_quadraticChar_add_of_ne_zero (hp : p ≠ 2) (a : ZMod p) {k : ZMod p}
    (hk : k ≠ 0) :
    ‖ZMod.dft (fun j : ZMod p ↦ (quadraticChar (ZMod p) (a + j) : ℂ)) k‖ = Real.sqrt p := by
  rw [dft_quadraticChar_add_of_ne_zero hp a hk, norm_mul, norm_mul, norm_mul,
    ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, Complex.norm_intCast, Complex.norm_pow,
    Complex.norm_I, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hquad : ‖(quadraticChar (ZMod p) (-k) : ℝ)‖ = 1 := by
    rw [Real.norm_eq_abs, ← Int.cast_abs]
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr hk) with h | h <;> simp [h]
  rw [Real.norm_eq_abs] at hquad; rw [hquad, one_mul]

/-- Circular backward-difference identity on $\mathbb{Z}/p\mathbb{Z}$:
$\Psi_p(a, \tilde{t}) - \Psi_p(a, \widetilde{t - 1}) = \chi_{\mathbb{F}_p}(a + t)$. -/
theorem legendrePartialSum_val_sub_sub_one (hp : p ≠ 2) (a t : ZMod p) :
    legendrePartialSum a t.val - legendrePartialSum a (t - 1).val =
      quadraticChar (ZMod p) (a + t) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  by_cases ht : t = 0
  · subst ht
    have hneg1 : (0 - 1 : ZMod p).val = p - 1 := by
      rw [show (0 - 1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) by
        rw [Nat.cast_sub hp_pos, ZMod.natCast_self, zero_sub, zero_sub, Nat.cast_one],
        ZMod.val_natCast_of_lt (Nat.sub_lt hp_pos Nat.one_pos)]
    rw [ZMod.val_zero, legendrePartialSum_zero, add_zero, hneg1,
      legendrePartialSum_pred_prime hp a, sub_zero]
  · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero fun h0 ↦ ht (by
      rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero])
    have ht_lt : t.val < p := ZMod.val_lt t
    set m : ℕ := t.val - 1; have htv : t.val = m + 1 := (Nat.sub_add_cancel ht_pos).symm
    have htm : (t - 1).val = m := by
      rw [show t - 1 = (m : ZMod p) by
        rw [← ZMod.natCast_zmod_val t, htv, Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
        ZMod.val_natCast_of_lt (by omega)]
    rw [htv, htm, legendrePartialSum_succ, add_sub_cancel_left, ← htv, ZMod.natCast_zmod_val]

private lemma dft_backward_diff {N : ℕ} [NeZero N] (A : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun t : ZMod N ↦ A t - A (t - 1)) k =
      (1 - ZMod.stdAddChar (-k)) * ZMod.dft A k := by
  simp_rw [ZMod.dft_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
  have hshift : ∑ t : ZMod N, ZMod.stdAddChar (-(t * k)) * A (t - 1) =
      ZMod.stdAddChar (-k) * ∑ u : ZMod N, ZMod.stdAddChar (-(u * k)) * A u := by
    rw [mul_sum]; refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) _).symm.trans ?_
    refine sum_congr rfl fun u _ ↦ ?_; simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
  rw [hshift, one_sub_mul]

/-- Frequency-domain backward-difference identity for $\Psi_p(a, \cdot)$:
$(1 - e_p(-k))\,\mathcal{F}(\Psi_p(a, \widetilde{\cdot}))(k) =
\mathcal{F}(\chi_{\mathbb{F}_p}(a + \cdot))(k)$. -/
theorem one_sub_stdAddChar_mul_dft_legendrePartialSum (hp : p ≠ 2) (a k : ZMod p) :
    (1 - ZMod.stdAddChar (-k)) *
        ZMod.dft (fun t : ZMod p ↦ (legendrePartialSum a t.val : ℂ)) k =
      ZMod.dft (fun j : ZMod p ↦ (quadraticChar (ZMod p) (a + j) : ℂ)) k := by
  rw [← dft_backward_diff]; refine congrArg (fun f ↦ ZMod.dft f k) (funext fun t ↦ ?_)
  exact_mod_cast legendrePartialSum_val_sub_sub_one hp a t

/-- Exact squared norm of every nonzero Fourier mode of $\Psi_p(a, \cdot)$: for $1 \le m \le p - 1$,
$\|\mathcal{F}(\Psi_p(a, \widetilde{\cdot}))(m)\|^2 = \frac{p}{4\sin^2(\pi m / p)}$. -/
theorem norm_dft_legendrePartialSum_sq_of_ne_zero (hp : p ≠ 2) (a : ZMod p) {m : ℕ}
    (hm1 : 1 ≤ m) (hmp : m ≤ p - 1) :
    ‖ZMod.dft (fun t : ZMod p ↦ (legendrePartialSum a t.val : ℂ)) (m : ZMod p)‖ ^ 2 =
      (p : ℝ) / (4 * Real.sin (Real.pi * m / p) ^ 2) := by
  have hk0 : (m : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd hm1 ((ZMod.natCast_eq_zero_iff m p).mp h0); omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hmp_lt : (m : ℝ) < p := by exact_mod_cast (by omega : m < p)
  have hsin_pos : 0 < Real.sin (Real.pi * m / p) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hm1)) hp_pos)
    ((div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos]))
  have hnorm_diff : ‖1 - ZMod.stdAddChar (-(m : ZMod p))‖ = 2 * Real.sin (Real.pi * m / p) := by
    have hunit : ZMod.stdAddChar (-(m : ZMod p)) * ZMod.stdAddChar (m : ZMod p) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
    have hmul : 1 - ZMod.stdAddChar (-(m : ZMod p)) =
        ZMod.stdAddChar (-(m : ZMod p)) * (ZMod.stdAddChar (m : ZMod p) - 1) := by
      linear_combination -hunit
    rw [hmul, norm_mul, DirichletCharacter.norm_stdAddChar_zmod, one_mul,
      DirichletCharacter.norm_stdAddChar_sub_one (d := p) hm1 hmp]
  have hid := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2)
    (one_sub_stdAddChar_mul_dft_legendrePartialSum hp a (m : ZMod p))
  rw [norm_mul, mul_pow, hnorm_diff, norm_dft_quadraticChar_add_of_ne_zero hp a hk0,
    Real.sq_sqrt (Nat.cast_nonneg p)] at hid
  rw [eq_div_iff_mul_eq (by positivity)]; linear_combination hid

private lemma sum_range_natCast_mul_two (n : ℕ) :
    2 * ∑ j ∈ range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with | zero => simp | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_natCast_sq_mul_six (n : ℕ) :
    6 * ∑ j ∈ range n, (j : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with | zero => simp | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_sq_centered (n : ℕ) :
    ∑ j ∈ range n, ((j : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  have hpt (j : ℕ) : ((j : ℝ) - ((n : ℝ) - 1) / 2) ^ 2 =
      (j : ℝ) ^ 2 - ((n : ℝ) - 1) * (j : ℝ) + (((n : ℝ) - 1) / 2) ^ 2 := by ring
  rw [sum_congr rfl fun j _ ↦ hpt j, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul]
  linear_combination (2 * sum_range_natCast_sq_mul_six n -
    6 * ((n : ℝ) - 1) * sum_range_natCast_mul_two n) / 12

private lemma sum_zmod_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) [NeZero N] :
    ∑ t : ZMod N, f t.val = ∑ t ∈ range N, f t :=
  sum_nbij ZMod.val (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h ↦ ZMod.val_injective N h)
    (fun j hj ↦ ⟨(j : ZMod N), mem_coe.mpr (mem_univ _),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp hj))⟩) fun _ _ ↦ rfl

private lemma dft_sawtooth_norm_sq {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    let g : ZMod N → ℂ := fun t ↦ (t.val : ℂ) - ((N : ℂ) - 1) / 2
    ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 * ‖ZMod.dft g k‖ ^ 2 = (N : ℝ) ^ 2 := by
  intro g; have hN_pos : 0 < N := NeZero.pos N
  have hdiff : ∀ t : ZMod N, g t - g (t - 1) = 1 - (if t = 0 then (N : ℂ) else 0) := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp only [g, ZMod.val_zero, Nat.cast_zero, ↓reduceIte,
        show (0 - 1 : ZMod N).val = N - 1 by
          rw [show (0 - 1 : ZMod N) = ((N - 1 : ℕ) : ZMod N) by
              rw [Nat.cast_sub hN_pos, ZMod.natCast_self, zero_sub, zero_sub, Nat.cast_one],
            ZMod.val_natCast_of_lt (Nat.sub_lt hN_pos Nat.one_pos)],
        Nat.cast_sub hN_pos, Nat.cast_one]; ring
    · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero fun h0 ↦ ht (by
        rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero])
      have ht_lt : t.val < N := ZMod.val_lt t; set m : ℕ := t.val - 1
      have htv : t.val = m + 1 := (Nat.sub_add_cancel ht_pos).symm
      have htm : (t - 1).val = m := by
        rw [show t - 1 = (m : ZMod N) by
          rw [← ZMod.natCast_zmod_val t, htv, Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
          ZMod.val_natCast_of_lt (by omega)]
      simp only [g, htv, htm, ht, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
  have hdft_diff : ZMod.dft (fun t : ZMod N ↦ g t - g (t - 1)) k = -(N : ℂ) := by
    simp_rw [hdiff, ZMod.dft_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
    rw [show ∑ t : ZMod N, ZMod.stdAddChar (-(t * k)) * 1 = 0 by
        simp_rw [mul_one, show ∀ t : ZMod N, -(t * k) = t * (-k) from fun _ ↦ by ring]
        rw [AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar N),
          ite_eq_right_iff.mpr fun h ↦ absurd (neg_eq_zero.mp h) hk, Nat.cast_zero],
      Finset.sum_eq_single (0 : ZMod N) (fun t _ ht0 ↦ by simp [ht0])
        (fun h ↦ absurd (mem_univ _) h)]
    simp
  have hid := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) ((dft_backward_diff g k).symm.trans hdft_diff)
  rwa [norm_mul, mul_pow, norm_neg, Complex.norm_natCast] at hid

private lemma sum_norm_dft_sq {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.dft Φ k‖ ^ 2 = (N : ℝ) * ∑ t : ZMod N, ‖Φ t‖ ^ 2 := by
  have hconj (z : ZMod N) : starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
    rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
      ZMod.stdAddChar_apply]
  have hC : (∑ k : ZMod N, (‖ZMod.dft Φ k‖ ^ 2 : ℂ)) =
      (N : ℂ) * ∑ t : ZMod N, (‖Φ t‖ ^ 2 : ℂ) := by
    simp_rw [fun z : ℂ ↦ (Complex.mul_conj' z).symm, ZMod.dft_apply, smul_eq_mul, map_sum,
      map_mul, hconj, neg_neg, sum_mul]
    calc ∑ k : ZMod N, ∑ t : ZMod N, ZMod.stdAddChar (-(t * k)) * Φ t *
            ∑ u : ZMod N, ZMod.stdAddChar (u * k) * starRingEnd ℂ (Φ u)
        = ∑ t : ZMod N, ∑ u : ZMod N, ∑ k : ZMod N,
            Φ t * starRingEnd ℂ (Φ u) * ZMod.stdAddChar (k * (u - t)) := by
          simp_rw [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun t _ ↦ sum_comm.trans (sum_congr rfl fun u _ ↦
            sum_congr rfl fun k _ ↦ ?_)
          rw [show ZMod.stdAddChar (-(t * k)) * Φ t * (ZMod.stdAddChar (u * k) *
              starRingEnd ℂ (Φ u)) = Φ t * starRingEnd ℂ (Φ u) *
              (ZMod.stdAddChar (-(t * k)) * ZMod.stdAddChar (u * k)) by ring,
            ← AddChar.map_add_eq_mul]; congr 3; ring
      _ = ∑ t : ZMod N, ∑ u : ZMod N,
            Φ t * starRingEnd ℂ (Φ u) * (if u - t = 0 then (N : ℂ) else 0) :=
          sum_congr rfl fun t _ ↦ sum_congr rfl fun u _ ↦ by
            rw [← mul_sum, AddChar.sum_mulShift (u - t) (ZMod.isPrimitive_stdAddChar N), ZMod.card,
              Nat.cast_ite, Nat.cast_zero]
      _ = (N : ℂ) * ∑ t : ZMod N, Φ t * starRingEnd ℂ (Φ t) := by
          rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_eq_single t]
          · simp [mul_comm]
          · intro u _ hut; simp [sub_ne_zero.mpr hut]
          · intro h; exact absurd (mem_univ t) h
  exact_mod_cast hC

private lemma dft_legendre_centered_zero (a : ZMod p) :
    ZMod.dft (fun t : ZMod p ↦
      (legendrePartialSum a t.val : ℂ) - ((legendrePartialSumMean a : ℝ) : ℂ)) 0 = 0 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [ZMod.dft_apply_zero]
  simp only [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [sum_zmod_eq_sum_range (fun t ↦ (legendrePartialSum a t : ℂ)) p,
    legendrePartialSumMean_def, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    show (∑ x ∈ range p, ((legendrePartialSum a x : ℝ) : ℂ)) =
      ∑ x ∈ range p, (legendrePartialSum a x : ℂ) from sum_congr rfl fun _ _ ↦ by simp,
    mul_div_cancel₀ _ hp_ne, sub_self]

private lemma dft_sub_const_of_ne_zero {N : ℕ} [NeZero N] (A : ZMod N → ℂ) (μ : ℂ)
    {k : ZMod N} (hk : k ≠ 0) : ZMod.dft (fun t : ZMod N ↦ A t - μ) k = ZMod.dft A k := by
  have hconst0 : ZMod.dft (fun _ : ZMod N ↦ μ) k = 0 := by
    rw [ZMod.dft_apply]
    have hpt (t : ZMod N) : ZMod.stdAddChar (-(t * k)) • μ = μ * ZMod.stdAddChar (t * (-k)) := by
      rw [smul_eq_mul, mul_comm]; congr 2; ring
    simp_rw [hpt]; rw [← mul_sum, AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar N),
      ite_eq_right_iff.mpr fun h ↦ absurd (neg_eq_zero.mp h) hk, Nat.cast_zero, mul_zero]
  rw [show (fun t : ZMod N ↦ A t - μ) = A - fun _ ↦ μ from rfl,
    map_sub ZMod.dft A (fun _ ↦ μ), Pi.sub_apply, hconst0, sub_zero]

private lemma sum_norm_centered_legendre_eq (a : ZMod p) :
    ∑ t : ZMod p,
        ‖(legendrePartialSum a t.val : ℂ) - ((legendrePartialSumMean a : ℝ) : ℂ)‖ ^ 2 =
      ∑ t ∈ range p, ((legendrePartialSum a t : ℝ) - legendrePartialSumMean a) ^ 2 := by
  rw [← sum_zmod_eq_sum_range
    (fun t ↦ ((legendrePartialSum a t : ℝ) - legendrePartialSumMean a) ^ 2) p]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [show (legendrePartialSum a t.val : ℂ) - ((legendrePartialSumMean a : ℝ) : ℂ) =
    (((legendrePartialSum a t.val : ℝ) - legendrePartialSumMean a : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Exact shift-invariant DFT variance identity (unnormalized sum form)**: for every odd prime
$p \ne 2$ and every shift $a \in \mathbb{Z}/p\mathbb{Z}$,
$\sum_{t=0}^{p-1} (\Psi_p(a, t) - \overline{\Psi}_p(a))^2 = \frac{p^2 - 1}{12}$. -/
theorem sum_sq_legendrePartialSum_sub_mean (hp : p ≠ 2) (a : ZMod p) :
    ∑ t ∈ range p, ((legendrePartialSum a t : ℝ) - legendrePartialSumMean a) ^ 2 =
      ((p : ℝ) ^ 2 - 1) / 12 := by
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fact.out : p.Prime).pos).ne'
  let μ : ℂ := ((legendrePartialSumMean a : ℝ) : ℂ)
  let A : ZMod p → ℂ := fun t ↦ (legendrePartialSum a t.val : ℂ)
  let A₀ : ZMod p → ℂ := fun t ↦ A t - μ
  let g : ZMod p → ℂ := fun t ↦ (t.val : ℂ) - ((p : ℂ) - 1) / 2
  have hg_zero : ZMod.dft g 0 = 0 := by
    rw [ZMod.dft_apply_zero, sum_zmod_eq_sum_range (fun t ↦ (t : ℂ) - ((p : ℂ) - 1) / 2) p,
      show (∑ t ∈ range p, ((t : ℂ) - ((p : ℂ) - 1) / 2)) =
        ((∑ t ∈ range p, ((t : ℝ) - ((p : ℝ) - 1) / 2) : ℝ) : ℂ) by
          rw [Complex.ofReal_sum]; exact sum_congr rfl fun _ _ ↦ by push_cast; rfl,
      show ∑ j ∈ range p, ((j : ℝ) - ((p : ℝ) - 1) / 2) = 0 by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
        linear_combination sum_range_natCast_mul_two p / 2, Complex.ofReal_zero]
  have hmode : ∀ k : ZMod p, (p : ℝ) * ‖ZMod.dft A₀ k‖ ^ 2 = ‖ZMod.dft g k‖ ^ 2 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; rw [dft_legendre_centered_zero a, hg_zero, norm_zero, sq, mul_zero, mul_zero]
    · have hdiff_ne : 1 - ZMod.stdAddChar (-k) ≠ 0 := fun h0 ↦ by
        have h1 : ZMod.stdAddChar (-k) = (1 : ℂ) := (sub_eq_zero.mp h0).symm
        rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
        exact hk (neg_eq_zero.mp (ZMod.injective_stdAddChar h1))
      have hA_id := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2)
        (one_sub_stdAddChar_mul_dft_legendrePartialSum hp a k)
      rw [norm_mul, mul_pow, norm_dft_quadraticChar_add_of_ne_zero hp a hk,
        Real.sq_sqrt (Nat.cast_nonneg p), ← dft_sub_const_of_ne_zero A μ hk] at hA_id
      have hcomb : ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 * ((p : ℝ) * ‖ZMod.dft A₀ k‖ ^ 2) =
          ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 * ‖ZMod.dft g k‖ ^ 2 := by
        calc ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 * ((p : ℝ) * ‖ZMod.dft A₀ k‖ ^ 2)
            = (p : ℝ) * (‖1 - ZMod.stdAddChar (-k)‖ ^ 2 * ‖ZMod.dft A₀ k‖ ^ 2) := by ring
          _ = (p : ℝ) ^ 2 := by rw [hA_id, sq]
          _ = ‖1 - ZMod.stdAddChar (-k)‖ ^ 2 * ‖ZMod.dft g k‖ ^ 2 := (dft_sawtooth_norm_sq hk).symm
      exact mul_left_cancel₀ (pow_pos (norm_pos_iff.mpr hdiff_ne) 2).ne' hcomb
  have hparseval : (p : ℝ) * ((p : ℝ) * ∑ t : ZMod p, ‖A₀ t‖ ^ 2) =
      (p : ℝ) * ∑ t : ZMod p, ‖g t‖ ^ 2 := by
    calc (p : ℝ) * ((p : ℝ) * ∑ t : ZMod p, ‖A₀ t‖ ^ 2)
        = (p : ℝ) * ∑ k : ZMod p, ‖ZMod.dft A₀ k‖ ^ 2 := by rw [sum_norm_dft_sq]
      _ = ∑ k : ZMod p, (p : ℝ) * ‖ZMod.dft A₀ k‖ ^ 2 := mul_sum _ _ _
      _ = ∑ k : ZMod p, ‖ZMod.dft g k‖ ^ 2 := sum_congr rfl fun k _ ↦ hmode k
      _ = (p : ℝ) * ∑ t : ZMod p, ‖g t‖ ^ 2 := sum_norm_dft_sq g
  have hL2 := mul_left_cancel₀ hp_ne hparseval
  have hRHS : ∑ t : ZMod p, ‖g t‖ ^ 2 = (p : ℝ) * ((p : ℝ) ^ 2 - 1) / 12 := by
    calc ∑ t : ZMod p, ‖g t‖ ^ 2
        = ∑ t : ZMod p, ((t.val : ℝ) - ((p : ℝ) - 1) / 2) ^ 2 := sum_congr rfl fun t _ ↦ by
          have hg : g t = (((t.val : ℝ) - ((p : ℝ) - 1) / 2 : ℝ) : ℂ) := by
            simp only [g]; push_cast; rfl
          rw [hg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = _ := by
          rw [sum_zmod_eq_sum_range (fun t ↦ ((t : ℝ) - ((p : ℝ) - 1) / 2) ^ 2) p,
            sum_range_sq_centered p]
  rw [sum_norm_centered_legendre_eq a, hRHS] at hL2; exact mul_left_cancel₀ hp_ne (by linarith)

/-- **Exact shift-invariant DFT variance identity**: for every odd prime $p \ne 2$ and every
$a \in \mathbb{Z}/p\mathbb{Z}$,
`legendrePartialSumVariance a = ((p : ℝ) ^ 2 - 1) / (12 * p)`. -/
theorem legendrePartialSumVariance_eq (hp : p ≠ 2) (a : ZMod p) :
    legendrePartialSumVariance a = ((p : ℝ) ^ 2 - 1) / (12 * p) := by
  rw [legendrePartialSumVariance_def, sum_sq_legendrePartialSum_sub_mean hp a]; ring

/-- Exact trigonometric cosecant-squared sum evaluation: for every odd prime $p \ne 2$,
$\sum_{m=1}^{p-1} \frac{1}{4\sin^2(\pi m / p)} = \frac{p^2 - 1}{12}$. -/
theorem sum_inv_four_mul_sin_sq_eq (hp : p ≠ 2) :
    ∑ m ∈ Icc 1 (p - 1), (4 * Real.sin (Real.pi * m / p) ^ 2)⁻¹ = ((p : ℝ) ^ 2 - 1) / 12 := by
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fact.out : p.Prime).pos).ne'
  let a : ZMod p := 0; let μ : ℂ := ((legendrePartialSumMean a : ℝ) : ℂ)
  let A : ZMod p → ℂ := fun t ↦ (legendrePartialSum a t.val : ℂ)
  let A₀ : ZMod p → ℂ := fun t ↦ A t - μ
  have hsum_modes : ∑ k : ZMod p, ‖ZMod.dft A₀ k‖ ^ 2 =
      (p : ℝ) * ∑ m ∈ Icc 1 (p - 1), (4 * Real.sin (Real.pi * m / p) ^ 2)⁻¹ := by
    rw [show ∑ k : ZMod p, ‖ZMod.dft A₀ k‖ ^ 2 = ∑ m ∈ range p, ‖ZMod.dft A₀ (m : ZMod p)‖ ^ 2 by
        simpa [ZMod.natCast_zmod_val] using
          (sum_zmod_eq_sum_range (fun m ↦ ‖ZMod.dft A₀ (m : ZMod p)‖ ^ 2) p),
      show range p = insert 0 (Icc 1 (p - 1)) by
        have hp_pos := (Fact.out : p.Prime).pos
        ext m; simp only [mem_range, mem_insert, mem_Icc]; omega,
      sum_insert (by simp), Nat.cast_zero, dft_legendre_centered_zero a, norm_zero, sq, mul_zero,
      zero_add, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_; simp only [mem_Icc] at hm
    have hk0 : (m : ZMod p) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd hm.1 ((ZMod.natCast_eq_zero_iff m p).mp h0); omega
    rw [dft_sub_const_of_ne_zero A μ hk0, norm_dft_legendrePartialSum_sq_of_ne_zero hp a hm.1 hm.2,
      div_eq_mul_inv]
  have hparseval : (p : ℝ) * ∑ m ∈ Icc 1 (p - 1), (4 * Real.sin (Real.pi * m / p) ^ 2)⁻¹ =
      (p : ℝ) * ((p : ℝ) ^ 2 - 1) / 12 := by
    rw [← hsum_modes, sum_norm_dft_sq A₀, sum_norm_centered_legendre_eq a,
      sum_sq_legendrePartialSum_sub_mean hp a]; ring
  exact mul_left_cancel₀ hp_ne (by linarith)

end DFTAndVariance

/-! ### 5. Sárközy–Sokolovskiĭ Lower Bounds and Pólya–Vinogradov Upper Bounds -/

section RangeBounds

variable {p : ℕ} [Fact p.Prime]

private lemma sum_sq_sub_mean_le_sum_sq_const (x : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (c : ℝ) :
    let μ := (∑ t ∈ range n, x t) / n
    ∑ t ∈ range n, (x t - μ) ^ 2 ≤ ∑ t ∈ range n, (x t - c) ^ 2 := by
  intro μ; have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hzero : ∑ t ∈ range n, (x t - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; dsimp [μ]; field_simp; ring
  have hdev (t : ℕ) : (x t - c) ^ 2 = (x t - μ) ^ 2 + 2 * (μ - c) * (x t - μ) + (μ - c) ^ 2 := by
    ring
  simp_rw [hdev, sum_add_distrib, ← mul_sum, hzero, mul_zero, add_zero, sum_const, card_range,
    nsmul_eq_mul]
  linarith [show 0 ≤ (n : ℝ) * (μ - c) ^ 2 by positivity]

/-- Variance lower bound on the squared range: $(p^2 - 1)/(3 p) \le \mathrm{range}^2$. -/
theorem div_le_sq_legendrePartialSumRange (hp : p ≠ 2) (a : ZMod p) :
    ((p : ℝ) ^ 2 - 1) / (3 * p) ≤ (legendrePartialSumRange a : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let mid : ℝ := ((legendrePartialSumMax a : ℝ) + (legendrePartialSumMin a : ℝ)) / 2
  have hvar := sum_sq_sub_mean_le_sum_sq_const
    (fun t ↦ (legendrePartialSum a t : ℝ)) p (Fact.out : p.Prime).pos mid
  change ∑ t ∈ range p, ((legendrePartialSum a t : ℝ) - legendrePartialSumMean a) ^ 2 ≤ _ at hvar
  rw [sum_sq_legendrePartialSum_sub_mean hp a] at hvar
  have hpt : ∑ t ∈ range p, ((legendrePartialSum a t : ℝ) - mid) ^ 2 ≤
      (p : ℝ) * ((legendrePartialSumRange a : ℝ) / 2) ^ 2 := by
    calc ∑ t ∈ range p, ((legendrePartialSum a t : ℝ) - mid) ^ 2
        ≤ ∑ _t ∈ range p, ((legendrePartialSumRange a : ℝ) / 2) ^ 2 := sum_le_sum fun t ht ↦ by
          have ht' := mem_range.mp ht
          have hmin : (legendrePartialSumMin a : ℝ) ≤ (legendrePartialSum a t : ℝ) := by
            exact_mod_cast legendrePartialSumMin_le_of_lt a ht'
          have hmax : (legendrePartialSum a t : ℝ) ≤ (legendrePartialSumMax a : ℝ) := by
            exact_mod_cast le_legendrePartialSumMax_of_lt a ht'
          have hcoe : (legendrePartialSumRange a : ℝ) = (legendrePartialSumMax a : ℝ) -
              (legendrePartialSumMin a : ℝ) := by exact_mod_cast coe_legendrePartialSumRange a
          have habs : |(legendrePartialSum a t : ℝ) - mid| ≤ (legendrePartialSumRange a : ℝ) / 2 :=
            abs_le.mpr ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
          nlinarith [sq_abs ((legendrePartialSum a t : ℝ) - mid),
            abs_nonneg ((legendrePartialSum a t : ℝ) - mid)]
      _ = (p : ℝ) * ((legendrePartialSumRange a : ℝ) / 2) ^ 2 := by simp
  have hineq := hvar.trans hpt; rw [div_le_iff₀ (by positivity)]; nlinarith

/-- Sharp variance square-root lower bound: $\sqrt{(p^2 - 1)/(3p)} \le \mathrm{range}$. -/
theorem sqrt_div_le_legendrePartialSumRange (hp : p ≠ 2) (a : ZMod p) :
    Real.sqrt (((p : ℝ) ^ 2 - 1) / (3 * p)) ≤ (legendrePartialSumRange a : ℝ) := by
  have h := Real.sqrt_le_sqrt (div_le_sq_legendrePartialSumRange hp a)
  rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h

/-- Constant-$\tfrac{1}{2}$ lower bound: $\sqrt{p} / 2 \le \mathrm{range}$ for $p \ne 2$. -/
theorem sqrt_div_two_le_legendrePartialSumRange (hp : p ≠ 2) (a : ZMod p) :
    Real.sqrt p / 2 ≤ (legendrePartialSumRange a : ℝ) := by
  have hp_real : (3 : ℝ) ≤ p := by
    have := (Fact.out : p.Prime).two_le; exact_mod_cast (by omega : 3 ≤ p)
  have hle : (p : ℝ) / 4 ≤ ((p : ℝ) ^ 2 - 1) / (3 * p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [show Real.sqrt p / 2 = Real.sqrt ((p : ℝ) / 4) by
    rw [Real.sqrt_div (Nat.cast_nonneg p), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]]
  exact (Real.sqrt_le_sqrt hle).trans (sqrt_div_le_legendrePartialSumRange hp a)

/-- **Sárközy–Sokolovskiĭ lower bound on the prefix-sum range**:
$\frac{\sqrt{p}}{2\pi} \le \mathrm{range}(\Psi_p(a, \cdot))$ for $p \ne 2$. -/
theorem sqrt_div_two_pi_le_legendrePartialSumRange (hp : p ≠ 2) (a : ZMod p) :
    Real.sqrt p / (2 * Real.pi) ≤ (legendrePartialSumRange a : ℝ) :=
  (div_le_div_of_nonneg_left (Real.sqrt_nonneg p) zero_lt_two
    (by linarith [Real.two_le_pi])).trans (sqrt_div_two_le_legendrePartialSumRange hp a)

/-- **Sárközy–Sokolovskiĭ lower bound on the maximum modulus**:
$\frac{\sqrt{p}}{2\pi} \le \max_{0 \le t < p} |\Psi_p(a, t)|$ for $p \ne 2$. -/
theorem sqrt_div_two_pi_le_legendrePartialSumMaxAbs (hp : p ≠ 2) (a : ZMod p) :
    Real.sqrt p / (2 * Real.pi) ≤ (legendrePartialSumMaxAbs a : ℝ) := by
  have hrange : (legendrePartialSumRange a : ℝ) ≤ 2 * (legendrePartialSumMaxAbs a : ℝ) := by
    exact_mod_cast legendrePartialSumRange_le_two_mul_maxAbs a
  have h1 : Real.sqrt p / 4 ≤ (legendrePartialSumMaxAbs a : ℝ) := by
    linarith [sqrt_div_two_le_legendrePartialSumRange hp a]
  exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg p) (by norm_num)
    (by linarith [Real.two_le_pi])).trans h1

/-- Existential Sárközy–Sokolovskiĭ witness: $\exists t < p, \frac{\sqrt{p}}{2\pi} \le
|\Psi_p(a, t)|$. -/
theorem exists_lt_sqrt_div_two_pi_le_abs_legendrePartialSum (hp : p ≠ 2) (a : ZMod p) :
    ∃ t < p, Real.sqrt p / (2 * Real.pi) ≤ |(legendrePartialSum a t : ℝ)| := by
  obtain ⟨t, ht, hmax⟩ := exists_lt_natAbs_legendrePartialSum_eq_maxAbs a; refine ⟨t, ht, ?_⟩
  rw [show |(legendrePartialSum a t : ℝ)| = (legendrePartialSumMaxAbs a : ℝ) by
    rw [← hmax, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]]
  exact sqrt_div_two_pi_le_legendrePartialSumMaxAbs hp a

/-- **Sharp prime-modulus Pólya–Vinogradov inequality for the quadratic character**:
$\bigl|\sum_{A < n \le B} \chi_{\mathbb{F}_p}(n)\bigr| \le \sqrt{p}\,\log p$. -/
theorem abs_sum_Ioc_quadraticChar_le_sqrt_mul_log (hp : p ≠ 2) (A B : ℤ) :
    |∑ n ∈ Ioc A B, (quadraticChar (ZMod p) (n : ZMod p) : ℝ)| ≤ Real.sqrt p * Real.log p := by
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hpv := DirichletCharacter.norm_sum_Ioc_le_sqrt_mul_log_of_prime Fact.out
    (DirichletCharacter.quadraticChar_ringHomComp_ne_one
      (R := ℂ) (by rw [ringChar.eq_zero]; norm_num) hp) A B
  rw [show ∑ n ∈ Ioc A B, χ (n : ZMod p) =
      ((∑ n ∈ Ioc A B, (quadraticChar (ZMod p) (n : ZMod p) : ℝ) : ℝ) : ℂ) by
    rw [Complex.ofReal_sum]; exact sum_congr rfl fun n _ ↦ by simp [χ],
    Complex.norm_real, Real.norm_eq_abs] at hpv
  exact hpv

private lemma zmod_add_natCast_eq_intCast (a : ZMod p) (j : ℕ) :
    a + (j : ZMod p) = (((a.val : ℤ) + (j : ℤ) : ℤ) : ZMod p) := by
  rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma sum_Ioc_add_quadraticChar_eq (a : ZMod p) (u v : ℕ) :
    (∑ j ∈ Ioc u v, (quadraticChar (ZMod p) (a + (j : ZMod p)) : ℝ)) =
      ∑ n ∈ Ioc ((a.val : ℤ) + (u : ℤ)) ((a.val : ℤ) + (v : ℤ)),
        (quadraticChar (ZMod p) (n : ZMod p) : ℝ) :=
  sum_nbij (fun j : ℕ ↦ (a.val : ℤ) + (j : ℤ))
    (fun j hj ↦ by simp only [mem_Ioc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun n hn ↦ by simp only [mem_coe, mem_Ioc] at hn; exact ⟨(n - (a.val : ℤ)).toNat,
      by simp only [mem_coe, mem_Ioc]; omega, by dsimp; omega⟩)
    fun j _ ↦ by rw [zmod_add_natCast_eq_intCast]

/-- **Pólya–Vinogradov upper bound for `ZMod.legendrePartialSum`**:
$|\Psi_p(a, t)| \le \sqrt{p}\,\log p$. -/
theorem abs_legendrePartialSum_le_sqrt_mul_log (hp : p ≠ 2) (a : ZMod p) (t : ℕ) :
    |(legendrePartialSum a t : ℝ)| ≤ Real.sqrt p * Real.log p := by
  rw [← legendrePartialSum_mod_prime hp a t]; set r : ℕ := t % p
  rw [show (legendrePartialSum a r : ℝ) = ∑ n ∈ Ioc ((a.val : ℤ) - 1) ((a.val : ℤ) + (r : ℤ)),
      (quadraticChar (ZMod p) (n : ZMod p) : ℝ) by
    rw [legendrePartialSum_def, Int.cast_sum]
    refine sum_nbij (fun j : ℕ ↦ (a.val : ℤ) + (j : ℤ))
      (fun j hj ↦ by simp only [mem_Icc, mem_Ioc] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun n hn ↦ by simp only [mem_coe, mem_Ioc] at hn; exact ⟨(n - (a.val : ℤ)).toNat,
        by simp only [mem_coe, mem_Icc]; omega, by dsimp; omega⟩)
      fun j _ ↦ by rw [zmod_add_natCast_eq_intCast]]
  exact abs_sum_Ioc_quadraticChar_le_sqrt_mul_log hp _ _

/-- **Pólya–Vinogradov upper bound on `ZMod.legendrePartialSumMaxAbs`**:
`legendrePartialSumMaxAbs a ≤ Real.sqrt p * Real.log p`. -/
theorem legendrePartialSumMaxAbs_le_sqrt_mul_log (hp : p ≠ 2) (a : ZMod p) :
    (legendrePartialSumMaxAbs a : ℝ) ≤ Real.sqrt p * Real.log p := by
  obtain ⟨t, _, hmax⟩ := exists_lt_natAbs_legendrePartialSum_eq_maxAbs a
  rw [show (legendrePartialSumMaxAbs a : ℝ) = |(legendrePartialSum a t : ℝ)| by
    rw [← hmax, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]]
  exact abs_legendrePartialSum_le_sqrt_mul_log hp a t

/-- **Pólya–Vinogradov upper bound on `ZMod.legendrePartialSumRange`**:
`legendrePartialSumRange a ≤ Real.sqrt p * Real.log p`. -/
theorem legendrePartialSumRange_le_sqrt_mul_log (hp : p ≠ 2) (a : ZMod p) :
    (legendrePartialSumRange a : ℝ) ≤ Real.sqrt p * Real.log p := by
  obtain ⟨tmax, _, hmax⟩ := exists_lt_legendrePartialSum_eq_max a
  obtain ⟨tmin, _, hmin⟩ := exists_lt_legendrePartialSum_eq_min a
  rw [show (legendrePartialSumRange a : ℝ) =
      (legendrePartialSum a tmax : ℝ) - (legendrePartialSum a tmin : ℝ) by
    rw [hmax, hmin]; exact_mod_cast coe_legendrePartialSumRange a]
  rcases le_total tmin tmax with hle | hle
  · rw [show (legendrePartialSum a tmax : ℝ) - (legendrePartialSum a tmin : ℝ) =
        ∑ n ∈ Ioc ((a.val : ℤ) + tmin) ((a.val : ℤ) + tmax),
          (quadraticChar (ZMod p) (n : ZMod p) : ℝ) by
      rw [show (legendrePartialSum a tmax : ℝ) - (legendrePartialSum a tmin : ℝ) =
        ((legendrePartialSum a tmax - legendrePartialSum a tmin : ℤ) : ℝ) by push_cast; rfl,
        legendrePartialSum_sub_of_le a hle, Int.cast_sum, sum_Ioc_add_quadraticChar_eq]]
    exact (le_abs_self _).trans (abs_sum_Ioc_quadraticChar_le_sqrt_mul_log hp _ _)
  · rw [show (legendrePartialSum a tmax : ℝ) - (legendrePartialSum a tmin : ℝ) =
        -(∑ n ∈ Ioc ((a.val : ℤ) + tmax) ((a.val : ℤ) + tmin),
          (quadraticChar (ZMod p) (n : ZMod p) : ℝ)) by
      rw [show (legendrePartialSum a tmax : ℝ) - (legendrePartialSum a tmin : ℝ) =
        -((legendrePartialSum a tmin - legendrePartialSum a tmax : ℤ) : ℝ) by push_cast; ring,
        legendrePartialSum_sub_of_le a hle, Int.cast_sum, sum_Ioc_add_quadraticChar_eq]]
    exact (neg_le_abs _).trans (abs_sum_Ioc_quadraticChar_le_sqrt_mul_log hp _ _)

/-- **Pólya–Vinogradov upper bound for moving Legendre interval sums**:
$|\Phi_p(u, L)| \le \sqrt{p}\,\log p$. -/
theorem abs_legendreIntervalSum_le_sqrt_mul_log (hp : p ≠ 2) (u : ZMod p) (len : ℕ) :
    |(legendreIntervalSum u len : ℝ)| ≤ Real.sqrt p * Real.log p := by
  rcases eq_or_ne len 0 with rfl | hlen
  · simp only [legendreIntervalSum_zero, Int.cast_zero, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.log_nonneg (Nat.one_le_cast.mpr (Fact.out : p.Prime).pos))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hlen
    rw [legendreIntervalSum_succ_eq_legendrePartialSum]
    exact abs_legendrePartialSum_le_sqrt_mul_log hp _ k

/-- **Two-sided interval and range theorem**: for every odd prime $p \ne 2$ and every shift
$a \in \mathbb{Z}/p\mathbb{Z}$, the image is `Finset.Icc (legendrePartialSumMin a)
(legendrePartialSumMax a)` with $\frac{\sqrt{p}}{2\pi} \le \mathrm{range} \le \sqrt{p}\,\log p$. -/
theorem legendrePartialSum_image_and_range_bounds (hp : p ≠ 2) (a : ZMod p) :
    (range p).image (legendrePartialSum a) =
        Icc (legendrePartialSumMin a) (legendrePartialSumMax a) ∧
      Real.sqrt p / (2 * Real.pi) ≤ (legendrePartialSumRange a : ℝ) ∧
      (legendrePartialSumRange a : ℝ) ≤ Real.sqrt p * Real.log p :=
  ⟨image_legendrePartialSum_range_eq_Icc hp a, sqrt_div_two_pi_le_legendrePartialSumRange hp a,
    legendrePartialSumRange_le_sqrt_mul_log hp a⟩

/-- Sharpness at $p = 2$: `legendrePartialSum (0 : ZMod 2) 1 = 1 ≠ 0`. -/
theorem legendrePartialSum_zero_one_zmod_two :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    legendrePartialSum (0 : ZMod 2) 1 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; dsimp only
  rw [legendrePartialSum_succ, legendrePartialSum_zero, zero_add, Nat.cast_one,
    MulChar.map_zero, MulChar.map_one, zero_add]

/-- Sharpness at $p = 2$: $\sqrt{2}\,\log 2 < 1 = \mathrm{range}(\Psi_2(0, \cdot))$. -/
theorem sqrt_two_mul_log_two_lt_legendrePartialSumRange :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Real.sqrt 2 * Real.log 2 < (legendrePartialSumRange (0 : ZMod 2) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; dsimp only
  have hmax : legendrePartialSumMax (0 : ZMod 2) = 1 := le_antisymm
    (sup'_le _ _ fun t ht ↦ by have := mem_range.mp ht; interval_cases t <;> simp [
      legendrePartialSum_zero_one_zmod_two])
    (legendrePartialSum_zero_one_zmod_two ▸ le_sup' (legendrePartialSum 0) (by simp))
  have hmin : legendrePartialSumMin (0 : ZMod 2) = 0 := le_antisymm
    ((by simp : legendrePartialSum (0 : ZMod 2) 0 = 0) ▸
      inf'_le (legendrePartialSum 0) (by simp))
    (le_inf' _ _ fun t ht ↦ by have := mem_range.mp ht; interval_cases t <;> simp [
      legendrePartialSum_zero_one_zmod_two])
  rw [show legendrePartialSumRange (0 : ZMod 2) = 1 by
    rw [legendrePartialSumRange_def, hmax, hmin]; decide, Nat.cast_one]
  have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsq : (Real.sqrt 2 * Real.log 2) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; nlinarith [Real.log_pos one_lt_two]
  nlinarith [mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.log_pos one_lt_two)]

end RangeBounds

/-! ### 6. Height Fibers, Pigeonhole Lower Bound, and Prefix Sum Recurrence Conjecture -/

private lemma not_sq_zmod_small : ¬ IsSquare (2 : ZMod 5) ∧ ¬ IsSquare (3 : ZMod 5) ∧
    ¬ IsSquare (3 : ZMod 7) ∧ ¬ IsSquare (5 : ZMod 7) ∧ ¬ IsSquare (6 : ZMod 7) :=
  ⟨by rintro ⟨y, hy⟩; revert y; decide, by rintro ⟨y, hy⟩; revert y; decide,
   by rintro ⟨y, hy⟩; revert y; decide, by rintro ⟨y, hy⟩; revert y; decide,
   by rintro ⟨y, hy⟩; revert y; decide⟩

section PrefixSumRecurrence

variable {p : ℕ} [Fact p.Prime]

/-- The fiber of indices $t \in \{0, \dots, p - 1\}$ at which $\Psi_p(a, t) = h$. -/
def legendrePartialSumFiber (a : ZMod p) (h : ℤ) : Finset ℕ :=
  (range p).filter fun t ↦ legendrePartialSum a t = h

/-- Definitional formula for `ZMod.legendrePartialSumFiber`. -/
theorem legendrePartialSumFiber_def (a : ZMod p) (h : ℤ) :
    legendrePartialSumFiber a h = (range p).filter fun t ↦ legendrePartialSum a t = h := rfl

/-- Membership characterization for `ZMod.legendrePartialSumFiber`. -/
@[simp, grind =] theorem mem_legendrePartialSumFiber_iff (a : ZMod p) (h : ℤ) (t : ℕ) :
    t ∈ legendrePartialSumFiber a h ↔ t < p ∧ legendrePartialSum a t = h := by
  simp [legendrePartialSumFiber_def]

/-- For an odd prime $p \ne 2$, $p - 1 \in \mathrm{fiber}_p(a, 0)$. -/
theorem prime_sub_one_mem_legendrePartialSumFiber_zero (hp : p ≠ 2) (a : ZMod p) :
    p - 1 ∈ legendrePartialSumFiber a 0 := (mem_legendrePartialSumFiber_iff a 0 (p - 1)).mpr
  ⟨Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos, legendrePartialSum_pred_prime hp a⟩

/-- For an odd prime $p \ne 2$, `1 ≤ (legendrePartialSumFiber a 0).card`. -/
theorem one_le_card_legendrePartialSumFiber_zero (hp : p ≠ 2) (a : ZMod p) :
    1 ≤ (legendrePartialSumFiber a 0).card :=
  Finset.card_pos.mpr ⟨p - 1, prime_sub_one_mem_legendrePartialSumFiber_zero hp a⟩

/-- At shift $a = 0$, $0 \in \mathrm{fiber}_p(0, 0)$. -/
theorem zero_mem_legendrePartialSumFiber_zero :
    (0 : ℕ) ∈ legendrePartialSumFiber (0 : ZMod p) 0 :=
  (mem_legendrePartialSumFiber_iff (0 : ZMod p) 0 0).mpr ⟨(Fact.out : p.Prime).pos, by simp⟩

/-- At shift $a = 0$ and $p \ne 2$, `2 ≤ (legendrePartialSumFiber 0 0).card`. -/
theorem two_le_card_legendrePartialSumFiber_zero_at_zero (hp : p ≠ 2) :
    2 ≤ (legendrePartialSumFiber (0 : ZMod p) 0).card := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hsub : ({0, p - 1} : Finset ℕ) ⊆ legendrePartialSumFiber (0 : ZMod p) 0 := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact zero_mem_legendrePartialSumFiber_zero
    · exact prime_sub_one_mem_legendrePartialSumFiber_zero hp 0
  exact (card_pair (by omega : (0 : ℕ) ≠ p - 1)).symm.trans_le (card_le_card hsub)

/-- **Pigeonhole multiplicity bound in terms of the range**:
$p \le (\mathrm{range}(\Psi_p(a, \cdot)) + 1) \cdot |\mathrm{fiber}_p(a, h)|$ for some $h$. -/
theorem exists_card_legendrePartialSumFiber_ge_div_range (hp : p ≠ 2) (a : ZMod p) :
    ∃ h ∈ Icc (legendrePartialSumMin a) (legendrePartialSumMax a), (p : ℝ) ≤
      ((legendrePartialSumRange a : ℝ) + 1) * ((legendrePartialSumFiber a h).card : ℝ) := by
  let S : Finset ℤ := Icc (legendrePartialSumMin a) (legendrePartialSumMax a)
  have hS_ne : S.Nonempty := ⟨legendrePartialSumMin a,
    mem_Icc.mpr ⟨le_rfl, legendrePartialSumMin_le_legendrePartialSumMax a⟩⟩
  have hpart : p = ∑ h ∈ S, (legendrePartialSumFiber a h).card := by
    simpa [card_range, legendrePartialSumFiber_def] using card_eq_sum_card_fiberwise
      (s := range p) (t := S) (f := legendrePartialSum a) fun t ht ↦ mem_Icc.mpr
        ⟨legendrePartialSumMin_le_of_lt a (mem_range.mp ht),
          le_legendrePartialSumMax_of_lt a (mem_range.mp ht)⟩
  have hScard : S.card = legendrePartialSumRange a + 1 := by
    rw [← card_image_legendrePartialSum_range hp a, image_legendrePartialSum_range_eq_Icc hp a]
  obtain ⟨h, hh, hmax⟩ := exists_mem_eq_sup' hS_ne (fun y : ℤ ↦ (legendrePartialSumFiber a y).card)
  refine ⟨h, hh, ?_⟩
  have hle : p ≤ S.card * (legendrePartialSumFiber a h).card := by
    calc p = ∑ y ∈ S, (legendrePartialSumFiber a y).card := hpart
      _ ≤ ∑ _y ∈ S, (legendrePartialSumFiber a h).card := sum_le_sum fun y hy ↦
          hmax ▸ le_sup' (fun y : ℤ ↦ (legendrePartialSumFiber a y).card) hy
      _ = S.card * (legendrePartialSumFiber a h).card := by simp
  rw [hScard] at hle; exact_mod_cast hle

/-- **Unconditional pigeonhole multiplicity lower bound**:
$\exists h \in \mathbb{Z}, \frac{p}{\sqrt{p}\,\log p + 1} \le |\mathrm{fiber}_p(a, h)|$. -/
theorem exists_card_legendrePartialSumFiber_ge_div_polyaVinogradov (hp : p ≠ 2) (a : ZMod p) :
    ∃ h : ℤ,
      (p : ℝ) / (Real.sqrt p * Real.log p + 1) ≤ ((legendrePartialSumFiber a h).card : ℝ) := by
  obtain ⟨h, _, hle⟩ := exists_card_legendrePartialSumFiber_ge_div_range hp a; refine ⟨h, ?_⟩
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr (Fact.out : p.Prime).pos)
  rw [div_le_iff₀ (by positivity)]
  have hpv := legendrePartialSumRange_le_sqrt_mul_log hp a
  have hcard_nn : (0 : ℝ) ≤ (legendrePartialSumFiber a h).card := Nat.cast_nonneg _
  nlinarith

/-- **Prefix Sum Recurrence Conjecture** (open problem): there exist $A, C > 0$ such that
$|\mathrm{fiber}_p(a, 0)| \le C\sqrt{p}\,(\log p)^A$ for every prime $p > 3$ and $a \in
\mathbb{Z}/p\mathbb{Z}$. -/
def PrefixSumRecurrenceConjecture : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (a : ZMod p),
    ((legendrePartialSumFiber a 0).card : ℝ) ≤ C * Real.sqrt p * (Real.log p) ^ A

/-- **Prefix Sum Recurrence Conjecture at Zero Shift** (open problem): there exist $A, C > 0$ such
that $|\mathrm{fiber}_p(0, 0)| \le C\sqrt{p}\,(\log p)^A$ for every prime $p > 3$. -/
def PrefixSumRecurrenceAtZero : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ((legendrePartialSumFiber (0 : ZMod p) 0).card : ℝ) ≤ C * Real.sqrt p * (Real.log p) ^ A

/-- **Strong Prefix Sum Recurrence Conjecture** (open problem): there exist $A, C > 0$ such that
$|\mathrm{fiber}_p(0, h)| \le C\sqrt{p}\,(\log p)^A$ for every prime $p > 3$ and $h \in
\mathbb{Z}$. -/
def StrongPrefixSumRecurrenceConjecture : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (h : ℤ),
    ((legendrePartialSumFiber (0 : ZMod p) h).card : ℝ) ≤ C * Real.sqrt p * (Real.log p) ^ A

/-- Definitional unfolding of `ZMod.PrefixSumRecurrenceConjecture`. -/
theorem prefixSumRecurrenceConjecture_def :
    PrefixSumRecurrenceConjecture = ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (a : ZMod p),
        ((legendrePartialSumFiber a 0).card : ℝ) ≤ C * Real.sqrt p * (Real.log p) ^ A := rfl

/-- Characterization of `ZMod.PrefixSumRecurrenceConjecture`. -/
@[simp, grind =] theorem prefixSumRecurrenceConjecture_iff :
    PrefixSumRecurrenceConjecture ↔ ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (a : ZMod p),
        (((range p).filter fun t ↦ legendrePartialSum a t = 0).card : ℝ) ≤
          C * Real.sqrt p * (Real.log p) ^ A := Iff.rfl

/-- Definitional unfolding of `ZMod.PrefixSumRecurrenceAtZero`. -/
theorem prefixSumRecurrenceAtZero_def :
    PrefixSumRecurrenceAtZero = ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 < p →
        ((legendrePartialSumFiber (0 : ZMod p) 0).card : ℝ) ≤
          C * Real.sqrt p * (Real.log p) ^ A := rfl

/-- Characterization of `ZMod.PrefixSumRecurrenceAtZero`. -/
@[simp, grind =] theorem prefixSumRecurrenceAtZero_iff :
    PrefixSumRecurrenceAtZero ↔ ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 < p →
        (((range p).filter fun t ↦ legendrePartialSum (0 : ZMod p) t = 0).card : ℝ) ≤
          C * Real.sqrt p * (Real.log p) ^ A := Iff.rfl

/-- Definitional unfolding of `ZMod.StrongPrefixSumRecurrenceConjecture`. -/
theorem strongPrefixSumRecurrenceConjecture_def :
    StrongPrefixSumRecurrenceConjecture = ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (h : ℤ),
        ((legendrePartialSumFiber (0 : ZMod p) h).card : ℝ) ≤
          C * Real.sqrt p * (Real.log p) ^ A := rfl

/-- Characterization of `ZMod.StrongPrefixSumRecurrenceConjecture`. -/
@[simp, grind =] theorem strongPrefixSumRecurrenceConjecture_iff :
    StrongPrefixSumRecurrenceConjecture ↔ ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ (h : ℤ),
        (((range p).filter fun t ↦ legendrePartialSum (0 : ZMod p) t = h).card : ℝ) ≤
          C * Real.sqrt p * (Real.log p) ^ A := Iff.rfl

/-- `ZMod.PrefixSumRecurrenceConjecture` implies `ZMod.PrefixSumRecurrenceAtZero`. -/
theorem PrefixSumRecurrenceConjecture.atZero (h : PrefixSumRecurrenceConjecture) :
    PrefixSumRecurrenceAtZero := let ⟨A, hA, C, hC, H⟩ := h; ⟨A, hA, C, hC, fun p _ hp ↦ H p hp 0⟩

/-- `ZMod.StrongPrefixSumRecurrenceConjecture` implies `ZMod.PrefixSumRecurrenceAtZero`. -/
theorem StrongPrefixSumRecurrenceConjecture.atZero (h : StrongPrefixSumRecurrenceConjecture) :
    PrefixSumRecurrenceAtZero := let ⟨A, hA, C, hC, H⟩ := h; ⟨A, hA, C, hC, fun p _ hp ↦ H p hp 0⟩

private lemma step_zero_zmod {k : ℕ} {v q s : ℤ} (hk : legendrePartialSum (0 : ZMod p) k = v)
    (hq : quadraticChar (ZMod p) ((k + 1 : ℕ) : ZMod p) = q) (hs : v + q = s) :
    legendrePartialSum (0 : ZMod p) (k + 1) = s := by
  rw [legendrePartialSum_succ, zero_add, hk, hq, hs]

private lemma zmod_nz {a b : ℕ} (h : ¬ b ∣ a) : ((a : ℕ) : ZMod b) ≠ 0 := by
  rwa [ne_eq, ZMod.natCast_eq_zero_iff]

private lemma legendrePartialSum_zmod_five_zero :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    legendrePartialSum (0 : ZMod 5) 0 = 0 ∧ legendrePartialSum (0 : ZMod 5) 1 = 1 ∧
    legendrePartialSum (0 : ZMod 5) 2 = 0 ∧ legendrePartialSum (0 : ZMod 5) 3 = -1 ∧
    legendrePartialSum (0 : ZMod 5) 4 = 0 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; obtain ⟨n52, n53, _⟩ := not_sq_zmod_small
  have h0 : legendrePartialSum (0 : ZMod 5) 0 = 0 := by simp
  have h1 := step_zero_zmod h0 (by simp : quadraticChar (ZMod 5) ((1 : ℕ) : ZMod 5) = 1) rfl
  have h2 := step_zero_zmod h1 (quadraticChar_neg_one_iff_not_isSquare.mpr n52) rfl
  have h3 := step_zero_zmod h2 (quadraticChar_neg_one_iff_not_isSquare.mpr n53) rfl
  have h4 := step_zero_zmod h3 ((quadraticChar_one_iff_isSquare (zmod_nz (by decide))).mpr ⟨2, rfl⟩)
    rfl
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Unconditional computation at $p = 5$: zero-return fiber is $\{0, 2, 4\}$ of cardinality $3$. -/
theorem card_legendrePartialSumFiber_zmod_five_zero :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (legendrePartialSumFiber (0 : ZMod 5) 0).card = 3 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; dsimp only
  obtain ⟨h0, h1, h2, h3, h4⟩ := legendrePartialSum_zmod_five_zero
  rw [show legendrePartialSumFiber (0 : ZMod 5) 0 = {0, 2, 4} by
    ext t; simp only [mem_legendrePartialSumFiber_iff, mem_insert, mem_singleton]
    exact ⟨fun ⟨ht, _⟩ ↦ by interval_cases t <;> omega,
      by rintro (rfl | rfl | rfl) <;> exact ⟨by omega, ‹_›⟩⟩]; decide

/-- Unconditional height-fiber multiplicity bound at $p = 5$: every fiber has card $\le 3$. -/
theorem card_legendrePartialSumFiber_zmod_five_le (h : ℤ) :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (legendrePartialSumFiber (0 : ZMod 5) h).card ≤ 3 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; dsimp only
  obtain ⟨h0, h1, h2, h3, h4⟩ := legendrePartialSum_zmod_five_zero
  by_cases hh0 : h = 0
  · subst hh0; exact card_legendrePartialSumFiber_zmod_five_zero.le
  · refine (card_le_card (fun t ht ↦ ?_ :
        legendrePartialSumFiber (0 : ZMod 5) h ⊆ {1, 3})).trans (by decide)
    rcases (mem_legendrePartialSumFiber_iff _ _ _).mp ht with ⟨ht, _⟩
    simp only [mem_insert, mem_singleton]; interval_cases t <;> omega

private lemma legendrePartialSum_zmod_seven_zero :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendrePartialSum (0 : ZMod 7) 0 = 0 ∧ legendrePartialSum (0 : ZMod 7) 1 = 1 ∧
    legendrePartialSum (0 : ZMod 7) 2 = 2 ∧ legendrePartialSum (0 : ZMod 7) 3 = 1 ∧
    legendrePartialSum (0 : ZMod 7) 4 = 2 ∧ legendrePartialSum (0 : ZMod 7) 5 = 1 ∧
    legendrePartialSum (0 : ZMod 7) 6 = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; obtain ⟨_, _, n73, n75, n76⟩ := not_sq_zmod_small
  have h0 : legendrePartialSum (0 : ZMod 7) 0 = 0 := by simp
  have h1 := step_zero_zmod h0 (by simp : quadraticChar (ZMod 7) ((1 : ℕ) : ZMod 7) = 1) rfl
  have h2 := step_zero_zmod h1 ((quadraticChar_one_iff_isSquare (zmod_nz (by decide))).mpr ⟨3, rfl⟩)
    rfl
  have h3 := step_zero_zmod h2 (quadraticChar_neg_one_iff_not_isSquare.mpr n73) rfl
  have h4 := step_zero_zmod h3 ((quadraticChar_one_iff_isSquare (zmod_nz (by decide))).mpr ⟨2, rfl⟩)
    rfl
  have h5 := step_zero_zmod h4 (quadraticChar_neg_one_iff_not_isSquare.mpr n75) rfl
  have h6 := step_zero_zmod h5 (quadraticChar_neg_one_iff_not_isSquare.mpr n76) rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Unconditional computation at $p = 7$: zero-return fiber is $\{0, 6\}$ of cardinality $2$. -/
theorem card_legendrePartialSumFiber_zmod_seven_zero :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (legendrePartialSumFiber (0 : ZMod 7) 0).card = 2 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; dsimp only
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := legendrePartialSum_zmod_seven_zero
  rw [show legendrePartialSumFiber (0 : ZMod 7) 0 = {0, 6} by
    ext t; simp only [mem_legendrePartialSumFiber_iff, mem_insert, mem_singleton]
    exact ⟨fun ⟨ht, _⟩ ↦ by interval_cases t <;> omega,
      by rintro (rfl | rfl) <;> exact ⟨by omega, ‹_›⟩⟩]; decide

/-- Unconditional height-fiber multiplicity bound at $p = 7$: every fiber has card $\le 3$. -/
theorem card_legendrePartialSumFiber_zmod_seven_le (h : ℤ) :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (legendrePartialSumFiber (0 : ZMod 7) h).card ≤ 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; dsimp only
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := legendrePartialSum_zmod_seven_zero
  by_cases hh0 : h = 0
  · subst hh0; exact card_legendrePartialSumFiber_zmod_seven_zero.le.trans (by omega)
  · refine (card_le_card (fun t ht ↦ ?_ : legendrePartialSumFiber (0 : ZMod 7) h ⊆
      if h = 1 then {1, 3, 5} else {2, 4})).trans (by split_ifs <;> decide)
    rcases (mem_legendrePartialSumFiber_iff _ _ _).mp ht with ⟨ht, _⟩
    split_ifs <;> simp only [mem_insert, mem_singleton] <;> interval_cases t <;> omega

end PrefixSumRecurrence

end ZMod
