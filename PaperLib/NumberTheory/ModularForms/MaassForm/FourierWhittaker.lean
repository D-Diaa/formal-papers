module

public import PaperLib.NumberTheory.ModularForms.MaassForm.Hecke

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier–Whittaker Expansions and Hecke Eigenform Multiplicativity

Layer 3 theory of Fourier–Whittaker expansions on `ℍ`, the action of weight-`0` Hecke
operators on Fourier–Whittaker coefficients `maassHeckeCoeff`, analytic coefficient
uniqueness, and Hecke eigenform coefficient multiplicativity.

## Main declarations

- `ModularForm.HasFourierWhittakerExpansion`, `ModularForm.hasFourierWhittakerExpansion_def`,
  `ModularForm.maassHeckeCoeff`, `ModularForm.maassHeckeOp_fourierWhittaker`,
  `ModularForm.maassHeckeOp_fourierWhittaker_tsum`
- `ModularForm.fourierWhittaker_coeff_eq_of_eq`, `ModularForm.maassHeckeCoeff_eq_eigenvalue_mul`,
  `ModularForm.eigenform_coeff_eq_mul_eigenvalue`,
  `ModularForm.eigenform_coeff_neg_eq_mul_eigenvalue`, `ModularForm.eigenform_coeff_mul`
-/

public section

open Complex Filter MeasureTheory Matrix
open scoped ContDiff Topology UpperHalfPlane

namespace ModularForm

private noncomputable abbrev hArg (a b d : ℕ) (z : ℍ) : ℂ :=
  ((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ)

private noncomputable abbrev fH (f : ℍ → ℂ) (a b d : ℕ) (z : ℍ) : ℂ :=
  (f ∘ UpperHalfPlane.ofComplex) (hArg a b d z)

private lemma div_pos_of_mem_divisors {n d : ℕ} (hd : d ∈ n.divisors) : 0 < n / d :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
    (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)

private lemma im_hArg_pos {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℕ) (z : ℍ) :
    0 < (hArg a b d z).im := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [show hArg a b d z = (((a : ℝ) / (d : ℝ) : ℝ) : ℂ) * (z : ℂ) + (((b : ℝ) / (d : ℝ) : ℝ) : ℂ)
    by unfold hArg; push_cast; field_simp [hd0]]
  exact im_affine_pos (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd)) _ z

/-! ### Action on Fourier–Whittaker Expansions and Eigenform Multiplicativity -/

private noncomputable abbrev fwTerm (a : ℤ → ℂ) (W : ℝ → ℂ) (x y : ℝ) (k : ℤ) : ℂ :=
  a k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y) * Complex.exp (2 * Real.pi * I * k * x)

/-- A function `f : ℍ → ℂ` has a Fourier–Whittaker expansion with coefficients `a : ℤ → ℂ` and
profile `W : ℝ → ℂ` if `∑'_{k : ℤ} a k * √(z.im) * W (|k| * z.im) * exp (2 π i k z.re)` sums to
`f z` for every `z ∈ ℍ`. -/
def HasFourierWhittakerExpansion (f : ℍ → ℂ) (a : ℤ → ℂ) (W : ℝ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun k : ℤ ↦ a k * (Real.sqrt z.im : ℂ) * W ((|k| : ℝ) * z.im) *
    Complex.exp (2 * Real.pi * I * k * z.re)) (f z)

theorem hasFourierWhittakerExpansion_def (f : ℍ → ℂ) (a : ℤ → ℂ) (W : ℝ → ℂ) :
    HasFourierWhittakerExpansion f a W ↔
      ∀ z : ℍ, HasSum (fun k : ℤ ↦ a k * (Real.sqrt z.im : ℂ) * W ((|k| : ℝ) * z.im) *
        Complex.exp (2 * Real.pi * I * k * z.re)) (f z) := Iff.rfl

/-- The Hecke-transformed coefficient sequence `(T_n a)_k = ∑_{d ∣ gcd(n, |k|)} a (n * k / d²)`. -/
def maassHeckeCoeff (n : ℕ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ d ∈ (Nat.gcd n k.natAbs).divisors, a ((n : ℤ) * k / ((d : ℤ) ^ 2))

theorem maassHeckeCoeff_def (n : ℕ) (a : ℤ → ℂ) (k : ℤ) :
    maassHeckeCoeff n a k =
      ∑ d ∈ (Nat.gcd n k.natAbs).divisors, a ((n : ℤ) * k / ((d : ℤ) ^ 2)) := by rfl

@[simp] theorem maassHeckeCoeff_one (n : ℕ) (a : ℤ → ℂ) : maassHeckeCoeff n a 1 = a n := by
  simp [maassHeckeCoeff_def]

@[simp] theorem maassHeckeCoeff_neg_one (n : ℕ) (a : ℤ → ℂ) :
    maassHeckeCoeff n a (-1) = a (-n) := by simp [maassHeckeCoeff_def]

@[simp] theorem maassHeckeCoeff_zero_index {n : ℕ} {a : ℤ → ℂ} (ha0 : a 0 = 0) :
    maassHeckeCoeff n a 0 = 0 := by simp [maassHeckeCoeff_def, ha0]

private lemma sum_exp_root_of_unity {d : ℕ} (hd : 0 < d) (m : ℤ) :
    ∑ b ∈ Finset.range d, Complex.exp (2 * Real.pi * I * (m : ℂ) * (b : ℂ) / (d : ℂ)) =
      if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * I * (m : ℂ) / (d : ℂ))
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp_rw [show ∀ b : ℕ, Complex.exp (2 * Real.pi * I * (m : ℂ) * (b : ℂ) / (d : ℂ)) = ζ ^ b from
    fun b ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      rw [show 2 * Real.pi * I * ((d * q : ℤ) : ℂ) / (d : ℂ) = (q : ℂ) * (2 * Real.pi * I) by
        push_cast; field_simp [hd0]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hζ1]
  · have hζd : ζ ^ d = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul,
        show (d : ℂ) * (2 * Real.pi * I * (m : ℂ) / (d : ℂ)) = (m : ℂ) * (2 * Real.pi * I) by
          field_simp [hd0]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hζne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have hm_eq : (m : ℂ) = (d : ℂ) * (q : ℂ) :=
        mul_left_cancel₀ (show (2 * Real.pi * I : ℂ) ≠ 0 by simp [Real.pi_ne_zero]) <| by
          calc 2 * Real.pi * I * (m : ℂ)
              = (2 * Real.pi * I * (m : ℂ) / (d : ℂ)) * (d : ℂ) := (div_mul_cancel₀ _ hd0).symm
            _ = (q : ℂ) * (2 * Real.pi * I) * (d : ℂ) := by rw [hq]
            _ = 2 * Real.pi * I * ((d : ℂ) * (q : ℂ)) := by ring
      exact hdvd ⟨q, by exact_mod_cast hm_eq⟩
    have hgeom := geom_sum_mul ζ d; rw [hζd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

/-- Action of `maassHeckeOp n` (`0 < n`) on any Fourier–Whittaker expansion: `maassHeckeOp n f`
has Fourier–Whittaker expansion with coefficients `maassHeckeCoeff n a`. -/
theorem maassHeckeOp_fourierWhittaker {n : ℕ} (hn : 0 < n) {f : ℍ → ℂ} {a : ℤ → ℂ} {W : ℝ → ℂ}
    (hf : HasFourierWhittakerExpansion f a W) :
    HasFourierWhittakerExpansion (maassHeckeOp n f) (maassHeckeCoeff n a) W := by
  classical
  intro z
  have houter : ∀ d ∈ n.divisors, HasSum
      (fun k : ℤ ↦ if (((n / d : ℕ) : ℤ) ∣ k) then
        fwTerm (fun j ↦ a ((d : ℤ) * (j / (n / d : ℕ)))) W z.re z.im k else 0)
      (((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ b ∈ Finset.range d, fH f (n / d) b d z) := by
    intro d hd
    have hd_pos := Nat.pos_of_mem_divisors hd; have hdvd := Nat.dvd_of_mem_divisors hd
    have ha_pos := div_pos_of_mem_divisors hd
    have hd0C : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hsum_b : HasSum (fun m : ℤ ↦ ∑ b ∈ Finset.range d,
        fwTerm a W (((n / d : ℕ) * z.re + b) / d) ((n / d : ℕ) * z.im / d) m)
        (∑ b ∈ Finset.range d, fH f (n / d) b d z) := hasSum_sum fun b _ ↦ by
      have him := im_hArg_pos ha_pos hd_pos b z
      set w : ℍ := ⟨hArg (n / d) b d z, him⟩
      have hw_re : w.re = ((n / d : ℕ) * z.re + b) / d := by simp [w, hArg, Complex.mul_re]
      have hw_im : w.im = (n / d : ℕ) * z.im / d := by simp [w, hArg, Complex.mul_im]
      simpa only [fH, Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him,
        hw_re, hw_im] using hf w
    have hpref : ((Real.sqrt n : ℝ) : ℂ)⁻¹ * (Real.sqrt ((n / d : ℕ) * z.im / d) : ℂ) * (d : ℂ) =
        (Real.sqrt z.im : ℂ) := by
      have hsq : Real.sqrt ((n / d : ℕ) * z.im / d) * d = Real.sqrt n * Real.sqrt z.im := by
        have hdn : ((n / d : ℕ) : ℝ) * d = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
        have hsd := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd_pos)
        rw [Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) z.im_pos.le),
          Real.sqrt_mul (Nat.cast_nonneg _), div_mul_eq_mul_div]
        calc Real.sqrt (n / d : ℕ) * Real.sqrt z.im * d / Real.sqrt d
            = Real.sqrt (n / d : ℕ) * Real.sqrt z.im * (Real.sqrt d * Real.sqrt d) / Real.sqrt d :=
              by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
          _ = Real.sqrt (n / d : ℕ) * Real.sqrt d * Real.sqrt z.im := by field_simp [hsd]
          _ = Real.sqrt n * Real.sqrt z.im := by rw [← Real.sqrt_mul (Nat.cast_nonneg _), hdn]
      have hsqC : (Real.sqrt ((n / d : ℕ) * z.im / d) : ℂ) * (d : ℂ) =
          (Real.sqrt n : ℂ) * (Real.sqrt z.im : ℂ) := by exact_mod_cast hsq
      rw [mul_assoc, hsqC, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))),
        one_mul]
    have hmul : HasSum (fun m : ℤ ↦ if (d : ℤ) ∣ m then
        a m * (Real.sqrt z.im : ℂ) * W ((|m| : ℝ) * ((n / d : ℕ) * z.im / d)) *
          Complex.exp (2 * Real.pi * I * m * ((n / d : ℕ) * z.re / d)) else 0)
        (((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ b ∈ Finset.range d, fH f (n / d) b d z) :=
      (hsum_b.mul_left ((Real.sqrt n : ℝ) : ℂ)⁻¹).congr_fun fun m ↦ by
        have hfac : ∀ b : ℕ, fwTerm a W (((n / d : ℕ) * z.re + b) / d) ((n / d : ℕ) * z.im / d) m =
            fwTerm a W ((n / d : ℕ) * z.re / d) ((n / d : ℕ) * z.im / d) m *
              Complex.exp (2 * Real.pi * I * (m : ℂ) * (b : ℂ) / (d : ℂ)) := fun b ↦ by
          unfold fwTerm; rw [mul_assoc (a m * _ * _), ← Complex.exp_add]
          congr 2; push_cast; field_simp [hd0C]
        simp_rw [hfac, ← Finset.mul_sum, sum_exp_root_of_unity hd_pos m]
        split_ifs
        · unfold fwTerm; rw [← hpref]; push_cast; ring
        · simp
    have hmul_iff : ∀ {c : ℕ}, 0 < c → ∀ (g : ℤ → ℂ) (s : ℂ),
        HasSum (fun q : ℤ ↦ g ((c : ℤ) * q)) s ↔
          HasSum (fun m : ℤ ↦ if (c : ℤ) ∣ m then g m else 0) s := fun {c} hc g s ↦ by
      have hinj := mul_right_injective₀ (show ((c : ℤ) ≠ 0) from Nat.cast_ne_zero.mpr hc.ne')
      simpa only [Function.comp_def, dvd_mul_right, ↓reduceIte] using
        (hinj.hasSum_iff (f := fun m : ℤ ↦ if (c : ℤ) ∣ m then g m else 0) (a := s) fun m hm ↦ by
          simp only [Set.mem_range, not_exists] at hm
          exact ite_eq_right (fun ⟨q, hq⟩ ↦ (hm q hq.symm).elim))
    have hq : HasSum (fun q : ℤ ↦ a ((d : ℤ) * q) * (Real.sqrt z.im : ℂ) *
        W ((|(((n / d : ℕ) : ℤ) * q : ℤ)| : ℝ) * z.im) *
        Complex.exp (2 * Real.pi * I * ((((n / d : ℕ) : ℤ) * q : ℤ) : ℂ) * z.re))
        (((Real.sqrt n : ℝ) : ℂ)⁻¹ * ∑ b ∈ Finset.range d, fH f (n / d) b d z) := by
      refine ((hmul_iff hd_pos _ _).mpr hmul).congr_fun fun q ↦ ?_
      have hWarg : (|((d : ℤ) * q : ℤ)| : ℝ) * ((n / d : ℕ) * z.im / d) =
          (|(((n / d : ℕ) : ℤ) * q : ℤ)| : ℝ) * z.im := by
        simp only [Int.cast_mul, Int.cast_natCast, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        field_simp [Nat.cast_ne_zero.mpr hd_pos.ne']
      have hEarg : 2 * Real.pi * I * (((d : ℤ) * q : ℤ) : ℂ) * ((n / d : ℕ) * z.re / d) =
          2 * Real.pi * I * ((((n / d : ℕ) : ℤ) * q : ℤ) : ℂ) * z.re := by
        simp only [Int.cast_mul, Int.cast_natCast]; field_simp [hd0C]
      rw [hWarg, hEarg]
    refine (hmul_iff ha_pos _ _).mp (hq.congr_fun fun q ↦ ?_)
    simp only [fwTerm, Int.mul_ediv_cancel_left q (Nat.cast_ne_zero.mpr ha_pos.ne')]
  have htotal := hasSum_sum houter; rw [← Finset.mul_sum] at htotal
  rw [maassHeckeOp_def]
  refine htotal.congr_fun fun k ↦ ?_
  rw [maassHeckeCoeff_def]; simp only [Finset.sum_mul, ← Finset.sum_filter]
  have hfilter : n.divisors.filter (fun c : ℕ ↦ (c : ℤ) ∣ k) = (Nat.gcd n k.natAbs).divisors := by
    ext c; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq,
      Nat.gcd_eq_zero_iff, hn.ne', false_and, not_false_eq_true, and_true, Int.ofNat_dvd_left]
  rw [← hfilter]
  refine Finset.sum_bij (fun c _ ↦ n / c)
    (fun c hc ↦ by
      rw [Finset.mem_filter] at hc ⊢; have hcdvd := Nat.dvd_of_mem_divisors hc.1
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hcdvd, hn.ne'⟩, ?_⟩
      rw [Nat.div_div_self hcdvd hn.ne']; exact hc.2)
    (fun c₁ hc₁ c₂ hc₂ heq ↦ by
      rw [Finset.mem_filter] at hc₁ hc₂
      rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hc₁.1) hn.ne',
        ← Nat.div_div_self (Nat.dvd_of_mem_divisors hc₂.1) hn.ne', heq])
    (fun d hd ↦ by
      rw [Finset.mem_filter] at hd; have hddvd := Nat.dvd_of_mem_divisors hd.1
      exact ⟨n / d, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hddvd, hn.ne'⟩, hd.2⟩,
        Nat.div_div_self hddvd hn.ne'⟩)
    (fun c hc ↦ by
      rw [Finset.mem_filter] at hc; have hcdvd := Nat.dvd_of_mem_divisors hc.1
      have hc_pos := Nat.pos_of_mem_divisors hc.1; obtain ⟨q, hq⟩ := hc.2
      have hn_eq : (n : ℤ) = ((n / c : ℕ) : ℤ) * (c : ℤ) := by
        exact_mod_cast (Nat.div_mul_cancel hcdvd).symm
      unfold fwTerm; dsimp only
      rw [Nat.div_div_self hcdvd hn.ne', hq,
        Int.mul_ediv_cancel_left q (Nat.cast_ne_zero.mpr hc_pos.ne'), hn_eq,
        show ((n / c : ℕ) : ℤ) * (c : ℤ) * ((c : ℤ) * q) = ((c : ℤ) ^ 2) * (((n / c : ℕ) : ℤ) * q)
          by ring,
        Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hc_pos.ne'))])

/-- Pointwise `tsum` form of `maassHeckeOp_fourierWhittaker`. -/
theorem maassHeckeOp_fourierWhittaker_tsum {n : ℕ} (hn : 0 < n) {f : ℍ → ℂ} {a : ℤ → ℂ}
    {W : ℝ → ℂ} (hf : HasFourierWhittakerExpansion f a W) (z : ℍ) :
    maassHeckeOp n f z =
      ∑' k : ℤ, maassHeckeCoeff n a k * (Real.sqrt z.im : ℂ) * W ((|k| : ℝ) * z.im) *
        Complex.exp (2 * Real.pi * I * k * z.re) :=
  (maassHeckeOp_fourierWhittaker hn hf z).tsum_eq.symm

/-- Analytic uniqueness of Fourier–Whittaker coefficients at any height `y > 0` of absolute
convergence where `W (|k| * y) ≠ 0`. -/
theorem fourierWhittaker_coeff_eq_of_eq {a b : ℤ → ℂ} {W : ℝ → ℂ} {y : ℝ} (hy : 0 < y)
    (ha : Summable fun k : ℤ ↦ ‖a k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y)‖)
    (hb : Summable fun k : ℤ ↦ ‖b k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y)‖)
    (heq : ∀ x : ℝ,
      ∑' k : ℤ, a k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y) *
          Complex.exp (2 * Real.pi * I * k * x) =
        ∑' k : ℤ, b k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y) *
          Complex.exp (2 * Real.pi * I * k * x))
    {k : ℤ} (hW : W ((|k| : ℝ) * y) ≠ 0) : a k = b k := by
  have hint_orth : ∀ m : ℤ,
      ∫ x in Set.Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)) =
        if m = 0 then 1 else 0 := fun m ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]; split_ifs with hm
    · subst hm; simp
    · rw [integral_exp_mul_complex (by simp [Real.pi_ne_zero, hm])]
      have h1 : Complex.exp (2 * Real.pi * I * (m : ℂ)) = 1 := by
        rw [mul_comm _ (m : ℂ)]; exact Complex.exp_int_mul_two_pi_mul_I m
      simp [h1]
  have hint_s : ∀ c : ℤ → ℂ, Summable (fun j : ℤ ↦ ‖c j * (Real.sqrt y : ℂ) * W ((|j| : ℝ) * y)‖) →
      ∫ x in Set.Ioc (0 : ℝ) 1, (∑' j : ℤ, fwTerm c W x y j) *
          Complex.exp (-(2 * Real.pi * I * k * x)) =
        c k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y) := fun c hc ↦ by
    have htn : ∀ (j : ℤ) (x : ℝ),
        ‖fwTerm c W x y j * Complex.exp (-(2 * Real.pi * I * k * x))‖ =
          ‖c j * (Real.sqrt y : ℂ) * W ((|j| : ℝ) * y)‖ := fun j x ↦ by
      unfold fwTerm; rw [mul_assoc, ← Complex.exp_add, norm_mul,
        show 2 * Real.pi * I * (j : ℂ) * (x : ℂ) + -(2 * Real.pi * I * (k : ℂ) * (x : ℂ)) =
          ((2 * Real.pi * ((j : ℝ) - k) * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [← tsum_mul_right]
    have hSN : Summable fun j : ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1,
        ‖fwTerm c W x y j * Complex.exp (-(2 * Real.pi * I * k * x))‖ := by
      simpa only [htn, integral_const, Measure.real, MeasurableSet.univ, Measure.restrict_apply,
        Set.univ_inter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
        one_smul] using hc
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun j ↦ Continuous.integrableOn_Ioc (by unfold fwTerm; fun_prop)) hSN]
    have hval : ∀ j : ℤ, ∫ x in Set.Ioc (0 : ℝ) 1,
        fwTerm c W x y j * Complex.exp (-(2 * Real.pi * I * k * x)) =
        if j = k then c k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y) else 0 := fun j ↦ by
      simp_rw [show ∀ x : ℝ, fwTerm c W x y j * Complex.exp (-(2 * Real.pi * I * k * x)) =
        (c j * (Real.sqrt y : ℂ) * W ((|j| : ℝ) * y)) *
          Complex.exp (2 * Real.pi * I * ((j - k : ℤ) : ℂ) * (x : ℂ)) from fun x ↦ by
        unfold fwTerm; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
        integral_const_mul, hint_orth (j - k)]
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [ite_eq_right (sub_ne_zero.mpr hjk), ite_eq_right hjk, mul_zero]
    simp_rw [hval, tsum_ite_eq]
  have hEq : a k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y) =
      b k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y) := by
    rw [← hint_s a ha, ← hint_s b hb]; congr 1; ext x; exact congrArg (· * _) (heq x)
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hy))
    (mul_right_cancel₀ hW hEq)

/-- For a Hecke eigenform `T_n f = t • f` with Fourier–Whittaker expansion, `(T_n a)_k = t * a_k`
whenever `W(|k| y) ≠ 0` at a height `y > 0` of absolute convergence. -/
theorem maassHeckeCoeff_eq_eigenvalue_mul {n : ℕ} (hn : 0 < n) {f : ℍ → ℂ} {a : ℤ → ℂ}
    {W : ℝ → ℂ} {t : ℂ} (hf : HasFourierWhittakerExpansion f a W)
    (heig : ∀ z : ℍ, maassHeckeOp n f z = t * f z) {y : ℝ} (hy : 0 < y)
    (ha : Summable fun k : ℤ ↦ ‖a k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y)‖)
    (hb : Summable fun k : ℤ ↦ ‖maassHeckeCoeff n a k * (Real.sqrt y : ℂ) * W ((|k| : ℝ) * y)‖)
    {k : ℤ} (hW : W ((|k| : ℝ) * y) ≠ 0) : maassHeckeCoeff n a k = t * a k := by
  have htb : Summable fun j : ℤ ↦ ‖(t * a j) * (Real.sqrt y : ℂ) * W ((|j| : ℝ) * y)‖ := by
    simpa only [mul_assoc, norm_mul] using ha.mul_left ‖t‖
  refine fourierWhittaker_coeff_eq_of_eq (b := fun j ↦ t * a j) hy hb htb (fun x ↦ ?_) hW
  set z : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simp [hy]⟩
  have hL := (maassHeckeOp_fourierWhittaker hn hf z).tsum_eq
  have hR := ((hf z).mul_left t).tsum_eq
  simp only [show z.re = x by simp [z], show z.im = y by simp [z], heig z] at hL hR
  rw [hL, ← hR]; congr 1; ext j; ring

/-- For a Hecke eigenform with `maassHeckeCoeff n a 1 = t n * a 1`, `a n = a 1 * t n`. -/
theorem eigenform_coeff_eq_mul_eigenvalue {a : ℤ → ℂ} {t : ℕ → ℂ} {n : ℕ}
    (h : maassHeckeCoeff n a 1 = t n * a 1) : a n = a 1 * t n := by
  rw [maassHeckeCoeff_one] at h; rw [h, mul_comm]

/-- For a Hecke eigenform with `maassHeckeCoeff n a (-1) = t n * a (-1)`,
`a (-n) = a (-1) * t n`. -/
theorem eigenform_coeff_neg_eq_mul_eigenvalue {a : ℤ → ℂ} {t : ℕ → ℂ} {n : ℕ}
    (h : maassHeckeCoeff n a (-1) = t n * a (-1)) : a (-n) = a (-1) * t n := by
  rw [maassHeckeCoeff_neg_one] at h; rw [h, mul_comm]

/-- Multiplicativity of Fourier coefficients of a Hecke–Maass eigenform:
`a m * a n = a 1 * ∑_{d ∣ gcd(m, n)} a (m * n / d²)`. -/
theorem eigenform_coeff_mul {a : ℤ → ℂ} {t : ℕ → ℂ} {m n : ℕ}
    (h1 : maassHeckeCoeff n a 1 = t n * a 1) (hm : maassHeckeCoeff n a m = t n * a m) :
    a m * a n = a 1 * ∑ d ∈ (Nat.gcd m n).divisors, a ((m * n / d ^ 2 : ℕ) : ℤ) := by
  rw [eigenform_coeff_eq_mul_eigenvalue h1, show a m * (a 1 * t n) = a 1 * (t n * a m) by ring,
    ← hm, maassHeckeCoeff_def, Nat.gcd_comm]
  congr 1; simp only [Int.natAbs_natCast]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  rw [show (n : ℤ) * (m : ℤ) = ((m * n : ℕ) : ℤ) by push_cast; ring,
    show ((d : ℤ) ^ 2) = ((d ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.natCast_ediv]

end ModularForm

end
