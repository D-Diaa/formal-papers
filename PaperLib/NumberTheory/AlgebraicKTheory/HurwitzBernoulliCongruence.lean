module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.AdamsCongruence
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
public import TauCeti.NumberTheory.Padics.RingHoms
import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator

/-!
# Partial Hurwitz Zeta Values, Raabe Distribution, and Coates–Sinnott $p$-adic Congruences

This module establishes the rational and $p$-adic arithmetic of partial Hurwitz zeta values at
negative integers $1 - m$ ($m \ge 1$) and their Deligne–Ribet / Coates–Sinnott regularizations,
providing the foundational analytic-algebraic input for higher-weight Stickelberger elements:

* J. Coates and W. Sinnott (1974), *An analogue of Stickelberger's theorem for the higher
  K-groups*, *Inventiones Mathematicae* **24**, 149–161 (§1–§2, Lemma 2.3).
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften **323**, Springer, Ch. XI.

## Blueprint Alignment (`HurwitzBernoulliCongruence.tex`)

1. **Partial Hurwitz Zeta Values and Raabe Fiber Distribution (`subsec:hbc-partial-hurwitz`)**:
   `Stickelberger.partialHurwitzZeta` (`def:hbc-partial-hurwitz`), `Stickelberger.regHurwitzDiff`,
   level-$1$ reduction `Stickelberger.partialHurwitzZeta_mod_one`, reflection symmetry
   `Stickelberger.partialHurwitzZeta_neg`, Raabe multiplication and mod-$f$ fiber additivity
   `Stickelberger.sum_partialHurwitzZeta_fiber` and `Stickelberger.sum_regHurwitzDiff_fiber`, and
   analytic specialization `Stickelberger.hurwitzZeta_eq_partialHurwitzZeta`
   (`prop:hbc-hurwitz-basic`).
2. **Coates–Sinnott $p$-adic Congruence and Integrality (`subsec:hbc-padic-congruence`)**:
   Weight-$1$ quotient formula `Stickelberger.regHurwitzDiff_one_eq_of_quotient`, $p$-adic residue
   and Riemann-sum congruences `Stickelberger.exists_mem_integer_regHurwitzDiff_sub`,
   `Stickelberger.norm_regHurwitzDiff_sub_weight_one_le`,
   `Stickelberger.norm_regHurwitzDiff_sum_sub_weight_one_le`, and
   `Stickelberger.norm_regHurwitzDiff_sub_weight_one_succ_le`, $p$-adic integrality
   `Stickelberger.norm_regHurwitzDiff_le_one`, `Stickelberger.not_dvd_den_regHurwitzDiff`, and
   mod-$p^n$ reduction `Stickelberger.toZModPow_lift_regHurwitzDiff_eq`, together with the
   Bernoulli-conductor denominator `Stickelberger.bernoulliConductorDenom` and global
   $\mathbb{Z}$-integrality `Stickelberger.den_regHurwitzDiff_eq_one`
   (`thm:hbc-coates-sinnott-congruence`).
3. **Explicit Evaluations and Denominator Sharpness (`subsec:hbc-evaluations-sharpness`)**:
   Untwisted non-integrality `Stickelberger.partialHurwitzZeta_two_one_not_int`,
   `Stickelberger.bernoulliConductorDenom_two_one` ($D_{2, 1} = 24$), $\gcd(c, 6) = 1$ integrality
   `Stickelberger.regHurwitzDiff_two_one_int_of_coprime_six`, and sharpness counterexamples at
   $c = 2$ and $c = 3$ (`prop:hbc-evaluations-sharpness`).
-/

@[expose] public noncomputable section

open scoped BigOperators Padic

namespace Stickelberger

/-! ### 1. Partial Hurwitz Zeta Values and Raabe Fiber Distribution -/

section PartialHurwitzZeta

/-- Partial Hurwitz zeta value $\zeta_f(1 - m, a) := -\frac{f^{m - 1}}{m} B_m(\{a\}_f / f) \in
\mathbb{Q}$ for weight $m$, modulus $f$, and residue class $a \in \mathbb{Z}/f\mathbb{Z}$. -/
def partialHurwitzZeta (m f : ℕ) (a : ZMod f) : ℚ :=
  -((f : ℚ) ^ (m - 1) / (m : ℚ)) * (Polynomial.bernoulli m).eval ((a.val : ℚ) / (f : ℚ))

/-- Definitional expansion of `Stickelberger.partialHurwitzZeta`. -/
@[scoped simp]
theorem partialHurwitzZeta_def (m f : ℕ) (a : ZMod f) :
    partialHurwitzZeta m f a =
      -((f : ℚ) ^ (m - 1) / (m : ℚ)) *
        (Polynomial.bernoulli m).eval ((a.val : ℚ) / (f : ℚ)) :=
  rfl

/-- At weight $m = 0$, `partialHurwitzZeta 0 f a = 0` by division-by-zero convention in `ℚ`. -/
@[scoped simp]
theorem partialHurwitzZeta_zero_left (f : ℕ) (a : ZMod f) :
    partialHurwitzZeta 0 f a = 0 := by
  simp [partialHurwitzZeta]

/-- Weight-$1$ formula $\zeta_f(0, a) = \frac{1}{2} - \frac{\{a\}_f}{f}$ for $f \ge 1$. -/
theorem partialHurwitzZeta_one (f : ℕ) (a : ZMod f) :
    partialHurwitzZeta 1 f a = (1 : ℚ) / 2 - (a.val : ℚ) / (f : ℚ) := by
  simp [partialHurwitzZeta, Polynomial.bernoulli_one]

/-- Level-$1$ reduction: on `ZMod 1`, $\zeta_1(1 - m, a) = -B_m / m$. -/
theorem partialHurwitzZeta_mod_one (m : ℕ) (a : ZMod 1) :
    partialHurwitzZeta m 1 a = -bernoulli m / (m : ℚ) := by
  have ha : a.val = 0 := (ZMod.val_eq_zero a).mpr (Subsingleton.elim a 0)
  rw [partialHurwitzZeta, ha, Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero,
    Nat.cast_one, one_pow]
  ring

/-- Explicit level-$1$, weight-$2$ evaluation $\zeta_1(-1, 0) = -1/12$. -/
theorem partialHurwitzZeta_two_mod_one (a : ZMod 1) :
    partialHurwitzZeta 2 1 a = -1 / 12 := by
  rw [partialHurwitzZeta_mod_one 2 a, bernoulli_two]
  norm_num

/-- Level-$1$ odd-weight vanishing: $\zeta_1(1 - m, 0) = 0$ for odd $m \ge 3$. -/
theorem partialHurwitzZeta_mod_one_eq_zero_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (a : ZMod 1) :
    partialHurwitzZeta m 1 a = 0 := by
  rw [partialHurwitzZeta_mod_one m a, bernoulli_eq_zero_of_odd hodd (by omega)]
  norm_num

/-- Reflection symmetry $\zeta_f(1 - m, -a) = (-1)^m \zeta_f(1 - m, a)$ for $a \neq 0$. -/
theorem partialHurwitzZeta_neg_of_ne_zero (m f : ℕ) [NeZero f] {a : ZMod f} (ha : a ≠ 0) :
    partialHurwitzZeta m f (-a) = (-1 : ℚ) ^ m * partialHurwitzZeta m f a := by
  have hf_ne : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hval_le : a.val ≤ f := le_of_lt (ZMod.val_lt a)
  have hneg_val : (-a).val = f - a.val := by
    simp [ZMod.neg_val, ha]
  have harg : (((-a).val : ℚ) / (f : ℚ)) = 1 - (a.val : ℚ) / (f : ℚ) := by
    rw [hneg_val, Nat.cast_sub hval_le]
    field_simp [hf_ne]
  rw [partialHurwitzZeta, harg, Polynomial.bernoulli_eval_one_sub, partialHurwitzZeta]
  ring

/-- Reflection symmetry $\zeta_f(1 - m, -a) = (-1)^m \zeta_f(1 - m, a)$ for all $a$
whenever $m \ge 2$. -/
theorem partialHurwitzZeta_neg {m : ℕ} (hm : 2 ≤ m) (f : ℕ) [NeZero f] (a : ZMod f) :
    partialHurwitzZeta m f (-a) = (-1 : ℚ) ^ m * partialHurwitzZeta m f a := by
  by_cases ha : a = 0
  · subst ha
    rw [neg_zero]
    rcases Nat.even_or_odd m with heven | hodd
    · rw [heven.neg_one_pow, one_mul]
    · rw [partialHurwitzZeta, ZMod.val_zero, Nat.cast_zero, zero_div,
        Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd hodd (by omega),
        mul_zero, mul_zero]
  · exact partialHurwitzZeta_neg_of_ne_zero m f ha

/-- **Raabe Multiplication Formula** for `partialHurwitzZeta` over arithmetic progressions
$\{a\}_f + k f \bmod d f$ ($0 \le k < d$). -/
theorem sum_partialHurwitzZeta_add_mul (m f d : ℕ) [NeZero f] [NeZero d] (a : ZMod f) :
    ∑ k ∈ Finset.range d,
        partialHurwitzZeta m (d * f) ((a.val + k * f : ℕ) : ZMod (d * f)) =
      partialHurwitzZeta m f a := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hf_ne : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hterm : ∀ k ∈ Finset.range d,
        partialHurwitzZeta m (d * f) ((a.val + k * f : ℕ) : ZMod (d * f)) =
          -(((d * f : ℕ) : ℚ) ^ (m - 1) / (m : ℚ)) *
            (Polynomial.bernoulli m).eval
              ((a.val : ℚ) / ((d * f : ℕ) : ℚ) + (k : ℚ) / (d : ℚ)) := by
      intro k hk
      have hk_lt : k < d := Finset.mem_range.mp hk
      have hlt : a.val + k * f < d * f := by
        calc
          a.val + k * f < f + k * f := Nat.add_lt_add_right (ZMod.val_lt a) (k * f)
          _ = (k + 1) * f := by ring
          _ ≤ d * f := Nat.mul_le_mul_right f hk_lt
      rw [partialHurwitzZeta, ZMod.val_natCast_of_lt hlt]
      congr 2
      push_cast
      field_simp [hf_ne, hd_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hraabe :=
      Polynomial.bernoulli_eval_raabe m d hd_pos ((a.val : ℚ) / ((d * f : ℕ) : ℚ))
    have hmul_arg : (d : ℚ) * ((a.val : ℚ) / ((d * f : ℕ) : ℚ)) = (a.val : ℚ) / (f : ℚ) := by
      push_cast
      field_simp [hf_ne, hd_ne]
    have hzpow : (d : ℚ) ^ (1 - (m : ℤ)) = ((d : ℚ) ^ (m - 1))⁻¹ := by
      have hexp : (1 - (m : ℤ)) = -(((m - 1 : ℕ) : ℤ)) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
    rw [hmul_arg, hzpow] at hraabe
    have hd_pow_ne : (d : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hd_ne
    rw [hraabe, partialHurwitzZeta]
    push_cast
    rw [mul_pow]
    field_simp [hd_pow_ne]

private lemma bij_fiber_castHom_mul (f d : ℕ) [NeZero f] [NeZero d] (a : ZMod f)
    {M : Type*} [AddCommMonoid M] (g : ZMod (d * f) → M) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (d * f) ↦
        ZMod.castHom (dvd_mul_left f d) (ZMod f) b = a), g b =
      ∑ k ∈ Finset.range d, g ((a.val + k * f : ℕ) : ZMod (d * f)) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ ((a.val + k * f : ℕ) : ZMod (d * f)))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_natCast]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  · intro k₁ hk₁ k₂ hk₂ heq
    have hf_pos : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
    have hlt₁ : a.val + k₁ * f < d * f := by
      have hk₁' : k₁ + 1 ≤ d := Finset.mem_range.mp hk₁
      calc
        a.val + k₁ * f < f + k₁ * f := Nat.add_lt_add_right (ZMod.val_lt a) _
        _ = (k₁ + 1) * f := by ring
        _ ≤ d * f := Nat.mul_le_mul_right f hk₁'
    have hlt₂ : a.val + k₂ * f < d * f := by
      have hk₂' : k₂ + 1 ≤ d := Finset.mem_range.mp hk₂
      calc
        a.val + k₂ * f < f + k₂ * f := Nat.add_lt_add_right (ZMod.val_lt a) _
        _ = (k₂ + 1) * f := by ring
        _ ≤ d * f := Nat.mul_le_mul_right f hk₂'
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    exact Nat.eq_of_mul_eq_mul_right hf_pos (Nat.add_left_cancel hv)
  · intro b hb
    rw [Finset.mem_filter] at hb
    have hb_lt : b.val < f * d := by
      have h0 : b.val < d * f := ZMod.val_lt b
      linarith [mul_comm d f]
    have hb_mod : b.val % f = a.val := by
      have hcast : ((b.val : ℕ) : ZMod f) = a := by
        calc
          ((b.val : ℕ) : ZMod f)
            = ZMod.castHom (dvd_mul_left f d) (ZMod f) ((b.val : ℕ) : ZMod (d * f)) :=
              (map_natCast _ b.val).symm
          _ = ZMod.castHom (dvd_mul_left f d) (ZMod f) b := by rw [ZMod.natCast_zmod_val]
          _ = a := hb.2
      rw [← hcast, ZMod.val_natCast (n := f) b.val]
    refine ⟨b.val / f, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hb_lt), ?_⟩
    have hdiv : a.val + b.val / f * f = b.val := by
      rw [← hb_mod, mul_comm (b.val / f) f]
      exact Nat.mod_add_div b.val f
    rw [hdiv, ZMod.natCast_zmod_val]

/-- Raabe fiber-distribution identity on `ZMod (d * f)` over `ZMod f`. -/
theorem sum_partialHurwitzZeta_fiber (m f d : ℕ) [NeZero f] [NeZero d] (a : ZMod f) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (d * f) ↦
        ZMod.castHom (dvd_mul_left f d) (ZMod f) b = a),
      partialHurwitzZeta m (d * f) b = partialHurwitzZeta m f a := by
  rw [bij_fiber_castHom_mul f d a (partialHurwitzZeta m (d * f))]
  exact sum_partialHurwitzZeta_add_mul m f d a

/-- Right-multiplied Raabe fiber-distribution identity on `ZMod (f * d)` over `ZMod f`. -/
theorem sum_partialHurwitzZeta_fiber_right (m f d : ℕ) [NeZero f] [NeZero d] (a : ZMod f) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (f * d) ↦
        ZMod.castHom (dvd_mul_right f d) (ZMod f) b = a),
      partialHurwitzZeta m (f * d) b = partialHurwitzZeta m f a := by
  have hcongr : ∀ (M : ℕ) [NeZero M] (_ : M = d * f) (hd : f ∣ M),
      ∑ b ∈ Finset.univ.filter (fun b : ZMod M ↦ ZMod.castHom hd (ZMod f) b = a),
        partialHurwitzZeta m M b = partialHurwitzZeta m f a := by
    rintro _ _ rfl hd
    exact sum_partialHurwitzZeta_fiber m f d a
  exact hcongr (f * d) (mul_comm f d) (dvd_mul_right f d)

/-- Analytic evaluation bridge: for $m \ge 2$ and $f \ge 1$, `partialHurwitzZeta m f a` equals
$f^{m - 1} \zeta(1 - m, \{a\}_f / f)$ in $\mathbb{C}$ via `HurwitzZeta.hurwitzZeta`. -/
theorem hurwitzZeta_eq_partialHurwitzZeta {m : ℕ} (hm : 2 ≤ m) (f : ℕ) [NeZero f] (a : ZMod f) :
    (partialHurwitzZeta m f a : ℂ) =
      (f : ℂ) ^ (m - 1) *
        HurwitzZeta.hurwitzZeta ((a.val : ℝ) / (f : ℝ)) (-((m - 1 : ℕ) : ℂ)) := by
  have hf_pos : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hk : m - 1 ≠ 0 := by omega
  have hx : ((a.val : ℝ) / (f : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast le_of_lt (ZMod.val_lt a)
  have hzeta := HurwitzZeta.hurwitzZeta_neg_nat hk hx
  have hm_eq : m - 1 + 1 = m := by omega
  rw [hzeta, hm_eq]
  have harg : ((((a.val : ℝ) / (f : ℝ) : ℝ) : ℂ)) = algebraMap ℚ ℂ ((a.val : ℚ) / (f : ℚ)) := by
    simp only [eq_ratCast]
    push_cast
    rfl
  rw [harg, Polynomial.eval_map_apply, partialHurwitzZeta]
  simp only [eq_ratCast, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  push_cast
  ring

/-- Regularized Hurwitz difference
$\Delta_{m, c}(f, a) = \zeta_f(1 - m, a) - c^m \zeta_f(1 - m, c^{-1} a) \in \mathbb{Q}$. -/
def regHurwitzDiff (m f c : ℕ) (a : ZMod f) : ℚ :=
  partialHurwitzZeta m f a - (c : ℚ) ^ m * partialHurwitzZeta m f (Ring.inverse (c : ZMod f) * a)

/-- Definitional expansion of `Stickelberger.regHurwitzDiff`. -/
@[scoped simp]
theorem regHurwitzDiff_def (m f c : ℕ) (a : ZMod f) :
    regHurwitzDiff m f c a =
      partialHurwitzZeta m f a -
        (c : ℚ) ^ m * partialHurwitzZeta m f (Ring.inverse (c : ZMod f) * a) :=
  rfl

/-- Raabe fiber-distribution identity for `regHurwitzDiff` when $\gcd(c, d f) = 1$. -/
theorem sum_regHurwitzDiff_fiber (m f d : ℕ) [NeZero f] [NeZero d] {c : ℕ}
    (hc : c.Coprime (d * f)) (a : ZMod f) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (d * f) ↦
        ZMod.castHom (dvd_mul_left f d) (ZMod f) b = a),
      regHurwitzDiff m (d * f) c b = regHurwitzDiff m f c a := by
  have hcf : c.Coprime f := hc.coprime_dvd_right (dvd_mul_left f d)
  let uc_df : (ZMod (d * f))ˣ := ZMod.unitOfCoprime c hc
  let uc_f : (ZMod f)ˣ := ZMod.unitOfCoprime c hcf
  have hinv_df :
      Ring.inverse (c : ZMod (d * f)) = ((uc_df⁻¹ : (ZMod (d * f))ˣ) : ZMod (d * f)) := by
    rw [← ZMod.coe_unitOfCoprime c hc, Ring.inverse_unit]
  have hinv_f : Ring.inverse (c : ZMod f) = ((uc_f⁻¹ : (ZMod f)ˣ) : ZMod f) := by
    rw [← ZMod.coe_unitOfCoprime c hcf, Ring.inverse_unit]
  have hcast_uc : ZMod.castHom (dvd_mul_left f d) (ZMod f)
      ((uc_df⁻¹ : (ZMod (d * f))ˣ) : ZMod (d * f)) = ((uc_f⁻¹ : (ZMod f)ˣ) : ZMod f) := by
    have hmul : ZMod.castHom (dvd_mul_left f d) (ZMod f) ((uc_df : ZMod (d * f))) *
        ZMod.castHom (dvd_mul_left f d) (ZMod f) ((uc_df⁻¹ : (ZMod (d * f))ˣ) : ZMod (d * f)) =
        1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have huc_coe : ZMod.castHom (dvd_mul_left f d) (ZMod f) (uc_df : ZMod (d * f)) =
        (uc_f : ZMod f) := by
      simp [uc_df, uc_f]
    rw [huc_coe] at hmul
    exact (Units.inv_eq_of_mul_eq_one_right hmul).symm
  simp_rw [regHurwitzDiff, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_partialHurwitzZeta_fiber m f d a]
  congr 2
  rw [← sum_partialHurwitzZeta_fiber m f d (Ring.inverse (c : ZMod f) * a)]
  refine Finset.sum_bij (fun b _ ↦ Ring.inverse (c : ZMod (d * f)) * b) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro b hb
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hinv_df, hinv_f, map_mul, hcast_uc, hb.2]
  · intro b₁ _ b₂ _ heq
    rw [hinv_df] at heq
    exact Units.mul_right_inj uc_df⁻¹ |>.mp heq
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨(uc_df : ZMod (d * f)) * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [map_mul, show ZMod.castHom (dvd_mul_left f d) (ZMod f) (uc_df : ZMod (d * f)) =
        (uc_f : ZMod f) by simp [uc_df, uc_f], hy.2, hinv_f, Units.mul_inv_cancel_left]
    · rw [hinv_df, Units.inv_mul_cancel_left]

/-- Arithmetic-progression Raabe identity for `regHurwitzDiff`. -/
theorem sum_regHurwitzDiff_add_mul (m f d : ℕ) [NeZero f] [NeZero d] {c : ℕ}
    (hc : c.Coprime (d * f)) (a : ZMod f) :
    ∑ k ∈ Finset.range d,
        regHurwitzDiff m (d * f) c ((a.val + k * f : ℕ) : ZMod (d * f)) =
      regHurwitzDiff m f c a := by
  rw [← bij_fiber_castHom_mul f d a (regHurwitzDiff m (d * f) c)]
  exact sum_regHurwitzDiff_fiber m f d hc a

end PartialHurwitzZeta

/-! ### 2. Coates–Sinnott $p$-adic Riemann-Sum Congruence and Integrality -/

section CoatesSinnottIntegrality

private lemma exists_int_quotient_of_coprime (M : ℕ) [NeZero M] {c : ℕ} (hc : c.Coprime M)
    (y : ZMod M) :
    ∃ q : ℤ,
      (c : ℤ) * ((Ring.inverse (c : ZMod M) * y).val : ℤ) = (y.val : ℤ) + q * (M : ℤ) := by
  let uc : (ZMod M)ˣ := ZMod.unitOfCoprime c hc
  let z : ZMod M := Ring.inverse (c : ZMod M) * y
  have hcz : (c : ZMod M) * z = y := by
    dsimp only [z]
    rw [← ZMod.coe_unitOfCoprime c hc, Ring.inverse_unit, Units.mul_inv_cancel_left]
  have hmod : (c * z.val) % M = y.val := by
    have hcast : ((c * z.val : ℕ) : ZMod M) = y := by
      push_cast
      rw [ZMod.natCast_zmod_val, hcz]
    rw [← ZMod.val_natCast (n := M) (c * z.val), hcast]
  refine ⟨((c * z.val) / M : ℕ), ?_⟩
  have hdiv : y.val + M * ((c * z.val) / M) = c * z.val := by
    rw [← hmod]
    exact Nat.mod_add_div (c * z.val) M
  have hdivZ : (y.val : ℤ) + (M : ℤ) * (((c * z.val) / M : ℕ) : ℤ) = (c : ℤ) * (z.val : ℤ) := by
    exact_mod_cast hdiv
  linarith [hdivZ]

/-- Weight-$1$ quotient evaluation $\Delta_{1, c}(M, y) = q_y - \frac{c - 1}{2}$ where
$c \{c^{-1} y\}_M = \{y\}_M + q_y M$. -/
theorem regHurwitzDiff_one_eq_of_quotient {M : ℕ} [NeZero M] {c : ℕ} {y : ZMod M} {q : ℤ}
    (hq : (c : ℤ) * ((Ring.inverse (c : ZMod M) * y).val : ℤ) = (y.val : ℤ) + q * (M : ℤ)) :
    regHurwitzDiff 1 M c y = (q : ℚ) - ((c : ℚ) - 1) / 2 := by
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hqQ : (c : ℚ) * ((Ring.inverse (c : ZMod M) * y).val : ℚ) =
      (y.val : ℚ) + (q : ℚ) * (M : ℚ) := by
    exact_mod_cast hq
  rw [regHurwitzDiff, partialHurwitzZeta_one, partialHurwitzZeta_one, pow_one]
  field_simp [hM_ne]
  linarith [hqQ]

private lemma choose_mul_div_eq {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    ((m.choose j : ℚ) * bernoulli j) / (m : ℚ) =
      ((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ)) := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : (m - 1).choose (j - 1) * m = m.choose j * j := by
    have h1 := Nat.add_one_mul_choose_eq (m - 1) (j - 1)
    have hm1 : m - 1 + 1 = m := by omega
    have hj1 : j - 1 + 1 = j := by omega
    rw [hm1, hj1] at h1
    linarith [h1]
  have hrat : ((m - 1).choose (j - 1) : ℚ) * (m : ℚ) = (m.choose j : ℚ) * (j : ℚ) := by
    exact_mod_cast hnat
  field_simp [hm_ne, hj_ne]
  linear_combination bernoulli j * hrat.symm

private lemma partialHurwitzZeta_expand {m f : ℕ} (hm : 1 ≤ m) [NeZero f] (a : ZMod f) :
    partialHurwitzZeta m f a =
      -((a.val : ℚ) ^ m / ((m : ℚ) * (f : ℚ))) +
        (1 / 2 : ℚ) * (a.val : ℚ) ^ (m - 1) -
        ∑ j ∈ Finset.Icc 2 m,
          (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
            (f : ℚ) ^ (j - 1) * (a.val : ℚ) ^ (m - j) := by
  have hf_ne : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heval_sum :
      (Polynomial.bernoulli m).eval ((a.val : ℚ) / (f : ℚ)) =
        ∑ j ∈ Finset.range (m + 1),
          bernoulli j * (m.choose j : ℚ) * ((a.val : ℚ) / (f : ℚ)) ^ (m - j) := by
    change Polynomial.evalRingHom ((a.val : ℚ) / (f : ℚ)) (Polynomial.bernoulli m) = _
    rw [Polynomial.bernoulli_def, map_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Nat.add_sub_cancel,
      Nat.sub_sub_self hjm, Nat.choose_symm hjm]
  rw [partialHurwitzZeta, heval_sum]
  have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp, Finset.sum_empty, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [bernoulli_zero, bernoulli_one, Nat.choose_zero_right, Nat.choose_self,
      Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, mul_one]
    field_simp [hf_ne]
    ring
  · rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [mul_add, mul_add]
    have h0 : -((f : ℚ) ^ (m - 1) / (m : ℚ)) *
        (bernoulli 0 * (m.choose 0 : ℚ) * ((a.val : ℚ) / (f : ℚ)) ^ (m - 0)) =
        -((a.val : ℚ) ^ m / ((m : ℚ) * (f : ℚ))) := by
      simp only [bernoulli_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
        div_pow]
      have hfp : (f : ℚ) ^ m = (f : ℚ) ^ (m - 1) * (f : ℚ) := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      rw [hfp]
      have hfp_ne : (f : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hf_ne
      field_simp [hf_ne, hm_ne, hfp_ne]
    have h1 : -((f : ℚ) ^ (m - 1) / (m : ℚ)) *
        (bernoulli 1 * (m.choose 1 : ℚ) * ((a.val : ℚ) / (f : ℚ)) ^ (m - 1)) =
        (1 / 2 : ℚ) * (a.val : ℚ) ^ (m - 1) := by
      simp only [bernoulli_one, Nat.choose_one_right, div_pow]
      have hfp_ne : (f : ℚ) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hf_ne
      field_simp [hm_ne, hfp_ne]
    have hrest : -((f : ℚ) ^ (m - 1) / (m : ℚ)) *
        ∑ x ∈ Finset.Icc 2 m,
          bernoulli x * (m.choose x : ℚ) * ((a.val : ℚ) / (f : ℚ)) ^ (m - x) =
        -∑ j ∈ Finset.Icc 2 m,
          (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
            (f : ℚ) ^ (j - 1) * (a.val : ℚ) ^ (m - j) := by
      rw [neg_mul, neg_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj2, hjm⟩ := Finset.mem_Icc.mp hj
      rw [div_pow]
      have hf_split : (f : ℚ) ^ (m - 1) = (f : ℚ) ^ (j - 1) * (f : ℚ) ^ (m - j) := by
        rw [← pow_add, show j - 1 + (m - j) = m - 1 by omega]
      have hfmj_ne : (f : ℚ) ^ (m - j) ≠ 0 := pow_ne_zero (m - j) hf_ne
      have hch := choose_mul_div_eq hm (by omega : 1 ≤ j)
      calc
        (f : ℚ) ^ (m - 1) / (m : ℚ) *
            (bernoulli j * (m.choose j : ℚ) * ((a.val : ℚ) ^ (m - j) / (f : ℚ) ^ (m - j)))
          = (((m.choose j : ℚ) * bernoulli j) / (m : ℚ)) *
              (((f : ℚ) ^ (m - 1) / (f : ℚ) ^ (m - j)) * (a.val : ℚ) ^ (m - j)) := by ring
        _ = (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
              (f : ℚ) ^ (j - 1) * (a.val : ℚ) ^ (m - j) := by
          rw [hch, hf_split, mul_div_cancel_right₀ _ hfmj_ne]
          ring
    rw [h0, h1, hrest]
    ring

private lemma mem_padicIntegerSubring_of_not_dvd_den {p : ℕ} [Fact p.Prime] {x : ℚ}
    (h : ¬ p ∣ x.den) : x ∈ (Rat.padicValuation p).integer :=
  Rat.padicValuation_le_one_iff.mpr h

private lemma inv_natCast_mem_padicIntegerSubring {p u : ℕ} [Fact p.Prime]
    (hu_pos : 0 < u) (h : ¬ p ∣ u) : (u : ℚ)⁻¹ ∈ (Rat.padicValuation p).integer := by
  refine mem_padicIntegerSubring_of_not_dvd_den ?_
  rwa [Rat.inv_natCast_den_of_pos hu_pos]

/-- A rational number in the $p$-adic valuation ring `(Rat.padicValuation p).integer` has $p$-adic
norm at most $1$ in $\mathbb{Q}_p$. -/
theorem padic_norm_le_one_of_mem_integer {p : ℕ} [hp : Fact p.Prime] {x : ℚ}
    (hx : x ∈ (Rat.padicValuation p).integer) : ‖(x : ℚ_[p])‖ ≤ 1 := by
  have hnot_dvd : ¬ p ∣ x.den := Rat.padicValuation_le_one_iff.mp hx
  have hden_norm : ‖(x.den : ℚ_[p])‖ = 1 := by
    change ‖((x.den : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [PadicInt.norm_coe]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hnot_dvd)
  have hnum_norm : ‖(x.num : ℚ_[p])‖ ≤ 1 := by
    change ‖((x.num : ℤ_[p]) : ℚ_[p])‖ ≤ 1
    rw [PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  have hx_eq : (x : ℚ_[p]) = (x.num : ℚ_[p]) / (x.den : ℚ_[p]) := by
    exact_mod_cast x.num_div_den.symm
  rw [hx_eq, norm_div, hden_norm, div_one]
  exact hnum_norm

private lemma p_mul_bernoulli_mem_integer {p : ℕ} [hp : Fact p.Prime] (j : ℕ) :
    (p : ℚ) * bernoulli j ∈ (Rat.padicValuation p).integer := by
  let Rp : Subring ℚ := (Rat.padicValuation p).integer
  rcases j with _ | _ | j
  · rw [bernoulli_zero, mul_one]
    exact natCast_mem Rp p
  · rw [bernoulli_one]
    by_cases hp2 : p = 2
    · have h2 : (p : ℚ) * (-1 / 2 : ℚ) = ((-1 : ℤ) : ℚ) := by
        subst hp2
        norm_num
      rw [h2]
      exact intCast_mem Rp (-1)
    · rw [show (p : ℚ) * (-1 / 2 : ℚ) = -(p : ℚ) * (2 : ℚ)⁻¹ by ring]
      refine Rp.mul_mem (Rp.neg_mem (natCast_mem Rp p)) ?_
      exact inv_natCast_mem_padicIntegerSubring (by omega : 0 < 2) fun hdiv ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdiv)
  · rcases Nat.even_or_odd (j + 2) with ⟨r, hr⟩ | hodd
    · rw [hr, ← two_mul]
      obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen r
      have hrat :
          (p : ℚ) * bernoulli (2 * r) =
            (p : ℚ) * (z : ℚ) -
              ∑ q ∈ (Finset.range (2 * r + 2)).filter (fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * r),
                (p : ℚ) * (q : ℚ)⁻¹ := by
        have hb : bernoulli (2 * r) = (z : ℚ) -
            ∑ q ∈ (Finset.range (2 * r + 2)).filter (fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * r),
              (1 : ℚ) / (q : ℚ) := by linarith [hz]
        rw [hb, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        ring
      rw [hrat]
      refine Rp.sub_mem (Rp.mul_mem (natCast_mem Rp p) (intCast_mem Rp z))
        (Rp.sum_mem fun q hq ↦ ?_)
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      by_cases hqp_eq : q = p
      · subst hqp_eq
        rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
        exact Rp.one_mem
      · exact Rp.mul_mem (natCast_mem Rp p)
          (inv_natCast_mem_padicIntegerSubring hqp.pos fun hdiv ↦
            hqp_eq ((Nat.prime_dvd_prime_iff_eq hp.out hqp).mp hdiv).symm)
    · rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]
      exact Rp.zero_mem

private lemma add_two_le_three_pow {v : ℕ} (hv : 1 ≤ v) : v + 2 ≤ 3 ^ v := by
  induction v with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have ih' := ih (Nat.pos_of_ne_zero hk0)
      rw [pow_succ]
      omega

private lemma pow_div_nat_mem_mul_pow {p : ℕ} [hp : Fact p.Prime] {N i : ℕ}
    (hN : 1 ≤ N) (hi : 2 ≤ i) (hmode : p ≠ 2 ∨ 2 ≤ N) :
    ∃ r ∈ (Rat.padicValuation p).integer,
      ((p : ℚ) ^ (N * (i - 1))) / (i : ℚ) =
        (p : ℚ) ^ (if p = 2 then N - 1 else N) * r := by
  let Rp : Subring ℚ := (Rat.padicValuation p).integer
  let v : ℕ := i.factorization p
  let K : ℕ := if p = 2 then N - 1 else N
  obtain ⟨u, hu⟩ := Nat.ordProj_dvd i p
  have hu_pos : 0 < u := by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp at hu
      omega
    · exact Nat.pos_of_ne_zero hu0
  have hcop : ¬ p ∣ u := by
    intro hpu
    have h1 : p ^ (v + 1) ∣ i := by
      rw [hu, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ v) hpu
    have hle := (hp.out.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
  have hv_le : p ^ v ≤ i := hu ▸ Nat.le_mul_of_pos_right (p ^ v) hu_pos
  have hexp : K + v ≤ N * (i - 1) := by
    by_cases hp2 : p = 2
    · subst hp2
      dsimp only [K]
      simp only [↓reduceIte]
      have h2v : v + 1 ≤ 2 ^ v := by
        clear * -
        induction v with
        | zero => omega
        | succ k ih =>
          rw [pow_succ]
          omega
      calc
        (N - 1) + v ≤ (N - 1) * (i - 1) + (i - 1) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right (N - 1) (by omega)) (by omega)
        _ = N * (i - 1) := by
          calc
            (N - 1) * (i - 1) + (i - 1) = (N - 1 + 1) * (i - 1) := by ring
            _ = N * (i - 1) := by rw [show N - 1 + 1 = N by omega]
    · dsimp only [K]
      simp only [hp2, ↓reduceIte]
      have hp3 : 3 ≤ p := by
        have h2 := hp.out.two_le
        omega
      have hv_bound : v ≤ i - 2 := by
        rcases eq_or_ne v 0 with hv0 | hv0
        · omega
        · have h3v : v + 2 ≤ p ^ v :=
            (add_two_le_three_pow (Nat.pos_of_ne_zero hv0)).trans (Nat.pow_le_pow_left hp3 v)
          omega
      calc
        N + v ≤ N + N * (i - 2) :=
          Nat.add_le_add_left (hv_bound.trans (Nat.le_mul_of_pos_left (i - 2) hN)) N
        _ = N * (i - 1) := by
          calc
            N + N * (i - 2) = N * (1 + (i - 2)) := by ring
            _ = N * (i - 1) := by rw [show 1 + (i - 2) = i - 1 by omega]
  refine ⟨(p : ℚ) ^ (N * (i - 1) - K - v) * (u : ℚ)⁻¹,
    Rp.mul_mem (pow_mem (natCast_mem Rp p) _) (inv_natCast_mem_padicIntegerSubring hu_pos hcop), ?_⟩
  have hpv_ne : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hu_ne : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have hi_cast : (i : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
  have hpow_split : (p : ℚ) ^ (N * (i - 1)) =
      (p : ℚ) ^ K * (p : ℚ) ^ (N * (i - 1) - K - v) * (p : ℚ) ^ v := by
    rw [← pow_add, ← pow_add, show K + (N * (i - 1) - K - v) + v = N * (i - 1) by omega]
  rw [hi_cast, hpow_split]
  dsimp only [K]
  field_simp [hpv_ne, hu_ne]

/-- Algebraic Coates–Sinnott difference identity in `(Rat.padicValuation p).integer`: at level
$f p^N$, $\Delta_{m, c}(f p^N, y) - \{y\}_{f p^N}^{m - 1} \Delta_{1, c}(f p^N, y)$ is $p^K$ times a
$p$-integral rational ($K = N$ for $p \neq 2$, $K = N - 1$ for $p = 2$). -/
theorem exists_mem_integer_regHurwitzDiff_sub {p : ℕ} [hp : Fact p.Prime]
    {m f N c : ℕ} [NeZero f] (hm : 1 ≤ m) (hN : 1 ≤ N) (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p ^ N)) (hmode : p ≠ 2 ∨ 2 ≤ N) (y : ZMod (f * p ^ N)) :
    ∃ r ∈ (Rat.padicValuation p).integer,
      regHurwitzDiff m (f * p ^ N) c y -
          (y.val : ℚ) ^ (m - 1) * regHurwitzDiff 1 (f * p ^ N) c y =
        (p : ℚ) ^ (if p = 2 then N - 1 else N) * r := by
  let Rp : Subring ℚ := (Rat.padicValuation p).integer
  let M : ℕ := f * p ^ N
  let K : ℕ := if p = 2 then N - 1 else N
  have hM_ne : NeZero M := ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne f))
    (pow_pos hp.out.pos N)).ne'⟩
  have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_ne.out
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcp : ¬ p ∣ c := by
    have hcp_pow : c.Coprime (p ^ N) := (Nat.coprime_mul_iff_right.mp hc).2
    have hcp1 : c.Coprime p := hcp_pow.coprime_dvd_right (dvd_pow_self p (by omega))
    exact hp.out.coprime_iff_not_dvd.mp hcp1.symm
  obtain ⟨q, hq⟩ := exists_int_quotient_of_coprime M hc y
  set z : ZMod M := Ring.inverse (c : ZMod M) * y
  have hR1 : regHurwitzDiff 1 M c y = (q : ℚ) - ((c : ℚ) - 1) / 2 :=
    regHurwitzDiff_one_eq_of_quotient hq
  set Y : ℚ := (y.val : ℚ)
  set CZ : ℚ := (c : ℚ) * (z.val : ℚ)
  have hCZ : CZ = Y + (q : ℚ) * (M : ℚ) := by
    dsimp only [CZ, Y]
    exact_mod_cast hq
  obtain ⟨R_int, hR_int⟩ :
      ∃ R_int : ℤ,
        ((y.val : ℤ) + q * (M : ℤ)) ^ (m - 1) - (y.val : ℤ) ^ (m - 1) = (M : ℤ) * R_int :=
    dvd_trans ⟨q, by ring⟩ (sub_dvd_pow_sub_pow _ _ (m - 1))
  have hRQ : CZ ^ (m - 1) = Y ^ (m - 1) + (M : ℚ) * (R_int : ℚ) := by
    have hcast := congrArg (Int.cast : ℤ → ℚ) hR_int
    push_cast at hcast
    rw [hCZ]
    linarith [hcast]
  have hbinom :
      (CZ ^ m - Y ^ m) / ((m : ℚ) * (M : ℚ)) =
        (q : ℚ) * Y ^ (m - 1) +
          ∑ i ∈ Finset.Icc 2 m,
            ((m - 1).choose (i - 1) : ℚ) * Y ^ (m - i) * (q : ℚ) ^ i *
              ((M : ℚ) ^ (i - 1) / (i : ℚ)) := by
    rw [hCZ, add_comm Y ((q : ℚ) * (M : ℚ)), add_pow]
    have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hemp : Finset.Icc 2 1 = ∅ := by decide
      rw [hemp, Finset.sum_empty, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_mul, Nat.sub_self, pow_one, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one, mul_one, add_zero]
      field_simp [hMQ]
      ring
    · rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right]
      rw [show Y ^ m + ((q : ℚ) * (M : ℚ) * Y ^ (m - 1) * (m : ℚ) +
          ∑ x ∈ Finset.Icc 2 m, ((q : ℚ) * (M : ℚ)) ^ x * Y ^ (m - x) * (m.choose x : ℚ)) - Y ^ m =
        (q : ℚ) * (M : ℚ) * Y ^ (m - 1) * (m : ℚ) +
          ∑ x ∈ Finset.Icc 2 m, ((q : ℚ) * (M : ℚ)) ^ x * Y ^ (m - x) * (m.choose x : ℚ) by ring]
      rw [add_div, Finset.sum_div]
      have hi1 : (q : ℚ) * (M : ℚ) * Y ^ (m - 1) * (m : ℚ) / ((m : ℚ) * (M : ℚ)) =
          (q : ℚ) * Y ^ (m - 1) := by field_simp [hmQ, hMQ]
      rw [hi1]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi2, _⟩ := Finset.mem_Icc.mp hi
      have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hch_nat : (m - 1).choose (i - 1) * m = m.choose i * i := by
        have h1 := Nat.add_one_mul_choose_eq (m - 1) (i - 1)
        rw [show m - 1 + 1 = m by omega, show i - 1 + 1 = i by omega] at h1
        linarith [h1]
      have hch_rat : ((m - 1).choose (i - 1) : ℚ) * (m : ℚ) = (m.choose i : ℚ) * (i : ℚ) := by
        exact_mod_cast hch_nat
      have hM_pow : ((q : ℚ) * (M : ℚ)) ^ i = (q : ℚ) ^ i * ((M : ℚ) ^ (i - 1) * (M : ℚ)) := by
        rw [mul_pow, ← pow_succ, show i - 1 + 1 = i by omega]
      have hdiv_eq :
          (m.choose i : ℚ) / ((m : ℚ) * (M : ℚ)) =
            ((m - 1).choose (i - 1) : ℚ) / ((i : ℚ) * (M : ℚ)) := by
        rw [div_eq_div_iff (mul_ne_zero hmQ hMQ) (mul_ne_zero hi_ne hMQ)]
        linear_combination -(M : ℚ) * hch_rat
      rw [hM_pow, mul_div_assoc, hdiv_eq]
      field_simp [hMQ, hi_ne]
  have htot :
      regHurwitzDiff m M c y - Y ^ (m - 1) * regHurwitzDiff 1 M c y =
        (∑ i ∈ Finset.Icc 2 m,
            ((m - 1).choose (i - 1) : ℚ) * Y ^ (m - i) * (q : ℚ) ^ i *
              ((M : ℚ) ^ (i - 1) / (i : ℚ))) -
          ((c : ℚ) * (R_int : ℚ) * (M : ℚ)) / 2 -
          ∑ j ∈ Finset.Icc 2 m,
            (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
              (M : ℚ) ^ (j - 1) * (Y ^ (m - j) - (c : ℚ) ^ j * CZ ^ (m - j)) := by
    rw [regHurwitzDiff, partialHurwitzZeta_expand hm y, partialHurwitzZeta_expand hm z]
    have hcz_term :
        (c : ℚ) ^ m *
          (-((z.val : ℚ) ^ m / ((m : ℚ) * (M : ℚ))) + 1 / 2 * (z.val : ℚ) ^ (m - 1) -
            ∑ j ∈ Finset.Icc 2 m,
              (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
                (M : ℚ) ^ (j - 1) * (z.val : ℚ) ^ (m - j)) =
          -(CZ ^ m / ((m : ℚ) * (M : ℚ))) + 1 / 2 * ((c : ℚ) * CZ ^ (m - 1)) -
            ∑ j ∈ Finset.Icc 2 m,
              (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
                (M : ℚ) ^ (j - 1) * ((c : ℚ) ^ j * CZ ^ (m - j)) := by
      dsimp only [CZ]
      rw [mul_sub, mul_add, Finset.mul_sum]
      have hp1 : (c : ℚ) ^ m * (-((z.val : ℚ) ^ m / ((m : ℚ) * (M : ℚ)))) =
          -(((c : ℚ) * (z.val : ℚ)) ^ m / ((m : ℚ) * (M : ℚ))) := by
        rw [mul_pow]
        ring
      have hp2 : (c : ℚ) ^ m * (1 / 2 * (z.val : ℚ) ^ (m - 1)) =
          1 / 2 * ((c : ℚ) * ((c : ℚ) * (z.val : ℚ)) ^ (m - 1)) := by
        have hc_split : (c : ℚ) ^ m = (c : ℚ) * (c : ℚ) ^ (m - 1) := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        rw [hc_split, mul_pow]
        ring
      rw [hp1, hp2]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hc_split : (c : ℚ) ^ m = (c : ℚ) ^ j * (c : ℚ) ^ (m - j) := by
        rw [← pow_add, show j + (m - j) = m by omega]
      rw [hc_split, mul_pow]
      ring
    rw [hcz_term]
    have hsum_eq :
        (∑ j ∈ Finset.Icc 2 m,
            (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
              (M : ℚ) ^ (j - 1) * Y ^ (m - j)) -
          (∑ j ∈ Finset.Icc 2 m,
            (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
              (M : ℚ) ^ (j - 1) * ((c : ℚ) ^ j * CZ ^ (m - j))) =
          ∑ j ∈ Finset.Icc 2 m,
            (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
              (M : ℚ) ^ (j - 1) * (Y ^ (m - j) - (c : ℚ) ^ j * CZ ^ (m - j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcombine :
        -(Y ^ m / ((m : ℚ) * (M : ℚ))) + 1 / 2 * Y ^ (m - 1) -
          ∑ j ∈ Finset.Icc 2 m,
            (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
              (M : ℚ) ^ (j - 1) * Y ^ (m - j) -
          (-(CZ ^ m / ((m : ℚ) * (M : ℚ))) + 1 / 2 * ((c : ℚ) * CZ ^ (m - 1)) -
            ∑ j ∈ Finset.Icc 2 m,
              (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
                (M : ℚ) ^ (j - 1) * ((c : ℚ) ^ j * CZ ^ (m - j))) -
          Y ^ (m - 1) * regHurwitzDiff 1 M c y =
        (CZ ^ m - Y ^ m) / ((m : ℚ) * (M : ℚ)) + 1 / 2 * (Y ^ (m - 1) - (c : ℚ) * CZ ^ (m - 1)) -
          Y ^ (m - 1) * regHurwitzDiff 1 M c y -
          ∑ j ∈ Finset.Icc 2 m,
            (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
              (M : ℚ) ^ (j - 1) * (Y ^ (m - j) - (c : ℚ) ^ j * CZ ^ (m - j)) := by
      linear_combination -hsum_eq
    dsimp only [Y] at hcombine hsum_eq ⊢
    rw [hcombine, hbinom, hRQ, hR1]
    ring
  have hterm1 : ∀ i ∈ Finset.Icc 2 m,
      ∃ r₁ ∈ Rp,
        ((m - 1).choose (i - 1) : ℚ) * Y ^ (m - i) * (q : ℚ) ^ i *
          ((M : ℚ) ^ (i - 1) / (i : ℚ)) = (p : ℚ) ^ K * r₁ := by
    intro i hi
    obtain ⟨r₀, hr₀, hdiv₀⟩ := pow_div_nat_mem_mul_pow hN (Finset.mem_Icc.mp hi).1 hmode
    refine ⟨((m - 1).choose (i - 1) : ℚ) * Y ^ (m - i) * (q : ℚ) ^ i *
        (f : ℚ) ^ (i - 1) * r₀, ?_, ?_⟩
    · exact Rp.mul_mem
        (Rp.mul_mem
          (Rp.mul_mem
            (Rp.mul_mem (natCast_mem Rp _) (pow_mem (natCast_mem Rp y.val) _))
            (pow_mem (intCast_mem Rp q) i))
          (pow_mem (natCast_mem Rp f) _))
        hr₀
    · have hM_pow : (M : ℚ) ^ (i - 1) / (i : ℚ) =
          (f : ℚ) ^ (i - 1) * (((p : ℚ) ^ (N * (i - 1))) / (i : ℚ)) := by
        dsimp only [M]
        push_cast
        rw [mul_pow, ← pow_mul, mul_div_assoc]
      rw [hM_pow, hdiv₀]
      dsimp only [K]
      ring
  obtain ⟨r₂_raw, hr₂_raw, hdiv2⟩ := pow_div_nat_mem_mul_pow hN (le_refl 2) hmode
  simp only [Nat.reduceSub, mul_one, Nat.cast_ofNat] at hdiv2
  have hterm2 :
      ∃ r₂ ∈ Rp, ((c : ℚ) * (R_int : ℚ) * (M : ℚ)) / 2 = (p : ℚ) ^ K * r₂ := by
    refine ⟨(c : ℚ) * (R_int : ℚ) * (f : ℚ) * r₂_raw,
      Rp.mul_mem
        (Rp.mul_mem (Rp.mul_mem (natCast_mem Rp c) (intCast_mem Rp R_int)) (natCast_mem Rp f))
        hr₂_raw, ?_⟩
    have h2_eq : ((c : ℚ) * (R_int : ℚ) * (M : ℚ)) / 2 =
        (c : ℚ) * (R_int : ℚ) * (f : ℚ) * (((p : ℚ) ^ N) / 2) := by
      dsimp only [M]
      push_cast
      ring
    rw [h2_eq, hdiv2]
    dsimp only [K]
    ring
  have hterm3 : ∀ j ∈ Finset.Icc 2 m,
      ∃ r₃ ∈ Rp,
        (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
          (M : ℚ) ^ (j - 1) * (Y ^ (m - j) - (c : ℚ) ^ j * CZ ^ (m - j)) = (p : ℚ) ^ K * r₃ := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hadams : ¬ p ∣ ((1 - (c : ℚ) ^ j) * (bernoulli j / (j : ℚ))).den := by
      rw [show (1 - (c : ℚ) ^ j) * (bernoulli j / (j : ℚ)) =
          -(((c : ℚ) ^ j - 1) * (bernoulli j / (j : ℚ))) by ring, Rat.den_neg_eq_den]
      exact Bernoulli.not_dvd_den_pow_sub_one_mul_bernoulli_div hc_pos (by omega) hp.out hcp
    obtain ⟨Q_int, hQ_int⟩ :
        ∃ Q_int : ℤ,
          ((y.val : ℤ) + q * (M : ℤ)) ^ (m - j) - (y.val : ℤ) ^ (m - j) = (M : ℤ) * Q_int :=
      dvd_trans ⟨q, by ring⟩ (sub_dvd_pow_sub_pow _ _ (m - j))
    have hQ_rat : CZ ^ (m - j) - Y ^ (m - j) = (M : ℚ) * (Q_int : ℚ) := by
      have hcast := congrArg (Int.cast : ℤ → ℚ) hQ_int
      push_cast at hcast
      rw [hCZ]
      exact hcast
    obtain ⟨r_div, hr_div, hdiv_j⟩ := pow_div_nat_mem_mul_pow hN hj2 hmode
    have hK_le : K ≤ N * (j - 1) := by
      calc
        K ≤ N := by
          dsimp only [K]
          split_ifs
          · omega
          · exact le_rfl
        _ ≤ N * (j - 1) := Nat.le_mul_of_pos_right N (by omega)
    let rA : ℚ :=
      ((m - 1).choose (j - 1) : ℚ) * ((1 - (c : ℚ) ^ j) * (bernoulli j / (j : ℚ))) *
        (f : ℚ) ^ (j - 1) * (p : ℚ) ^ (N * (j - 1) - K) * Y ^ (m - j)
    let rB : ℚ :=
      ((m - 1).choose (j - 1) : ℚ) * (c : ℚ) ^ j * (f : ℚ) ^ j * (Q_int : ℚ) *
        ((p : ℚ) * bernoulli j) * (p : ℚ) ^ (N * j - 1 - N * (j - 1)) * r_div
    refine ⟨rA - rB, Rp.sub_mem ?_ ?_, ?_⟩
    · exact Rp.mul_mem
        (Rp.mul_mem
          (Rp.mul_mem
            (Rp.mul_mem (natCast_mem Rp _) (mem_padicIntegerSubring_of_not_dvd_den hadams))
            (pow_mem (natCast_mem Rp f) _))
          (pow_mem (natCast_mem Rp p) _))
        (pow_mem (natCast_mem Rp y.val) _)
    · exact Rp.mul_mem
        (Rp.mul_mem
          (Rp.mul_mem
            (Rp.mul_mem
              (Rp.mul_mem
                (Rp.mul_mem (natCast_mem Rp _) (pow_mem (natCast_mem Rp c) j))
                (pow_mem (natCast_mem Rp f) j))
              (intCast_mem Rp Q_int))
            (p_mul_bernoulli_mem_integer j))
          (pow_mem (natCast_mem Rp p) _))
        hr_div
    · have hsplit_y : Y ^ (m - j) - (c : ℚ) ^ j * CZ ^ (m - j) =
          (1 - (c : ℚ) ^ j) * Y ^ (m - j) - (c : ℚ) ^ j * ((M : ℚ) * (Q_int : ℚ)) := by
        linear_combination -(c : ℚ) ^ j * hQ_rat
      have hM_A : (M : ℚ) ^ (j - 1) =
          (p : ℚ) ^ K * ((f : ℚ) ^ (j - 1) * (p : ℚ) ^ (N * (j - 1) - K)) := by
        dsimp only [M]
        push_cast
        rw [mul_pow, ← pow_mul, mul_left_comm ((p : ℚ) ^ K), ← pow_add,
          show K + (N * (j - 1) - K) = N * (j - 1) by omega]
      have hM_B : (bernoulli j / (j : ℚ)) * (M : ℚ) ^ (j - 1) * (M : ℚ) =
          (p : ℚ) ^ K * ((f : ℚ) ^ j * ((p : ℚ) * bernoulli j) *
            (p : ℚ) ^ (N * j - 1 - N * (j - 1)) * r_div) := by
        have hexp_p : 1 + (N * j - 1 - N * (j - 1)) + N * (j - 1) = N * j := by
          have h1 : N * (j - 1) + N = N * j := by
            calc
              N * (j - 1) + N = N * (j - 1 + 1) := by ring
              _ = N * j := by rw [show j - 1 + 1 = j by omega]
          omega
        have hM_j : (M : ℚ) ^ (j - 1) * (M : ℚ) = (f : ℚ) ^ j * (p : ℚ) ^ (N * j) := by
          dsimp only [M]
          push_cast
          rw [← pow_succ, show j - 1 + 1 = j by omega, mul_pow, ← pow_mul]
        have hp_j : (p : ℚ) ^ (N * j) =
            (p : ℚ) * (p : ℚ) ^ (N * j - 1 - N * (j - 1)) * (p : ℚ) ^ (N * (j - 1)) := by
          rw [← pow_succ', ← pow_add,
            show N * j - 1 - N * (j - 1) + 1 + N * (j - 1) = N * j by omega]
        rw [mul_assoc (bernoulli j / (j : ℚ)), hM_j, hp_j]
        calc
          (bernoulli j / (j : ℚ)) * ((f : ℚ) ^ j *
              ((p : ℚ) * (p : ℚ) ^ (N * j - 1 - N * (j - 1)) * (p : ℚ) ^ (N * (j - 1))))
            = (f : ℚ) ^ j * ((p : ℚ) * bernoulli j) * (p : ℚ) ^ (N * j - 1 - N * (j - 1)) *
                (((p : ℚ) ^ (N * (j - 1))) / (j : ℚ)) := by ring
          _ = (p : ℚ) ^ K * ((f : ℚ) ^ j * ((p : ℚ) * bernoulli j) *
                (p : ℚ) ^ (N * j - 1 - N * (j - 1)) * r_div) := by
            rw [hdiv_j]
            dsimp only [K]
            ring
      rw [hsplit_y, mul_sub]
      dsimp only [rA, rB]
      calc
        ((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ)) * (M : ℚ) ^ (j - 1) *
            ((1 - (c : ℚ) ^ j) * Y ^ (m - j)) -
          ((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ)) * (M : ℚ) ^ (j - 1) *
            ((c : ℚ) ^ j * ((M : ℚ) * (Q_int : ℚ)))
          = ((m - 1).choose (j - 1) : ℚ) * ((1 - (c : ℚ) ^ j) * (bernoulli j / (j : ℚ))) *
              ((M : ℚ) ^ (j - 1)) * Y ^ (m - j) -
            ((m - 1).choose (j - 1) : ℚ) * (c : ℚ) ^ j * (Q_int : ℚ) *
              ((bernoulli j / (j : ℚ)) * (M : ℚ) ^ (j - 1) * (M : ℚ)) := by ring
        _ = (p : ℚ) ^ K *
            (((m - 1).choose (j - 1) : ℚ) * ((1 - (c : ℚ) ^ j) * (bernoulli j / (j : ℚ))) *
                (f : ℚ) ^ (j - 1) * (p : ℚ) ^ (N * (j - 1) - K) * Y ^ (m - j) -
              ((m - 1).choose (j - 1) : ℚ) * (c : ℚ) ^ j * (f : ℚ) ^ j * (Q_int : ℚ) *
                ((p : ℚ) * bernoulli j) * (p : ℚ) ^ (N * j - 1 - N * (j - 1)) * r_div) := by
          rw [hM_B, hM_A]
          ring
  choose f1 hf1_mem hf1_eq using fun i : {x // x ∈ Finset.Icc 2 m} ↦ hterm1 i.1 i.2
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := hterm2
  choose f3 hf3_mem hf3_eq using fun j : {x // x ∈ Finset.Icc 2 m} ↦ hterm3 j.1 j.2
  refine ⟨(∑ i ∈ (Finset.Icc 2 m).attach, f1 i) - r₂ - (∑ j ∈ (Finset.Icc 2 m).attach, f3 j),
    Rp.sub_mem (Rp.sub_mem (Rp.sum_mem fun i _ ↦ hf1_mem i) hr₂_mem)
      (Rp.sum_mem fun j _ ↦ hf3_mem j), ?_⟩
  have hs1 : ∑ i ∈ Finset.Icc 2 m,
      ((m - 1).choose (i - 1) : ℚ) * Y ^ (m - i) * (q : ℚ) ^ i * ((M : ℚ) ^ (i - 1) / (i : ℚ)) =
      (p : ℚ) ^ K * ∑ i ∈ (Finset.Icc 2 m).attach, f1 i := by
    rw [← Finset.sum_attach (Finset.Icc 2 m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hf1_eq i
  have hs3 : ∑ j ∈ Finset.Icc 2 m,
      (((m - 1).choose (j - 1) : ℚ) * (bernoulli j / (j : ℚ))) *
        (M : ℚ) ^ (j - 1) * (Y ^ (m - j) - (c : ℚ) ^ j * CZ ^ (m - j)) =
      (p : ℚ) ^ K * ∑ j ∈ (Finset.Icc 2 m).attach, f3 j := by
    rw [← Finset.sum_attach (Finset.Icc 2 m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hf3_eq j
  change regHurwitzDiff m M c y - Y ^ (m - 1) * regHurwitzDiff 1 M c y = (p : ℚ) ^ K * _
  rw [htot, hs1, hr₂_eq, hs3]
  ring

/-- **Coates–Sinnott Residue Congruence (1974, Lemma 2.3)** at odd primes $p \neq 2$:
at level $f p^n$ ($n \ge 1$) with $\gcd(c, f p) = 1$, the difference between $\Delta_{m, c}$ and
$\{y\}_{f p^n}^{m - 1} \Delta_{1, c}$ has $p$-adic norm at most $p^{-n}$. -/
theorem norm_regHurwitzDiff_sub_weight_one_le {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {m f n c : ℕ} [NeZero f] (hm : 1 ≤ m) (hn : 1 ≤ n) (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p)) (y : ZMod (f * p ^ n)) :
    ‖(regHurwitzDiff m (f * p ^ n) c y : ℚ_[p]) -
        (y.val : ℚ_[p]) ^ (m - 1) * (regHurwitzDiff 1 (f * p ^ n) c y : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
  have hc_pow : c.Coprime (f * p ^ n) := by
    obtain ⟨hcf, hcp⟩ := Nat.coprime_mul_iff_right.mp hc
    exact Nat.coprime_mul_iff_right.mpr ⟨hcf, hcp.pow_right n⟩
  obtain ⟨r, hr_mem, heq⟩ :=
    exists_mem_integer_regHurwitzDiff_sub hm hn hc_pos hc_pow (Or.inl hp2) y
  simp only [hp2, ↓reduceIte] at heq
  have hcast := congrArg (Rat.castHom ℚ_[p]) heq
  simp only [map_sub, map_mul, map_pow, map_natCast, Rat.coe_castHom] at hcast
  rw [hcast, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast (p : ℝ), ← zpow_neg]
  exact mul_le_of_le_one_right (by positivity) (padic_norm_le_one_of_mem_integer hr_mem)

/-- **Coates–Sinnott Riemann-Sum Congruence (1974, Lemma 2.3)** at odd primes $p \neq 2$:
summing $\{a\}_f + k f$ over $0 \le k < p^n$ approximates $\Delta_{m, c}(f, a)$ modulo $p^n$. -/
theorem norm_regHurwitzDiff_sum_sub_weight_one_le {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {m f n c : ℕ} [NeZero f] (hm : 1 ≤ m) (hn : 1 ≤ n) (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p)) (a : ZMod f) :
    ‖(regHurwitzDiff m f c a : ℚ_[p]) -
        ∑ k ∈ Finset.range (p ^ n),
          ((a.val + k * f : ℕ) : ℚ_[p]) ^ (m - 1) *
            (regHurwitzDiff 1 (f * p ^ n) c
              ((a.val + k * f : ℕ) : ZMod (f * p ^ n)) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
  have hc_pow : c.Coprime (p ^ n * f) := by
    rw [mul_comm]
    obtain ⟨hcf, hcp⟩ := Nat.coprime_mul_iff_right.mp hc
    exact Nat.coprime_mul_iff_right.mpr ⟨hcf, hcp.pow_right n⟩
  have hsum := sum_regHurwitzDiff_add_mul m f (p ^ n) hc_pow a
  have hmul_eq : p ^ n * f = f * p ^ n := mul_comm (p ^ n) f
  rw [← hsum, hmul_eq, Rat.cast_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk ↦ ?_
  have hk_lt : k < p ^ n := Finset.mem_range.mp hk
  have hlt : a.val + k * f < f * p ^ n := by
    calc
      a.val + k * f < f + k * f := Nat.add_lt_add_right (ZMod.val_lt a) _
      _ = (k + 1) * f := by ring
      _ ≤ p ^ n * f := Nat.mul_le_mul_right f hk_lt
      _ = f * p ^ n := hmul_eq
  let y : ZMod (f * p ^ n) := ((a.val + k * f : ℕ) : ZMod (f * p ^ n))
  have hy_val : y.val = a.val + k * f := ZMod.val_natCast_of_lt hlt
  have hterm := norm_regHurwitzDiff_sub_weight_one_le hp2 hm hn hc_pos hc y
  rw [hy_val] at hterm
  exact hterm

/-- All-primes Coates–Sinnott congruence (including $p = 2$) at level $f p^{n + 1}$ modulo $p^n$. -/
theorem norm_regHurwitzDiff_sub_weight_one_succ_le {p : ℕ} [hp : Fact p.Prime]
    {m f n c : ℕ} [NeZero f] (hm : 1 ≤ m) (hn : 1 ≤ n) (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p)) (y : ZMod (f * p ^ (n + 1))) :
    ‖(regHurwitzDiff m (f * p ^ (n + 1)) c y : ℚ_[p]) -
        (y.val : ℚ_[p]) ^ (m - 1) * (regHurwitzDiff 1 (f * p ^ (n + 1)) c y : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
  have hc_pow : c.Coprime (f * p ^ (n + 1)) := by
    obtain ⟨hcf, hcp⟩ := Nat.coprime_mul_iff_right.mp hc
    exact Nat.coprime_mul_iff_right.mpr ⟨hcf, hcp.pow_right (n + 1)⟩
  obtain ⟨r, hr_mem, heq⟩ :=
    exists_mem_integer_regHurwitzDiff_sub hm (by omega : 1 ≤ n + 1) hc_pos hc_pow
      (Or.inr (by omega)) y
  have hcast := congrArg (Rat.castHom ℚ_[p]) heq
  simp only [map_sub, map_mul, map_pow, map_natCast, Rat.coe_castHom] at hcast
  rw [hcast, norm_mul, norm_pow, Padic.norm_p, inv_pow]
  have hpow_le : ((p : ℝ) ^ (if p = 2 then n else n + 1))⁻¹ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    split_ifs
    · rw [← zpow_natCast (p : ℝ), ← zpow_neg]
    · rw [← zpow_natCast (p : ℝ), ← zpow_neg]
      exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
  calc
    ((p : ℝ) ^ (if p = 2 then n + 1 - 1 else n + 1))⁻¹ * ‖(r : ℚ_[p])‖
      ≤ ((p : ℝ) ^ (if p = 2 then n else n + 1))⁻¹ * 1 := by
        rw [Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_left (padic_norm_le_one_of_mem_integer hr_mem) (by positivity)
    _ ≤ (p : ℝ) ^ (-(n : ℤ)) := by linarith [hpow_le]

private lemma regHurwitzDiff_one_mem_integer {p M c : ℕ} [hp : Fact p.Prime] [NeZero M]
    (hc : c.Coprime M) (hcp : ¬ p ∣ c) (y : ZMod M) :
    regHurwitzDiff 1 M c y ∈ (Rat.padicValuation p).integer := by
  let Rp : Subring ℚ := (Rat.padicValuation p).integer
  obtain ⟨q, hq⟩ := exists_int_quotient_of_coprime M hc y
  rw [regHurwitzDiff_one_eq_of_quotient hq]
  refine Rp.sub_mem (intCast_mem Rp q) ?_
  by_cases hp2 : p = 2
  · subst hp2
    rw [Nat.dvd_iff_mod_eq_zero] at hcp
    obtain ⟨k, rfl⟩ : Odd c := Nat.odd_iff.mpr (by omega)
    rw [show ((((2 * k + 1 : ℕ) : ℚ) - 1) / 2 : ℚ) = (k : ℚ) by
      push_cast
      ring]
    exact natCast_mem Rp k
  · rw [div_eq_mul_inv]
    refine Rp.mul_mem (Rp.sub_mem (natCast_mem Rp c) Rp.one_mem) ?_
    exact inv_natCast_mem_padicIntegerSubring (by omega : 0 < 2) fun hdiv ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdiv)

private lemma mem_integer_regHurwitzDiff {p : ℕ} [hp : Fact p.Prime] {m f c : ℕ} [NeZero f]
    (hm : 1 ≤ m) (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p)) (a : ZMod f) :
    regHurwitzDiff m f c a ∈ (Rat.padicValuation p).integer := by
  let Rp : Subring ℚ := (Rat.padicValuation p).integer
  obtain ⟨hcf, hcp_cop⟩ := Nat.coprime_mul_iff_right.mp hc
  have hcp : ¬ p ∣ c := hp.out.coprime_iff_not_dvd.mp hcp_cop.symm
  have hc_fp2 : c.Coprime (f * p ^ 2) :=
    Nat.coprime_mul_iff_right.mpr ⟨hcf, hcp_cop.pow_right 2⟩
  have hsum : regHurwitzDiff m f c a =
      ∑ k ∈ Finset.range (p ^ 2),
        regHurwitzDiff m (p ^ 2 * f) c ((a.val + k * f : ℕ) : ZMod (p ^ 2 * f)) :=
    (sum_regHurwitzDiff_add_mul m f (p ^ 2) (by rwa [mul_comm]) a).symm
  rw [hsum]
  refine Rp.sum_mem fun k _ ↦ ?_
  have hmul_eq : p ^ 2 * f = f * p ^ 2 := mul_comm (p ^ 2) f
  have hterm_mem : ∀ (M : ℕ) [NeZero M] (_ : M = f * p ^ 2) (y : ZMod M),
      regHurwitzDiff m M c y ∈ Rp := by
    rintro _ _ rfl y
    obtain ⟨r, hr_mem, heq⟩ := exists_mem_integer_regHurwitzDiff_sub hm (by omega : 1 ≤ 2)
      hc_pos hc_fp2 (Or.inr (le_refl 2)) y
    have hw1 : regHurwitzDiff 1 (f * p ^ 2) c y ∈ Rp :=
      regHurwitzDiff_one_mem_integer hc_fp2 hcp y
    have hdiff_mem : regHurwitzDiff m (f * p ^ 2) c y -
        (y.val : ℚ) ^ (m - 1) * regHurwitzDiff 1 (f * p ^ 2) c y ∈ Rp := by
      rw [heq]
      exact Rp.mul_mem (pow_mem (natCast_mem Rp p) _) hr_mem
    have hbase_mem : (y.val : ℚ) ^ (m - 1) * regHurwitzDiff 1 (f * p ^ 2) c y ∈ Rp :=
      Rp.mul_mem (pow_mem (natCast_mem Rp y.val) _) hw1
    have hadd := Rp.add_mem hdiff_mem hbase_mem
    rwa [sub_add_cancel] at hadd
  exact hterm_mem (p ^ 2 * f) hmul_eq _

/-- **$p$-adic Integrality**: for every prime $p$, every $m \ge 1$, $f \ge 1$, and $c \ge 1$ with
$\gcd(c, f p) = 1$, $\lVert \Delta_{m, c}(f, a) \rVert_p \le 1$. -/
theorem norm_regHurwitzDiff_le_one {p : ℕ} [Fact p.Prime] {m f c : ℕ} [NeZero f]
    (hm : 1 ≤ m) (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p)) (a : ZMod f) :
    ‖(regHurwitzDiff m f c a : ℚ_[p])‖ ≤ 1 :=
  padic_norm_le_one_of_mem_integer (mem_integer_regHurwitzDiff hm hc_pos hc a)

/-- Coprimality persistence from $f p$ to $(f p^n) p$. -/
theorem coprime_mul_pow_mul_prime {f p c : ℕ} (n : ℕ) (hc : c.Coprime (f * p)) :
    c.Coprime (f * p ^ n * p) := by
  obtain ⟨hcf, hcp⟩ := Nat.coprime_mul_iff_right.mp hc
  exact Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨hcf, hcp.pow_right n⟩, hcp⟩

/-- Modulo-$p^n$ `PadicInt.toZModPow` form of the Coates–Sinnott scalar congruence ($p \neq 2$). -/
theorem toZModPow_lift_regHurwitzDiff_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {m f n c : ℕ} [NeZero f] (hm : 1 ≤ m) (hn : 1 ≤ n) (hc_pos : 1 ≤ c)
    (hc : c.Coprime (f * p)) (y : ZMod (f * p ^ n)) :
    PadicInt.toZModPow n
        (Padic.lift (regHurwitzDiff m (f * p ^ n) c y : ℚ_[p])
          (norm_regHurwitzDiff_le_one hm hc_pos (coprime_mul_pow_mul_prime n hc) y)) =
      (y.val : ZMod (p ^ n)) ^ (m - 1) *
        PadicInt.toZModPow n
          (Padic.lift (regHurwitzDiff 1 (f * p ^ n) c y : ℚ_[p])
            (norm_regHurwitzDiff_le_one (le_refl 1) hc_pos
              (coprime_mul_pow_mul_prime n hc) y)) := by
  have hcn := coprime_mul_pow_mul_prime n hc
  have hc_pow : c.Coprime (f * p ^ n) := (Nat.coprime_mul_iff_right.mp hcn).1
  obtain ⟨r, hr_mem, heq⟩ := exists_mem_integer_regHurwitzDiff_sub hm hn hc_pos hc_pow
    (Or.inl hp2) y
  simp only [hp2, ↓reduceIte] at heq
  set lhs : ℤ_[p] :=
    Padic.lift (regHurwitzDiff m (f * p ^ n) c y : ℚ_[p])
      (norm_regHurwitzDiff_le_one hm hc_pos hcn y)
  set w1 : ℤ_[p] :=
    Padic.lift (regHurwitzDiff 1 (f * p ^ n) c y : ℚ_[p])
      (norm_regHurwitzDiff_le_one (le_refl 1) hc_pos hcn y)
  set r_lift : ℤ_[p] := Padic.lift (r : ℚ_[p]) (padic_norm_le_one_of_mem_integer hr_mem)
  suffices hmod : PadicInt.toZModPow n lhs =
      PadicInt.toZModPow n ((y.val : ℤ_[p]) ^ (m - 1) * w1) by
    rw [map_mul, map_pow, map_natCast] at hmod
    exact hmod
  rw [PadicInt.toZModPow_eq_iff_dvd_sub]
  refine ⟨-r_lift, ?_⟩
  apply PadicInt.coe_inj.mp
  push_cast
  rw [PadicInt.coe_lift, PadicInt.coe_lift, PadicInt.coe_lift]
  have hcast := congrArg (Rat.castHom ℚ_[p]) heq
  simp only [map_sub, map_mul, map_pow, map_natCast, Rat.coe_castHom] at hcast
  linear_combination -hcast

/-- Denominator non-divisibility: if $p$ is prime and $\gcd(c, f p) = 1$, then
$p \nmid \mathrm{den}(\Delta_{m, c}(f, a))$. -/
theorem not_dvd_den_regHurwitzDiff {p : ℕ} (hp : p.Prime) {m f c : ℕ} [NeZero f]
    (hm : 1 ≤ m) (hc_pos : 1 ≤ c) (hc : c.Coprime (f * p)) (a : ZMod f) :
    ¬ p ∣ (regHurwitzDiff m f c a).den := by
  let inst : Fact p.Prime := ⟨hp⟩
  exact Rat.padicValuation_le_one_iff.mp (mem_integer_regHurwitzDiff hm hc_pos hc a)

/-- Universal Bernoulli-conductor denominator
$D_{m, f} = m \cdot f \cdot \mathrm{lcm}_{1 \le j \le m} \mathrm{den}(B_j / j)$. -/
def bernoulliConductorDenom (m f : ℕ) : ℕ :=
  m * f * (Finset.Icc 1 m).lcm (fun j ↦ (bernoulli j / (j : ℚ)).den)

/-- Strict lower bound $1 < D_{m, f}$ for $m \ge 1$ and $f \ge 1$. -/
theorem one_lt_bernoulliConductorDenom {m f : ℕ} (hm : 1 ≤ m) [NeZero f] :
    1 < bernoulliConductorDenom m f := by
  rw [bernoulliConductorDenom]
  have h1_mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  have hdvd2 : 2 ∣ (Finset.Icc 1 m).lcm (fun j ↦ (bernoulli j / (j : ℚ)).den) := by
    have hden2 : (bernoulli 1 / (1 : ℚ)).den = 2 := by
      rw [bernoulli_one]
      norm_num
    rw [← hden2]
    exact Finset.dvd_lcm h1_mem
  have hlcm_pos : 0 < (Finset.Icc 1 m).lcm (fun j ↦ (bernoulli j / (j : ℚ)).den) := by
    refine Nat.pos_of_ne_zero ?_
    rw [Finset.lcm_ne_zero_iff]
    intro j _
    exact (bernoulli j / (j : ℚ)).pos.ne'
  have hlcm_ge2 : 2 ≤ (Finset.Icc 1 m).lcm (fun j ↦ (bernoulli j / (j : ℚ)).den) :=
    Nat.le_of_dvd hlcm_pos hdvd2
  have hmf_pos : 1 ≤ m * f := Nat.mul_pos hm (Nat.pos_of_ne_zero (NeZero.ne f))
  nlinarith

private lemma mem_integer_partialHurwitzZeta_of_not_dvd {p m f : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) [NeZero f] (hnot : ¬ p ∣ bernoulliConductorDenom m f) (a : ZMod f) :
    partialHurwitzZeta m f a ∈ (Rat.padicValuation p).integer := by
  let Rp : Subring ℚ := (Rat.padicValuation p).integer
  have hmf_not : ¬ p ∣ m * f := fun h ↦ hnot (dvd_mul_of_dvd_left h _)
  have hm_not : ¬ p ∣ m := fun h ↦ hmf_not (dvd_mul_of_dvd_left h f)
  have hf_not : ¬ p ∣ f := fun h ↦ hmf_not (dvd_mul_of_dvd_right h m)
  have hlcm_not : ¬ p ∣ (Finset.Icc 1 m).lcm (fun j ↦ (bernoulli j / (j : ℚ)).den) :=
    fun h ↦ hnot (dvd_mul_of_dvd_right h (m * f))
  have h2_not : ¬ p ∣ 2 := by
    have hden2 : (bernoulli 1 / (1 : ℚ)).den = 2 := by
      rw [bernoulli_one]
      norm_num
    exact fun hp2 ↦ hlcm_not (dvd_trans (hden2 ▸ hp2)
      (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)))
  rw [partialHurwitzZeta_expand hm a]
  refine Rp.sub_mem (Rp.add_mem ?_ ?_) (Rp.sum_mem fun j hj ↦ ?_)
  · rw [div_eq_mul_inv, mul_inv]
    exact Rp.neg_mem (Rp.mul_mem (pow_mem (natCast_mem Rp a.val) m)
      (Rp.mul_mem (inv_natCast_mem_padicIntegerSubring hm hm_not)
        (inv_natCast_mem_padicIntegerSubring (Nat.pos_of_ne_zero (NeZero.ne f)) hf_not)))
  · rw [one_div]
    exact Rp.mul_mem (inv_natCast_mem_padicIntegerSubring (by omega : 0 < 2) h2_not)
      (pow_mem (natCast_mem Rp a.val) _)
  · obtain ⟨hj2, hjm⟩ := Finset.mem_Icc.mp hj
    have hj1 : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hjm⟩
    have hbj_not : ¬ p ∣ (bernoulli j / (j : ℚ)).den :=
      fun h ↦ hlcm_not (dvd_trans h (Finset.dvd_lcm hj1))
    exact Rp.mul_mem
      (Rp.mul_mem
        (Rp.mul_mem (natCast_mem Rp _) (mem_padicIntegerSubring_of_not_dvd_den hbj_not))
        (pow_mem (natCast_mem Rp f) _))
      (pow_mem (natCast_mem Rp a.val) _)

/-- **Global $\mathbb{Z}$-Integrality**: whenever $\gcd(c, D_{m, f}) = 1$, $\Delta_{m, c}(f, a)$ has
reduced denominator $1$. -/
theorem den_regHurwitzDiff_eq_one {m f c : ℕ} [NeZero f] (hm : 1 ≤ m)
    (hc : c.Coprime (bernoulliConductorDenom m f)) (a : ZMod f) :
    (regHurwitzDiff m f c a).den = 1 := by
  have hD_gt1 : 1 < bernoulliConductorDenom m f := one_lt_bernoulliConductorDenom hm
  have hc_pos : 1 ≤ c := by
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [Nat.coprime_zero_left] at hc
      exact absurd hc (by omega)
    · exact Nat.pos_of_ne_zero hc0
  have hcf : c.Coprime f :=
    hc.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left f m) _)
  by_contra hne1
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
  by_cases hpc : p ∣ c
  · have hp_not_D : ¬ p ∣ bernoulliConductorDenom m f := by
      intro hpD
      have h1 : p ∣ Nat.gcd c (bernoulliConductorDenom m f) := Nat.dvd_gcd hpc hpD
      rw [hc] at h1
      exact hp.not_dvd_one h1
    let inst : Fact p.Prime := ⟨hp⟩
    let Rp : Subring ℚ := (Rat.padicValuation p).integer
    have hmem : regHurwitzDiff m f c a ∈ Rp :=
      Rp.sub_mem (mem_integer_partialHurwitzZeta_of_not_dvd hm hp_not_D a)
        (Rp.mul_mem (pow_mem (natCast_mem Rp c) m)
          (mem_integer_partialHurwitzZeta_of_not_dvd hm hp_not_D _))
    exact (Rat.padicValuation_le_one_iff.mp hmem) hp_dvd
  · have hcp_cop : c.Coprime (f * p) :=
      Nat.coprime_mul_iff_right.mpr ⟨hcf, (hp.coprime_iff_not_dvd.mpr hpc).symm⟩
    exact not_dvd_den_regHurwitzDiff hp hm hc_pos hcp_cop a hp_dvd

end CoatesSinnottIntegrality

/-! ### 3. Explicit Evaluations and Denominator Sharpness -/

section EvaluationsAndSharpness

/-- Sharpness 1: the untwisted Hurwitz value $\zeta_1(-1, 0) = -1/12$ is not an integer. -/
theorem partialHurwitzZeta_two_one_not_int :
    (partialHurwitzZeta 2 1 0).den = 12 ∧ ¬ ∃ z : ℤ, (z : ℚ) = partialHurwitzZeta 2 1 0 := by
  rw [partialHurwitzZeta_two_mod_one]
  refine ⟨by norm_num, ?_⟩
  rintro ⟨z, hz⟩
  have hden := congrArg Rat.den hz
  norm_num at hden

/-- Explicit evaluation $D_{2, 1} = 24$. -/
theorem bernoulliConductorDenom_two_one :
    bernoulliConductorDenom 2 1 = 24 := by
  rw [bernoulliConductorDenom]
  have hicc : Finset.Icc 1 2 = {1, 2} := by decide
  have hd1 : (bernoulli 1 / 1).den = 2 := by
    rw [bernoulli_one]
    norm_num
  have hd2 : (bernoulli 2 / 2).den = 12 := by
    rw [bernoulli_two]
    norm_num
  rw [hicc, Finset.lcm_insert, Finset.lcm_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, normalize_eq, hd1, hd2]
  decide

/-- Explicit integrality at $f = 1, m = 2$ whenever $\gcd(c, 6) = 1$:
$\Delta_{2, c}(1, 0) = (c^2 - 1) / 12 \in \mathbb{Z}$. -/
theorem regHurwitzDiff_two_one_int_of_coprime_six {c : ℕ} (hc : c.Coprime 6) :
    regHurwitzDiff 2 1 c 0 = ((c : ℚ) ^ 2 - 1) / 12 ∧
      (regHurwitzDiff 2 1 c 0).den = 1 := by
  have hval : regHurwitzDiff 2 1 c 0 = ((c : ℚ) ^ 2 - 1) / 12 := by
    rw [regHurwitzDiff, partialHurwitzZeta_two_mod_one, partialHurwitzZeta_two_mod_one]
    ring
  have hc24 : c.Coprime (bernoulliConductorDenom 2 1) := by
    rw [bernoulliConductorDenom_two_one]
    obtain ⟨hc2, hc3⟩ := (show 6 = 2 * 3 by norm_num) ▸ hc |> Nat.coprime_mul_iff_right.mp
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
    exact Nat.coprime_mul_iff_right.mpr ⟨hc2.pow_right 3, hc3⟩
  exact ⟨hval, den_regHurwitzDiff_eq_one (by omega) hc24 0⟩

/-- Sharpness 2a: at $c = 2$ ($\gcd(2, 6) > 1$), $\Delta_{2, 2}(1, 0) = 1/4 \notin \mathbb{Z}$. -/
theorem regHurwitzDiff_two_one_two_not_int :
    regHurwitzDiff 2 1 2 0 = 1 / 4 ∧ ¬ ∃ z : ℤ, (z : ℚ) = regHurwitzDiff 2 1 2 0 := by
  have hv : regHurwitzDiff 2 1 2 0 = 1 / 4 := by
    rw [regHurwitzDiff, partialHurwitzZeta_two_mod_one, partialHurwitzZeta_two_mod_one]
    norm_num
  refine ⟨hv, ?_⟩
  rintro ⟨z, hz⟩
  have hden := congrArg Rat.den (hz.trans hv)
  norm_num at hden

/-- Sharpness 2b: at $c = 3$ ($\gcd(3, 6) > 1$), $\Delta_{2, 3}(1, 0) = 2/3 \notin \mathbb{Z}$. -/
theorem regHurwitzDiff_two_one_three_not_int :
    regHurwitzDiff 2 1 3 0 = 2 / 3 ∧ ¬ ∃ z : ℤ, (z : ℚ) = regHurwitzDiff 2 1 3 0 := by
  have hv : regHurwitzDiff 2 1 3 0 = 2 / 3 := by
    rw [regHurwitzDiff, partialHurwitzZeta_two_mod_one, partialHurwitzZeta_two_mod_one]
    norm_num
  refine ⟨hv, ?_⟩
  rintro ⟨z, hz⟩
  have hden := congrArg Rat.den (hz.trans hv)
  norm_num at hden

end EvaluationsAndSharpness

end Stickelberger
