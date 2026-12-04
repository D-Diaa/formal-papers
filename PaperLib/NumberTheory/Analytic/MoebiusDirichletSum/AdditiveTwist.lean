module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.Analytic.MoebiusDirichletSum.CharSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Siegel–Walfisz Bounds for Additive-Character Möbius Sums and Progressions

This module transfers character-twisted Siegel–Walfisz bounds from
`PaperLib.NumberTheory.Analytic.MoebiusDirichletSum.CharSum` to rational additive twists
`e(n a / q)` and arithmetic progressions:

- `ArithmeticFunction.exists_norm_sum_moebius_stdExp_rat_le`: via divisor-coprime splitting
  `n = d * m` (`d = gcd(n, q)`) and `DirichletCharacter` orthogonality, proves
  `‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * exp (2 * π * I * (n * a / q))‖` by
  `C * x * (log x) ^ (-B)` for `x ≥ 2`, `1 ≤ q ≤ (log x) ^ A`, and `a : ℤ`.
- `ArithmeticFunction.exists_norm_sum_moebius_mod_le`: finite Fourier inversion deduces the
  corresponding progression estimate `‖∑_{n ≤ x, n ≡ a [MOD q]} μ(n)‖ ≤ C * x * (log x) ^ (-B)`.
- `ArithmeticFunction.exists_moebius_siegel_walfisz_witness`: concrete non-vacuity witness at
  `A = B = 1`, `x = exp 2`, `q = 2`, `a = 1`.

## Main declarations

- `ArithmeticFunction.exists_norm_sum_moebius_stdExp_rat_le`
- `ArithmeticFunction.exists_norm_sum_moebius_mod_le`
- `ArithmeticFunction.exists_moebius_siegel_walfisz_witness`
-/

@[expose] public section

open Complex Finset Real
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

private lemma coprime_div_gcd_of_squarefree {n q : ℕ} (hsq : Squarefree n) :
    Nat.Coprime (n / Nat.gcd n q) q := by
  by_contra hncop
  obtain ⟨p, hp_pr, hp_m, hp_q⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  have hd_dvd_n : Nat.gcd n q ∣ n := Nat.gcd_dvd_left n q
  have hm_dvd_n : n / Nat.gcd n q ∣ n := Nat.div_dvd_of_dvd hd_dvd_n
  have hp_dvd_d : p ∣ Nat.gcd n q := Nat.dvd_gcd (hp_m.trans hm_dvd_n) hp_q
  have hp2 : p * p ∣ Nat.gcd n q * (n / Nat.gcd n q) := mul_dvd_mul hp_dvd_d hp_m
  rw [Nat.mul_div_cancel' hd_dvd_n] at hp2
  exact hp_pr.not_isUnit (hsq p hp2)

private lemma sum_Icc_moebius_mul_eq_sum_divisors (x : ℝ) (hx : 0 ≤ x) (q : ℕ) (hq : 1 ≤ q)
    (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * f n =
      ∑ d ∈ q.divisors, (moebius d : ℂ) *
        ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊,
          if Nat.Coprime m q then (moebius m : ℂ) * f (d * m) else 0 := by
  classical
  have hq0 : q ≠ 0 := by omega
  let S_lhs : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.Coprime (n / Nat.gcd n q) q)
  have h_lhs_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * f n =
      ∑ n ∈ S_lhs, (moebius n : ℂ) * f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hcop
    · rfl
    · have hnsq : ¬ Squarefree n := fun hsq ↦ hcop (coprime_div_gcd_of_squarefree hsq)
      simp [moebius_eq_zero_of_not_squarefree hnsq]
  let T_rhs : Finset (Σ _d : ℕ, ℕ) :=
    q.divisors.sigma fun d ↦ (Finset.Icc 1 ⌊x / d⌋₊).filter (fun m ↦ Nat.Coprime m q)
  have h_rhs_eq : (∑ d ∈ q.divisors, (moebius d : ℂ) *
      ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊,
        if Nat.Coprime m q then (moebius m : ℂ) * f (d * m) else 0) =
      ∑ p ∈ T_rhs, (moebius p.1 : ℂ) * ((moebius p.2 : ℂ) * f (p.1 * p.2)) := by
    calc
      (∑ d ∈ q.divisors, (moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊,
            if Nat.Coprime m q then (moebius m : ℂ) * f (d * m) else 0)
        = ∑ d ∈ q.divisors, ∑ m ∈ (Finset.Icc 1 ⌊x / d⌋₊).filter (fun m ↦ Nat.Coprime m q),
            (moebius d : ℂ) * ((moebius m : ℂ) * f (d * m)) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      _ = ∑ p ∈ T_rhs, (moebius p.1 : ℂ) * ((moebius p.2 : ℂ) * f (p.1 * p.2)) := by
          dsimp only [T_rhs]
          exact Finset.sum_sigma' q.divisors
            (fun d ↦ (Finset.Icc 1 ⌊x / d⌋₊).filter (fun m ↦ Nat.Coprime m q))
            (fun d m ↦ (moebius d : ℂ) * ((moebius m : ℂ) * f (d * m)))
  rw [h_lhs_eq, h_rhs_eq]
  refine Finset.sum_nbij' (fun n ↦ ⟨Nat.gcd n q, n / Nat.gcd n q⟩) (fun p ↦ p.1 * p.2)
    (fun n hn ↦ ?_) (fun p hp ↦ ?_) (fun n _ ↦ ?_) (fun p hp ↦ ?_) (fun n hn ↦ ?_)
  · obtain ⟨hnI, hcop⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hnI
    have hd_pos : 0 < Nat.gcd n q := Nat.gcd_pos_of_pos_right n (by omega)
    have hd_dvd_n : Nat.gcd n q ∣ n := Nat.gcd_dvd_left n q
    have hm_pos : 1 ≤ n / Nat.gcd n q := by
      have : Nat.gcd n q ≤ n := Nat.le_of_dvd (by omega) hd_dvd_n
      exact Nat.div_pos this hd_pos
    have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hnx
    have hm_le : n / Nat.gcd n q ≤ ⌊x / (Nat.gcd n q : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg hx (Nat.cast_nonneg _)),
        le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
      have hmul : ((n / Nat.gcd n q : ℕ) : ℝ) * (Nat.gcd n q : ℝ) = (n : ℝ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hd_dvd_n]
      linarith
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n q, hq0⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hcop⟩⟩
  · obtain ⟨hd_mem, hm_mem⟩ := Finset.mem_sigma.mp hp
    have hd_dvd : p.1 ∣ q := (Nat.mem_divisors.mp hd_mem).1
    have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    obtain ⟨hmI, hm_cop⟩ := Finset.mem_filter.mp hm_mem
    obtain ⟨hm1, hmx⟩ := Finset.mem_Icc.mp hmI
    have hm_le : (p.2 : ℝ) ≤ x / p.1 :=
      (Nat.le_floor_iff (div_nonneg hx (Nat.cast_nonneg _))).mp hmx
    have hmul_le : p.1 * p.2 ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff hx, Nat.cast_mul, mul_comm]
      exact (le_div_iff₀ (Nat.cast_pos.mpr hd_pos)).mp hm_le
    have hgcd : Nat.gcd (p.1 * p.2) q = p.1 := Nat.dvd_antisymm
      ((hm_cop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_left _ _))
      (Nat.dvd_gcd (dvd_mul_right p.1 p.2) hd_dvd)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm1, hmul_le⟩, ?_⟩
    rw [hgcd, Nat.mul_div_cancel_left p.2 hd_pos]
    exact hm_cop
  · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n q)
  · obtain ⟨hd_mem, hm_mem⟩ := Finset.mem_sigma.mp hp
    have hd_dvd : p.1 ∣ q := (Nat.mem_divisors.mp hd_mem).1
    have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hm_cop := (Finset.mem_filter.mp hm_mem).2
    have hgcd : Nat.gcd (p.1 * p.2) q = p.1 := Nat.dvd_antisymm
      ((hm_cop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_left _ _))
      (Nat.dvd_gcd (dvd_mul_right p.1 p.2) hd_dvd)
    ext
    · exact hgcd
    · dsimp only
      rw [hgcd, Nat.mul_div_cancel_left p.2 hd_pos]
  · have hcop_dm : Nat.Coprime (Nat.gcd n q) (n / Nat.gcd n q) :=
      (Finset.mem_filter.mp hn).2.symm.coprime_dvd_left (Nat.gcd_dvd_right n q)
    have hmul : Nat.gcd n q * (n / Nat.gcd n q) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n q)
    have hμ := isMultiplicative_moebius.map_mul_of_coprime hcop_dm
    rw [hmul] at hμ
    dsimp only
    rw [hmul, hμ, Int.cast_mul, mul_assoc]

private lemma sum_Icc_coprime_moebius_eq_orthog (M q : ℕ) [NeZero q] (g : ZMod q → ℂ) :
    (∑ m ∈ Finset.Icc 1 M,
        if Nat.Coprime m q then (moebius m : ℂ) * g (m : ZMod q) else 0) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        (∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), g r * χ r⁻¹) *
          ∑ m ∈ Finset.Icc 1 M, (moebius m : ℂ) * χ m := by
  classical
  have htot : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h1 : ((q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      (∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), g r * χ r⁻¹) *
        ∑ m ∈ Finset.Icc 1 M, (moebius m : ℂ) * χ m) =
      ∑ m ∈ Finset.Icc 1 M, (q.totient : ℂ)⁻¹ * (moebius m : ℂ) *
        ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
          g r * ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * χ m := by
    calc
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          (∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), g r * χ r⁻¹) *
            ∑ m ∈ Finset.Icc 1 M, (moebius m : ℂ) * χ m
        = ∑ χ : DirichletCharacter ℂ q, ∑ m ∈ Finset.Icc 1 M,
            ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
              (q.totient : ℂ)⁻¹ * (moebius m : ℂ) * (g r * (χ r⁻¹ * χ m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          calc
            (q.totient : ℂ)⁻¹ * ((∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
                g r * χ r⁻¹) * ((moebius m : ℂ) * χ m))
              = (q.totient : ℂ)⁻¹ * ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
                  (g r * χ r⁻¹) * ((moebius m : ℂ) * χ m) := by rw [Finset.sum_mul]
            _ = ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
                  (q.totient : ℂ)⁻¹ * ((g r * χ r⁻¹) * ((moebius m : ℂ) * χ m)) := by
                rw [Finset.mul_sum]
            _ = ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
                  (q.totient : ℂ)⁻¹ * (moebius m : ℂ) * (g r * (χ r⁻¹ * χ m)) :=
                Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ m ∈ Finset.Icc 1 M, ∑ χ : DirichletCharacter ℂ q,
            ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
              (q.totient : ℂ)⁻¹ * (moebius m : ℂ) * (g r * (χ r⁻¹ * χ m)) := Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc 1 M, (q.totient : ℂ)⁻¹ * (moebius m : ℂ) *
            ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
              g r * ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * χ m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [h1]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner : ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
      g r * ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * χ m =
      if Nat.Coprime m q then g (m : ZMod q) * (q.totient : ℂ) else 0 := by
    have hcong : ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
        g r * ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * χ m =
        ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop),
          if r = (m : ZMod q) then g r * (q.totient : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Finset.mem_filter.mp hr).2 (m : ZMod q)]
      split_ifs <;> simp
    rw [hcong, Finset.sum_ite_eq']
    by_cases hm : Nat.Coprime m q
    · have hmem : (m : ZMod q) ∈ Finset.univ.filter (IsUnit : ZMod q → Prop) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime m q).mpr hm⟩
      simp [hm, hmem]
    · have hnmem : (m : ZMod q) ∉ Finset.univ.filter (IsUnit : ZMod q → Prop) := by
        simp [ZMod.isUnit_iff_coprime, hm]
      simp [hm, hnmem]
  rw [hinner]
  split_ifs
  · field_simp
  · simp

private lemma norm_cexp_two_pi_mul_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_two_pi_mul_I (r : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖ = 1 := by
  rw [show -(2 * Real.pi * Complex.I * (r : ℂ)) = ((-(2 * Real.pi * r) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma cexp_two_pi_mul_nat_mul_int_div_eq (m d q : ℕ) [NeZero q] (a : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * ((d : ℝ) * (a : ℝ)) / q)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((m : ZMod q).val : ℕ) : ℝ) * ((d : ℝ) * (a : ℝ)) / q)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hval : (m : ZMod q).val = m % q := ZMod.val_natCast q m
  have hdiv : (m : ℂ) = (q : ℂ) * ((m / q : ℕ) : ℂ) + ((m % q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod m q).symm
  have hk_cast : ((((m / q : ℕ) : ℤ) * (d : ℤ) * a : ℤ) : ℂ) =
      ((m / q : ℕ) : ℂ) * (d : ℂ) * (a : ℂ) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  have hexp : 2 * Real.pi * Complex.I * ((m : ℂ) * ((d : ℂ) * (a : ℂ)) / (q : ℂ)) =
      2 * Real.pi * Complex.I *
        ((((m : ZMod q).val : ℕ) : ℂ) * ((d : ℂ) * (a : ℂ)) / (q : ℂ)) +
      ((((m / q : ℕ) : ℤ) * (d : ℤ) * a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval, hdiv, hk_cast]
    field_simp
    ring
  simp only [Complex.ofReal_natCast, Complex.ofReal_intCast]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Siegel–Walfisz theorem for the additive-character-twisted Möbius sum.**
For every `A, B > 0`, there exists `C > 0` such that for all `x ≥ 2`, `1 ≤ q ≤ (log x) ^ A`,
and `a : ℤ`,
`‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * Complex.exp (2 * π * I * (n * a / q))‖` is at most
`C * x * (Real.log x) ^ (-B)`. -/
theorem exists_norm_sum_moebius_stdExp_rat_le (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 2 ≤ x →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ℤ),
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (a : ℝ) / q))‖ ≤
          C * x * (Real.log x) ^ (-B) := by
  classical
  obtain ⟨C₁, hC₁_pos, hSW⟩ := exists_norm_sum_moebius_mul_char_le (2 * A) (B + 2 * A)
    (by positivity) (by positivity)
  let M_a : ℝ := 2 * A + 1
  let u₁ : ℝ := max 4 (16 * M_a ^ 2 + 1)
  let C_big : ℝ := C₁ * (2 : ℝ) ^ (B + 2 * A)
  let C_small : ℝ := u₁ ^ B
  refine ⟨max C_big C_small, lt_max_of_lt_left (by positivity), fun x hx q hq hq_le a ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hsmall : Real.log x ≤ u₁
  · have htriv : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (a : ℝ) / q))‖ ≤ x := by
      calc
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (a : ℝ) / q))‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(moebius n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (a : ℝ) / q))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Complex.norm_intCast]
            have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
            have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (a : ℝ) / q))‖ = 1 := by
              simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
                Complex.ofReal_intCast] using norm_cexp_two_pi_mul_I ((n : ℝ) * (a : ℝ) / q)
            rw [hexp1, mul_one]; exact hμ
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le (by linarith)
    have hpow : (1 : ℝ) ≤ u₁ ^ B * (Real.log x) ^ (-B) := by
      rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hlogx_pos B)]
      exact Real.rpow_le_rpow hlogx_pos.le hsmall hB.le
    have hx0 : 0 ≤ x := by linarith
    calc
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (a : ℝ) / q))‖
        ≤ x := htriv
      _ ≤ x * (u₁ ^ B * (Real.log x) ^ (-B)) := le_mul_of_one_le_right hx0 hpow
      _ = C_small * x * (Real.log x) ^ (-B) := by dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * (Real.log x) ^ (-B) := by gcongr; exact le_max_right _ _
  · push Not at hsmall
    let hnq : NeZero q := ⟨by omega⟩
    have hlogx4 : 4 ≤ Real.log x := (le_max_left 4 _).trans hsmall.le
    have hsplit := sum_Icc_moebius_mul_eq_sum_divisors x (by linarith) q hq
      (fun n ↦ Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (a : ℝ) / q)))
    rw [hsplit]
    have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
    have hcard_char : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hcard_units : ((Finset.univ.filter (IsUnit : ZMod q → Prop)).card : ℝ) = q.totient := by
      have h1 : (Finset.univ.filter (IsUnit : ZMod q → Prop)).card = Fintype.card (ZMod q)ˣ := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.ofBijective
          (fun x : {z : ZMod q // z ∈ Finset.univ.filter (IsUnit : ZMod q → Prop)} ↦
            (Finset.mem_filter.mp x.2).2.unit)
          ⟨fun x y h ↦ Subtype.ext (by
            have h' := congrArg Units.val h
            simpa using h'),
           fun u ↦ ⟨⟨(u : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩,
            by ext; simp⟩⟩)
      rw [h1, ZMod.card_units_eq_totient]
    have hdiv_card : (q.divisors.card : ℝ) ≤ q := by
      have : q.divisors ⊆ Finset.Icc 1 q := fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd (NeZero.pos q) (Nat.dvd_of_mem_divisors hd)⟩
      exact_mod_cast (Finset.card_le_card this).trans (by simp)
    have hinner_bd : ∀ d ∈ q.divisors,
        ‖∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊,
          if Nat.Coprime m q then
            (moebius m : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * (a : ℝ) / q))
          else 0‖ ≤
          C_big * (x / d) * (Real.log x) ^ (-B - A) := by
      intro d hd
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_le_q : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd_dvd
      have hlogd : Real.log d ≤ A * Real.log (Real.log x) := by
        calc
          Real.log d ≤ Real.log q := Real.log_le_log (Nat.cast_pos.mpr hd_pos) hd_le_q
          _ ≤ Real.log ((Real.log x) ^ A) := Real.log_le_log (by exact_mod_cast hq) hq_le
          _ = A * Real.log (Real.log x) := Real.log_rpow hlogx_pos A
      have hloglog : Real.log (Real.log x) ≤ 2 * Real.sqrt (Real.log x) := by
        have h1 := Real.add_one_le_exp ((1 / 2 : ℝ) * Real.log (Real.log x))
        rw [mul_comm, ← Real.rpow_def_of_pos hlogx_pos] at h1
        rw [Real.sqrt_eq_rpow]
        linarith only [h1]
      have hlogd_half : Real.log d ≤ (1 / 2 : ℝ) * Real.log x := by
        have hMa : 2 * A ≤ M_a := by dsimp only [M_a]; linarith
        have hsq_le : 4 * M_a ≤ Real.sqrt (Real.log x) := by
          have : 16 * M_a ^ 2 ≤ Real.log x := le_trans (by
            have := le_max_right (4 : ℝ) (16 * M_a ^ 2 + 1)
            linarith) hsmall.le
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * M_a)]
          exact Real.sqrt_le_sqrt (by linarith)
        have hsq_mul : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
          Real.mul_self_sqrt hlogx_pos.le
        calc
          Real.log d ≤ A * (2 * Real.sqrt (Real.log x)) := by
            nlinarith [hlogd, hloglog, hA.le]
          _ ≤ M_a * Real.sqrt (Real.log x) := by nlinarith [Real.sqrt_nonneg (Real.log x)]
          _ ≤ (Real.sqrt (Real.log x) / 4) * Real.sqrt (Real.log x) := by
              exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          _ ≤ (1 / 2 : ℝ) * Real.log x := by nlinarith
      have hlog_xd : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / d) := by
        rw [Real.log_div (by linarith) (Nat.cast_pos.mpr hd_pos).ne']
        linarith
      have hxd_ge : 2 ≤ x / d := by
        have h1 : Real.exp 2 ≤ x / d := by
          rw [← Real.exp_log (div_pos (by linarith) (Nat.cast_pos.mpr hd_pos))]
          exact Real.exp_le_exp.mpr (by linarith)
        have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        linarith
      have hq_le_xd : (q : ℝ) ≤ (Real.log (x / d)) ^ (2 * A) := by
        have h1 : Real.log x ≤ (Real.log (x / d)) ^ 2 := by
          have : (2 : ℝ) ≤ Real.log (x / d) := by linarith
          nlinarith
        calc
          (q : ℝ) ≤ (Real.log x) ^ A := hq_le
          _ ≤ ((Real.log (x / d)) ^ 2) ^ A :=
              Real.rpow_le_rpow hlogx_pos.le h1 hA.le
          _ = (Real.log (x / d)) ^ (2 * A) := by
              rw [← Real.rpow_natCast (Real.log (x / d)) 2, ← Real.rpow_mul (by linarith)]
              push_cast; ring_nf
      let g : ZMod q → ℂ := fun r ↦
        Complex.exp (2 * Real.pi * Complex.I * ((r.val : ℝ) * ((d : ℝ) * (a : ℝ)) / q))
      have hcongr : ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊,
          (if Nat.Coprime m q then
            (moebius m : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * (a : ℝ) / q))
          else 0) =
          ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊,
            if Nat.Coprime m q then (moebius m : ℂ) * g (m : ZMod q) else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs
        · congr 1
          have h1 : Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * (a : ℝ) / q)) =
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * ((d : ℝ) * (a : ℝ)) / q)) := by
            simp only [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
              Complex.ofReal_intCast]
            congr 1; ring
          rw [h1]
          exact cexp_two_pi_mul_nat_mul_int_div_eq m d q a
        · rfl
      rw [hcongr, sum_Icc_coprime_moebius_eq_orthog ⌊x / d⌋₊ q g, norm_mul, norm_inv,
        Complex.norm_natCast]
      have hg_norm : ∀ r : ZMod q, ‖g r‖ = 1 := fun r ↦ by
        dsimp only [g]
        simpa [Complex.ofReal_natCast, Complex.ofReal_intCast] using
          norm_cexp_two_pi_mul_I ((r.val : ℝ) * ((d : ℝ) * (a : ℝ)) / q)
      have hsum_chi : ∀ χ : DirichletCharacter ℂ q,
          ‖(∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), g r * χ r⁻¹) *
              ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (moebius m : ℂ) * χ m‖ ≤
            q.totient * (C₁ * (x / d) * (Real.log (x / d)) ^ (-(B + 2 * A))) := by
        intro χ
        rw [norm_mul]
        have h1 : ‖∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), g r * χ r⁻¹‖ ≤ q.totient := by
          calc
            ‖∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), g r * χ r⁻¹‖
              ≤ ∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), ‖g r * χ r⁻¹‖ := norm_sum_le _ _
            _ ≤ ∑ _r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), (1 : ℝ) :=
                Finset.sum_le_sum fun r _ ↦ by
                  rw [norm_mul, hg_norm, one_mul]; exact χ.norm_le_one _
            _ = q.totient := by simp [hcard_units]
        exact mul_le_mul h1 (hSW (x / d) hxd_ge q hq hq_le_xd χ) (norm_nonneg _) (by positivity)
      have hsum_all : ‖∑ χ : DirichletCharacter ℂ q,
          (∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), g r * χ r⁻¹) *
            ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (moebius m : ℂ) * χ m‖ ≤
          (q.totient : ℝ) * (q.totient * (C₁ * (x / d) * (Real.log (x / d)) ^ (-(B + 2 * A)))) := by
        calc
          ‖∑ χ : DirichletCharacter ℂ q, _‖
            ≤ ∑ χ : DirichletCharacter ℂ q,
                ‖(∑ r ∈ Finset.univ.filter (IsUnit : ZMod q → Prop), g r * χ r⁻¹) *
                  ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, (moebius m : ℂ) * χ m‖ := norm_sum_le _ _
          _ ≤ ∑ _χ : DirichletCharacter ℂ q,
                (q.totient * (C₁ * (x / d) * (Real.log (x / d)) ^ (-(B + 2 * A)))) :=
              Finset.sum_le_sum fun χ _ ↦ hsum_chi χ
          _ = (q.totient : ℝ) *
                (q.totient * (C₁ * (x / d) * (Real.log (x / d)) ^ (-(B + 2 * A)))) := by
              simp [hcard_char]
      have htot_le_q : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
      have hlog_xd_pos : 0 < Real.log (x / d) := by linarith
      have hlog_cmp : (Real.log (x / d)) ^ (-(B + 2 * A)) ≤
          (2 : ℝ) ^ (B + 2 * A) * (Real.log x) ^ (-B - 2 * A) := by
        rw [show -B - 2 * A = -(B + 2 * A) by ring, Real.rpow_neg hlog_xd_pos.le,
          Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv]
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _),
          inv_mul_le_iff₀ (Real.rpow_pos_of_pos hlog_xd_pos _),
          ← Real.mul_rpow hlog_xd_pos.le zero_le_two]
        exact Real.rpow_le_rpow hlogx_pos.le (by linarith) (by positivity)
      have hxd_nn : 0 ≤ C₁ * (x / d) * (Real.log (x / d)) ^ (-(B + 2 * A)) :=
        mul_nonneg (mul_nonneg hC₁_pos.le (div_nonneg (by linarith) (Nat.cast_nonneg d)))
          (Real.rpow_nonneg hlog_xd_pos.le _)
      calc
        (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, _‖
          ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) *
              (q.totient * (C₁ * (x / d) * (Real.log (x / d)) ^ (-(B + 2 * A))))) :=
            mul_le_mul_of_nonneg_left hsum_all (by positivity)
        _ = (q.totient : ℝ) * (C₁ * (x / d) * (Real.log (x / d)) ^ (-(B + 2 * A))) :=
            inv_mul_cancel_left₀ htot_pos.ne' _
        _ ≤ (q : ℝ) * (C₁ * (x / d) * ((2 : ℝ) ^ (B + 2 * A) * (Real.log x) ^ (-B - 2 * A))) :=
            mul_le_mul htot_le_q (mul_le_mul_of_nonneg_left hlog_cmp (by positivity)) hxd_nn
              (by positivity)
        _ ≤ (Real.log x) ^ A * (C_big * (x / d) * (Real.log x) ^ (-B - 2 * A)) := by
            dsimp only [C_big]
            have h1 : (q : ℝ) * (C₁ * (x / d) *
                  ((2 : ℝ) ^ (B + 2 * A) * (Real.log x) ^ (-B - 2 * A))) =
                (q : ℝ) * (C₁ * (2 : ℝ) ^ (B + 2 * A) * (x / d) *
                  (Real.log x) ^ (-B - 2 * A)) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right hq_le (by positivity)
        _ = C_big * (x / d) * ((Real.log x) ^ A * (Real.log x) ^ (-B - 2 * A)) := by ring
        _ = C_big * (x / d) * (Real.log x) ^ (-B - A) := by
            rw [← Real.rpow_add hlogx_pos]; congr 2; ring
    calc
      ‖∑ d ∈ q.divisors, (moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊,
            if Nat.Coprime m q then
              (moebius m : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * (a : ℝ) / q))
            else 0‖
        ≤ ∑ d ∈ q.divisors, ‖(moebius d : ℂ) *
            ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊,
              if Nat.Coprime m q then
                (moebius m : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (((d * m : ℕ) : ℝ) * (a : ℝ) / q))
              else 0‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ q.divisors, C_big * (x / d) * (Real.log x) ^ (-B - A) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [norm_mul, Complex.norm_intCast]
          have hμ : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
          exact (mul_le_mul hμ (hinner_bd d hd) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ ≤ ∑ _d ∈ q.divisors, C_big * x * (Real.log x) ^ (-B - A) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
          have hxd : x / d ≤ x := div_le_self (by linarith) hd1
          gcongr
      _ = (q.divisors.card : ℝ) * (C_big * x * (Real.log x) ^ (-B - A)) := by simp
      _ ≤ (Real.log x) ^ A * (C_big * x * (Real.log x) ^ (-B - A)) := by
          have hle : (q.divisors.card : ℝ) ≤ (Real.log x) ^ A := hdiv_card.trans hq_le
          gcongr
      _ = C_big * x * ((Real.log x) ^ A * (Real.log x) ^ (-B - A)) := by ring
      _ = C_big * x * (Real.log x) ^ (-B) := by
          rw [← Real.rpow_add hlogx_pos]; congr 2; ring
      _ ≤ max C_big C_small * x * (Real.log x) ^ (-B) := by gcongr; exact le_max_left _ _

private lemma sum_range_cexp_sub_div_eq_ite {n a q : ℕ} (hq : 1 ≤ q) :
    ∑ b ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (a : ℝ)) * (b : ℝ) / q)) =
      if n % q = a % q then (q : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (a : ℝ)) / q))
  have hsum : ∑ b ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (a : ℝ)) * (b : ℝ) / q)) =
      ∑ b ∈ Finset.range q, w ^ b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    simp only [Complex.ofReal_natCast]
    congr 1; ring
  rw [hsum]
  have hwq : w ^ q = 1 := by
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (q : ℂ) * (2 * Real.pi * Complex.I * (((n : ℂ) - (a : ℂ)) / (q : ℂ))) =
        (((n : ℤ) - (a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp
    simp only [Complex.ofReal_natCast] at heq ⊢
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hmod
  · have h1 : (n : ℤ) % (q : ℤ) = (a : ℤ) % (q : ℤ) := by exact_mod_cast hmod
    have hdvd : (q : ℤ) ∣ (n : ℤ) - (a : ℤ) :=
      Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
    obtain ⟨k, hk⟩ := hdvd
    have hw1 : w = 1 := by
      dsimp only [w]
      have hkc : ((n : ℂ) - (a : ℂ)) = (q : ℂ) * (k : ℂ) := by exact_mod_cast hk
      have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : 2 * Real.pi * Complex.I * (((n : ℂ) - (a : ℂ)) / (q : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hkc]; field_simp
      simp only [Complex.ofReal_natCast]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    simp [hw1]
  · have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨k, hk⟩ := hw1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv := congrArg (· / (2 * Real.pi * Complex.I)) hk
      rw [mul_div_cancel_left₀ _ h2pi, mul_div_cancel_right₀ _ h2pi] at hdiv
      have hdiv' : (((((n : ℝ) - (a : ℝ)) / (q : ℝ)) : ℝ) : ℂ) = (k : ℂ) := by
        simpa [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast] using hdiv
      have hreal := congrArg Complex.re hdiv'
      simp only [Complex.ofReal_re, Complex.intCast_re] at hreal
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzq : ((n : ℤ) - (a : ℤ)) = k * (q : ℤ) := by
        have h1 : (n : ℝ) - (a : ℝ) = (k : ℝ) * (q : ℝ) := (div_eq_iff hq0).mp hreal
        exact_mod_cast h1
      have hdvd : (q : ℤ) ∣ (n : ℤ) - (a : ℤ) := ⟨k, by linarith⟩
      have h1 : (n : ℤ) % (q : ℤ) = (a : ℤ) % (q : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdvd)
      exact hmod (by exact_mod_cast h1)
    have hmul := mul_geom_sum w q
    rw [hwq, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw_ne)

/-- **Siegel–Walfisz theorem for the Möbius function in arithmetic progressions.**
For every `A, B > 0`, there exists `C > 0` such that for all `x ≥ 2`, `1 ≤ q ≤ (log x) ^ A`,
and `a : ℕ`,
`‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℂ)‖` is at most
`C * x * (Real.log x) ^ (-B)`. -/
theorem exists_norm_sum_moebius_mod_le (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q a : ℕ), 2 ≤ x → 1 ≤ q →
      (q : ℝ) ≤ (Real.log x) ^ A →
      ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℂ)‖ ≤
        C * x * (Real.log x) ^ (-B) := by
  obtain ⟨C, hC_pos, hSW⟩ := exists_norm_sum_moebius_stdExp_rat_le A B hA hB
  refine ⟨C, hC_pos, fun x q a hx hq hq_le ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hident : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℂ)) =
      (q : ℂ)⁻¹ * ∑ b ∈ Finset.range q,
        Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * (b : ℝ) / q))) *
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (b : ℝ) / q)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hterm : ∑ b ∈ Finset.range q,
        (q : ℂ)⁻¹ * (Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * (b : ℝ) / q))) *
          ((moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (b : ℝ) / q)))) =
        (q : ℂ)⁻¹ * (moebius n : ℂ) * ∑ b ∈ Finset.range q,
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (a : ℝ)) * (b : ℝ) / q)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hexp : Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * (b : ℝ) / q))) *
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (b : ℝ) / q)) =
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (a : ℝ)) * (b : ℝ) / q)) := by
        rw [← Complex.exp_add]
        simp only [Complex.ofReal_natCast]
        congr 1; ring
      calc
        (q : ℂ)⁻¹ * (Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * (b : ℝ) / q))) *
            ((moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (b : ℝ) / q))))
          = (q : ℂ)⁻¹ * (moebius n : ℂ) *
              (Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * (b : ℝ) / q))) *
                Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (b : ℝ) / q))) := by ring
        _ = (q : ℂ)⁻¹ * (moebius n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (a : ℝ)) * (b : ℝ) / q)) := by
            rw [hexp]
    rw [hterm, sum_range_cexp_sub_div_eq_ite hq]
    split_ifs
    · field_simp
    · simp
  rw [hident, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_bd : ‖∑ b ∈ Finset.range q,
      Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * (b : ℝ) / q))) *
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (b : ℝ) / q))‖ ≤
      (q : ℝ) * (C * x * (Real.log x) ^ (-B)) := by
    calc
      ‖∑ b ∈ Finset.range q, _‖
        ≤ ∑ b ∈ Finset.range q,
            ‖Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * (b : ℝ) / q))) *
              ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
                (moebius n : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (b : ℝ) / q))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _b ∈ Finset.range q, (C * x * (Real.log x) ^ (-B)) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [norm_mul]
          have hexp1 :
              ‖Complex.exp (-(2 * Real.pi * Complex.I * ((a : ℝ) * (b : ℝ) / q)))‖ = 1 := by
            simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
              norm_cexp_neg_two_pi_mul_I ((a : ℝ) * (b : ℝ) / q)
          rw [hexp1, one_mul]
          simpa using hSW x hx q hq hq_le (b : ℤ)
      _ = (q : ℝ) * (C * x * (Real.log x) ^ (-B)) := by simp
  calc
    (q : ℝ)⁻¹ * ‖∑ b ∈ Finset.range q, _‖
      ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (C * x * (Real.log x) ^ (-B))) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = C * x * (Real.log x) ^ (-B) := inv_mul_cancel_left₀ hq_pos.ne' _

/-- **Concrete non-vacuity witness for the Möbius Siegel–Walfisz theorems.**
Exhibits concrete parameters `x = exp 2`, `q = 2`, `a = 1` satisfying the hypotheses at `A = B = 1`
with nonzero additive-twist and arithmetic-progression Möbius sums bounded by
`C * x * (Real.log x) ^ (-1)`. -/
theorem exists_moebius_siegel_walfisz_witness :
    ∃ C > 0,
      let x : ℝ := Real.exp 2
      let q : ℕ := 2
      let a : ℕ := 1
      2 ≤ x ∧ 1 ≤ q ∧ (q : ℝ) ≤ (Real.log x) ^ (1 : ℝ) ∧
        0 < ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((a : ℤ) : ℝ) / q))‖ ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (moebius n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ((a : ℤ) : ℝ) / q))‖ ≤
          C * x * (Real.log x) ^ (-(1 : ℝ)) ∧
        0 < ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℂ)‖ ∧
        ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % q = a % q), (moebius n : ℂ)‖ ≤
          C * x * (Real.log x) ^ (-(1 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hSW₁⟩ := exists_norm_sum_moebius_stdExp_rat_le 1 1 zero_lt_one zero_lt_one
  obtain ⟨C₂, hC₂_pos, hSW₂⟩ := exists_norm_sum_moebius_mod_le 1 1 zero_lt_one zero_lt_one
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, ?_⟩
  dsimp only
  have hexp_lo : (7 : ℝ) ≤ Real.exp 2 := by
    have he := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [pow_le_pow_left₀ (by norm_num) (by linarith : (2.718 : ℝ) ≤ Real.exp 1) 2]
  have hexp_hi : Real.exp 2 < 8 := by
    have he := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith : Real.exp 1 ≤ 2.719) 2]
  have hfl : ⌊Real.exp 2⌋₊ = 7 := by
    rw [Nat.floor_eq_iff (Real.exp_pos 2).le]
    norm_num; exact ⟨hexp_lo, hexp_hi⟩
  have hx2 : (2 : ℝ) ≤ Real.exp 2 := by linarith
  have hq1 : 1 ≤ (2 : ℕ) := by norm_num
  have hq_le : ((2 : ℕ) : ℝ) ≤ (Real.log (Real.exp 2)) ^ (1 : ℝ) := by
    rw [Real.log_exp, Real.rpow_one]; norm_num
  have hμ4 : moebius 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, moebius_apply_prime_pow Nat.prime_two two_ne_zero]
    simp
  have hμ6 : moebius 6 = 1 := by
    have h6 := isMultiplicative_moebius.map_mul_of_coprime (by norm_num : Nat.Coprime 2 3)
    rw [show 2 * 3 = 6 by norm_num, moebius_apply_prime Nat.prime_two,
      moebius_apply_prime Nat.prime_three] at h6
    linarith
  have hμ5 : moebius 5 = -1 := moebius_apply_prime (by decide)
  have hμ7 : moebius 7 = -1 := moebius_apply_prime (by decide)
  have hsum_add : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp 2⌋₊,
      (moebius n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (((1 : ℕ) : ℤ) : ℝ) / 2))‖ = 2 := by
    rw [hfl]
    have hterm : ∀ n : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (((1 : ℕ) : ℤ) : ℝ) / 2)) =
          (-1 : ℂ) ^ n := fun n ↦ by
      have heq : 2 * Real.pi * Complex.I * ((n : ℝ) * (((1 : ℕ) : ℤ) : ℝ) / 2) =
          (n : ℂ) * (Real.pi * Complex.I) := by
        simp only [Complex.ofReal_natCast, Complex.ofReal_intCast]
        ring
      rw [heq, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    simp_rw [hterm]
    have hIcc : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, moebius_apply_one,
      moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three, hμ4, hμ5, hμ6, hμ7]
    norm_num
  have hsum_mod : ‖∑ n ∈ (Finset.Icc 1 ⌊Real.exp 2⌋₊).filter (fun n ↦ n % 2 = 1 % 2),
      (moebius n : ℂ)‖ = 2 := by
    rw [hfl]
    have hflt : (Finset.Icc 1 7).filter (fun n ↦ n % 2 = 1 % 2) = {1, 3, 5, 7} := by decide
    rw [hflt]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, moebius_apply_one,
      moebius_apply_prime Nat.prime_three, hμ5, hμ7]
    norm_num
  have hlog_nn : 0 ≤ (Real.log (Real.exp 2)) ^ (-(1 : ℝ)) :=
    Real.rpow_nonneg (by rw [Real.log_exp]; norm_num) _
  have hbd1 : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp 2⌋₊,
      (moebius n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * (((1 : ℕ) : ℤ) : ℝ) / 2))‖ ≤
      max C₁ C₂ * Real.exp 2 * (Real.log (Real.exp 2)) ^ (-(1 : ℝ)) :=
    (hSW₁ (Real.exp 2) hx2 2 hq1 hq_le 1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.exp_pos 2).le) hlog_nn)
  have hbd2 : ‖∑ n ∈ (Finset.Icc 1 ⌊Real.exp 2⌋₊).filter (fun n ↦ n % 2 = 1 % 2),
      (moebius n : ℂ)‖ ≤
      max C₁ C₂ * Real.exp 2 * (Real.log (Real.exp 2)) ^ (-(1 : ℝ)) :=
    (hSW₂ (Real.exp 2) 2 1 hx2 hq1 hq_le).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos 2).le) hlog_nn)
  exact ⟨hx2, hq1, hq_le, by linarith, hbd1, by linarith, hbd2⟩

end ArithmeticFunction
