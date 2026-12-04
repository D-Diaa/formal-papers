module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic
public import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
public import PaperLib.NumberTheory.Analytic.VaalerApproximation

import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import PaperLib.NumberTheory.Sieve.GallagherMeanValue
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Montgomery–Vaughan Sharp Large Sieve and Multiplicative Extensions

Constructs the discrete Vaaler–Selberg interval majorant and proves the sharp Montgomery–Vaughan
constant `(N - 1 + δ⁻¹)` in the additive large sieve under standard Lean axioms, together with
sharp Farey, Gallagher multiplicative, bilinear, arithmetic sieve, and Brun–Titchmarsh (`5` and
`2 + ε`) consequences, plus extremal equality and non-spacing collision witnesses.

## Main declarations

- Majorant: `LargeSieve.vaalerIntervalMajorant`, `LargeSieve.vaalerMajorantCoeff`,
  `LargeSieve.vaalerIntervalMajorant_nonneg`, `LargeSieve.vaalerIntervalMajorant_eq_sum_stdExp`,
  `LargeSieve.one_le_vaalerIntervalMajorant_of_distInt_le`.
- Sharp sieves & Brun–Titchmarsh: `LargeSieve.montgomery_vaughan_additive_large_sieve`,
  `LargeSieve.montgomery_vaughan_{farey,multiplicative,bilinear}_large_sieve`,
  `LargeSieve.montgomery_vaughan_{arithmetic_large_sieve,brun_titchmarsh_bound}`,
  `LargeSieve.montgomery_vaughan_brun_titchmarsh_eps_bound`.
- Sharpness: `LargeSieve.montgomery_vaughan_additive_large_sieve_eq_of_equispaced`,
  `LargeSieve.exists_not_montgomery_vaughan_of_not_wellSpaced`.
-/

public section

open scoped Finset DirichletCharacter

namespace LargeSieve

/-! ### 1. Discrete Vaaler–Selberg Interval Majorant -/

/-- Discrete Vaaler–Selberg majorant of $\mathbf{1}_{\|y\| \le \eta}$. -/
noncomputable def vaalerIntervalMajorant (J : ℕ) (η y : ℝ) : ℝ :=
  2 * η - CircleMethod.vaalerSawtoothDiff J η y + CircleMethod.vaalerErrorSum J η y

/-- Definitional equality for `LargeSieve.vaalerIntervalMajorant`. -/
theorem vaalerIntervalMajorant_def (J : ℕ) (η y : ℝ) : vaalerIntervalMajorant J η y =
    2 * η - CircleMethod.vaalerSawtoothDiff J η y + CircleMethod.vaalerErrorSum J η y := by rfl

/-- At $J = 0$, `LargeSieve.vaalerIntervalMajorant` simplifies to $2\eta + 1$. -/
@[simp, grind =] theorem vaalerIntervalMajorant_zero_left (η y : ℝ) :
    vaalerIntervalMajorant 0 η y = 2 * η + 1 := by simp [vaalerIntervalMajorant_def]

/-- At $\eta = 0$, `LargeSieve.vaalerIntervalMajorant` reduces to `vaalerErrorSum J 0 y`. -/
theorem vaalerIntervalMajorant_zero_mid (J : ℕ) (y : ℝ) : vaalerIntervalMajorant J 0 y =
    CircleMethod.vaalerErrorSum J 0 y := by simp [vaalerIntervalMajorant_def]

/-- Evenness $M_{J, \eta}(-y) = M_{J, \eta}(y)$ of `LargeSieve.vaalerIntervalMajorant`. -/
@[simp, grind =] theorem vaalerIntervalMajorant_neg_right (J : ℕ) (η y : ℝ) :
    vaalerIntervalMajorant J η (-y) = vaalerIntervalMajorant J η y := by
  simp [vaalerIntervalMajorant_def]

/-- Integer-translation invariance $M_{J, \eta}(y + m) = M_{J, \eta}(y)$. -/
@[simp, grind =] theorem vaalerIntervalMajorant_add_intCast_right (J : ℕ) (η y : ℝ) (m : ℤ) :
    vaalerIntervalMajorant J η (y + m) = vaalerIntervalMajorant J η y := by
  simp [vaalerIntervalMajorant_def]

/-- Continuity of `y ↦ LargeSieve.vaalerIntervalMajorant J η y`. -/
@[fun_prop] theorem continuous_vaalerIntervalMajorant (J : ℕ) (η : ℝ) :
    Continuous (vaalerIntervalMajorant J η) := by
  change Continuous (fun y ↦ vaalerIntervalMajorant J η y); simp_rw [vaalerIntervalMajorant_def]
  fun_prop

/-- Nonnegativity $0 \le M_{J, \eta}(y)$ whenever $0 \le \eta \le 1 / 2$. -/
theorem vaalerIntervalMajorant_nonneg (J : ℕ) {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 2)
    (y : ℝ) : 0 ≤ vaalerIntervalMajorant J η y := by
  have h := (abs_le.mp (CircleMethod.abs_indicator_distInt_sub_vaaler_le J hη₀ hη₁ y)).2
  rw [vaalerIntervalMajorant_def]
  linarith [show (0 : ℝ) ≤ if Real.distInt y ≤ η then 1 else 0 by split_ifs <;> norm_num]

/-- Interval domination $1 \le M_{J, \eta}(y)$ for $0 \le \eta \le 1 / 2$ and $\|y\| \le \eta$. -/
theorem one_le_vaalerIntervalMajorant_of_distInt_le (J : ℕ) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη₁ : η ≤ 1 / 2) {y : ℝ} (hy : Real.distInt y ≤ η) :
    1 ≤ vaalerIntervalMajorant J η y := by
  have h := (abs_le.mp (CircleMethod.abs_indicator_distInt_sub_vaaler_le J hη₀ hη₁ y)).2
  simp only [hy, ↓reduceIte] at h; rw [vaalerIntervalMajorant_def]; linarith

/-- Complex $h$-th Fourier coefficient of `LargeSieve.vaalerIntervalMajorant J η`. -/
noncomputable def vaalerMajorantCoeff (J : ℕ) (η : ℝ) (h : ℤ) : ℂ :=
  (if h = 0 then 2 * (η : ℂ) else 0) +
    CircleMethod.vaalerErrorSumCoeff J η h - CircleMethod.vaalerDiffCoeff J η h

/-- Definitional equality for `LargeSieve.vaalerMajorantCoeff`. -/
theorem vaalerMajorantCoeff_def (J : ℕ) (η : ℝ) (h : ℤ) : vaalerMajorantCoeff J η h =
    (if h = 0 then 2 * (η : ℂ) else 0) +
      CircleMethod.vaalerErrorSumCoeff J η h - CircleMethod.vaalerDiffCoeff J η h := by rfl

/-- Zero-frequency evaluation $\widehat{M}_{J, \eta}(0) = 2\eta + (J + 1)^{-1}$. -/
@[simp, grind =] theorem vaalerMajorantCoeff_zero_right (J : ℕ) (η : ℝ) :
    vaalerMajorantCoeff J η 0 = 2 * (η : ℂ) + 1 / ((J : ℂ) + 1) := by
  simp [vaalerMajorantCoeff_def]

/-- Separated zero-frequency Fourier expansion of `LargeSieve.vaalerIntervalMajorant`. -/
theorem vaalerIntervalMajorant_eq_add_sum_stdExp (J : ℕ) (η y : ℝ) :
    (vaalerIntervalMajorant J η y : ℂ) = 2 * (η : ℂ) + 1 / ((J : ℂ) + 1) +
      ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
        vaalerMajorantCoeff J η h * CircleMethod.stdExp ((h : ℝ) * y) := by
  rw [vaalerIntervalMajorant_def, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, CircleMethod.vaalerSawtoothDiff_eq_sum_stdExp,
    CircleMethod.vaalerErrorSum_eq_inv_add_sum_stdExp]
  trans 2 * (η : ℂ) + 1 / ((J : ℂ) + 1) + ∑ h ∈ (Finset.Icc (-(J : ℤ)) J).erase 0,
      (CircleMethod.vaalerErrorSumCoeff J η h - CircleMethod.vaalerDiffCoeff J η h) *
        CircleMethod.stdExp ((h : ℝ) * y)
  · simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  · congr 1; exact Finset.sum_congr rfl fun h hh ↦ by
      simp [vaalerMajorantCoeff_def, (Finset.mem_erase.mp hh).1]

/-- Finite trigonometric polynomial expansion of `LargeSieve.vaalerIntervalMajorant`. -/
theorem vaalerIntervalMajorant_eq_sum_stdExp (J : ℕ) (η y : ℝ) :
    (vaalerIntervalMajorant J η y : ℂ) = ∑ h ∈ Finset.Icc (-(J : ℤ)) J,
      vaalerMajorantCoeff J η h * CircleMethod.stdExp ((h : ℝ) * y) := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0, vaalerIntervalMajorant_eq_add_sum_stdExp]; simp

/-- Negative witness showing the necessity of `0 ≤ η` in `vaalerIntervalMajorant_nonneg`. -/
theorem exists_not_vaalerIntervalMajorant_nonneg_of_neg :
    ∃ (J : ℕ) (η y : ℝ), η < 0 ∧ vaalerIntervalMajorant J η y < 0 :=
  ⟨0, -1, 0, by norm_num, by rw [vaalerIntervalMajorant_zero_left]; norm_num⟩

/-! ### 2. Sharp Montgomery–Vaughan Additive Large Sieve `(N - 1 + δ⁻¹)` -/

private lemma sum_range_stdExp_div_eq_ite {T : ℕ} (hT : 1 ≤ T) (d : ℤ) :
    ∑ k ∈ Finset.range T, CircleMethod.stdExp ((k : ℝ) * ((d : ℝ) / (T : ℝ))) =
      if (T : ℤ) ∣ d then (T : ℂ) else 0 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [CircleMethod.stdExp_nat_mul]
  by_cases hdvd : (T : ℤ) ∣ d
  · obtain ⟨q, rfl⟩ := hdvd
    simp [dvd_mul_right, show CircleMethod.stdExp ((T : ℝ) * (q : ℝ) / T) = 1 by
      rw [mul_div_cancel_left₀ _ hT_ne, CircleMethod.stdExp_intCast]]
  · simp only [hdvd, ↓reduceIte]
    have hz_ne : CircleMethod.stdExp ((d : ℝ) / T) ≠ 1 := by
      intro hz1; rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at hz1; obtain ⟨q, hq⟩ := hz1
      have hreal : (d : ℝ) / T = q := by
        exact_mod_cast mul_left_cancel₀
          (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : 2 * (Real.pi : ℂ) * Complex.I ≠ 0)
          (by linear_combination hq : 2 * (Real.pi : ℂ) * Complex.I * (((d : ℝ) / T : ℝ) : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (q : ℂ))
      exact hdvd ⟨q, by exact_mod_cast (show (d : ℝ) = ((T : ℤ) * q : ℤ) by
        push_cast; rw [← hreal]; field_simp [hT_ne])⟩
    have hzT : CircleMethod.stdExp ((d : ℝ) / T) ^ T = 1 := by
      rw [← CircleMethod.stdExp_nat_mul, show (T : ℝ) * ((d : ℝ) / T) = d by field_simp [hT_ne],
        CircleMethod.stdExp_intCast]
    have hg := geom_sum_eq hz_ne T; rwa [hzT, sub_self, zero_div] at hg

private lemma dual_trigPoly_approx_bound {ι : Type*} [Fintype ι] {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {α : ι → ℝ} (hα : IsWellSpacedModOne δ α) {N T : ℕ} (hN : 1 ≤ N)
    (hTN : N + 2 ≤ T) (hTδ : ⌈2 / δ⌉₊ + 2 ≤ T) (b : ι → ℂ) :
    ∑ k ∈ Finset.range N,
        ‖∑ i : ι, CircleMethod.stdExp ((k : ℝ) * ((round ((T : ℝ) * α i) : ℝ) / T)) * b i‖ ^ 2 ≤
      ((N : ℝ) - 1 + (T : ℝ) / ((T : ℝ) * δ - 1)) * ∑ i : ι, ‖b i‖ ^ 2 := by
  classical
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hTδ_gt : 2 < (T : ℝ) * δ := (div_lt_iff₀ hδ0).mp
    ((Nat.le_ceil (2 / δ)).trans_lt (by exact_mod_cast (by omega : ⌈2 / δ⌉₊ < T)))
  set δT : ℝ := δ - 1 / (T : ℝ)
  have hTδT_eq : (T : ℝ) * δT = (T : ℝ) * δ - 1 := by
    dsimp [δT]; rw [mul_sub, mul_one_div_cancel hT_pos.ne']
  set JT : ℕ := ⌈(T : ℝ) * δT⌉₊ - 1
  have hJT_add : JT + 1 = ⌈(T : ℝ) * δT⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (by linarith))
  have hJT_lt_mul : (JT : ℝ) < (T : ℝ) * δT := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ (T : ℝ) * δT)
    rw [← hJT_add] at hlt; push_cast at hlt; linarith
  have hJT_add_ge : (T : ℝ) * δ - 1 ≤ (JT : ℝ) + 1 := by
    rw [← hTδT_eq, ← Nat.cast_one, ← Nat.cast_add, hJT_add]; exact Nat.le_ceil _
  have hJT_lt_T : JT < T := Nat.cast_lt.mp <| hJT_lt_mul.trans <|
    mul_lt_of_lt_one_right hT_pos (by dsimp [δT]; linarith [one_div_pos.mpr hT_pos])
  set m : ι → ℤ := fun i ↦ round ((T : ℝ) * α i)
  set β : ι → ℝ := fun i ↦ (m i : ℝ) / (T : ℝ)
  have happrox (i : ι) : Real.distInt (α i - β i) ≤ 1 / (2 * (T : ℝ)) :=
    (Real.distInt_le_abs_sub_int _ 0).trans <| by
      rw [Int.cast_zero, sub_zero, show α i - β i = ((T : ℝ) * α i - m i) / T by
        dsimp [β, m]; field_simp [hT_pos.ne'], abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos]
      linarith [abs_sub_round ((T : ℝ) * α i),
        show 1 / (2 * (T : ℝ)) * T = 1 / 2 by field_simp [hT_pos.ne']]
  have hβ_spac : IsWellSpacedModOne δT β := isWellSpacedModOne_iff.mpr fun i j hij ↦ by
    have hdj := Real.distInt_sub_comm (β j) (α j) ▸ happrox j
    dsimp [δT]; linarith [Real.distInt_sub_le (α i) (β i) (α j),
      Real.distInt_sub_le (β i) (β j) (α j), (isWellSpacedModOne_iff.mp hα) hij, happrox i,
      show 1 / (2 * (T : ℝ)) + 1 / (2 * (T : ℝ)) = 1 / T by ring]
  set η : ℝ := ((N : ℝ) - 1) / (2 * (T : ℝ))
  have hη₀ : 0 ≤ η := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) (by positivity)
  have hη₁ : η ≤ 1 / 2 := by
    dsimp [η]; rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith [(by exact_mod_cast (by omega : N ≤ T) : (N : ℝ) ≤ T)]
  set y : ℕ → ℝ := fun k ↦ ((k : ℝ) - ((N : ℝ) - 1) / 2) / (T : ℝ)
  have hstep1 :
      ∑ k ∈ Finset.range N, ‖∑ i : ι, CircleMethod.stdExp ((k : ℝ) * β i) * b i‖ ^ 2 ≤
        ∑ k ∈ Finset.range T, vaalerIntervalMajorant JT η (y k) *
          ‖∑ i : ι, CircleMethod.stdExp ((k : ℝ) * β i) * b i‖ ^ 2 := by
    refine (Finset.sum_le_sum fun k hk ↦ le_mul_of_one_le_left (sq_nonneg _) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : N ≤ T)) fun k _ _ ↦
        mul_nonneg (vaalerIntervalMajorant_nonneg JT hη₀ hη₁ (y k)) (sq_nonneg _))
    rw [Finset.mem_range] at hk
    refine one_le_vaalerIntervalMajorant_of_distInt_le JT hη₀ hη₁
      ((Real.distInt_le_abs_sub_int (y k) 0).trans ?_)
    rw [Int.cast_zero, sub_zero, show y k = ((k : ℝ) - ((N : ℝ) - 1) / 2) / T from rfl, abs_div,
      abs_of_pos hT_pos, div_le_iff₀ hT_pos,
      show η * T = ((N : ℝ) - 1) / 2 by dsimp [η]; field_simp [hT_pos.ne'], abs_le]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k],
      by linarith [(by exact_mod_cast (by omega : k ≤ N - 1) : (k : ℝ) ≤ N - 1)]⟩
  set C0 : ℤ → ι → ι → ℂ := fun h i j ↦
    vaalerMajorantCoeff JT η h * CircleMethod.stdExp (-((h : ℝ) * η)) * (b i * star (b j))
  have hsum_eval : ∑ k ∈ Finset.range T, vaalerIntervalMajorant JT η (y k) *
        ‖∑ i : ι, CircleMethod.stdExp ((k : ℝ) * β i) * b i‖ ^ 2 =
      ((T : ℝ) * (2 * η + 1 / ((JT : ℝ) + 1))) * ∑ i : ι, ‖b i‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_sum]
    trans ∑ k ∈ Finset.range T, ∑ h ∈ Finset.Icc (-(JT : ℤ)) JT, ∑ i : ι, ∑ j : ι,
        C0 h i j * CircleMethod.stdExp ((k : ℝ) * (((m i - m j + h : ℤ) : ℝ) / T))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_mul, vaalerIntervalMajorant_eq_sum_stdExp, Complex.ofReal_pow,
        ← Complex.mul_conj', ← Complex.star_def, star_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, CircleMethod.star_stdExp, show (h : ℝ) * y k =
          -((h : ℝ) * η) + (k : ℝ) * ((h : ℝ) / T) by dsimp [y, η]; ring,
        CircleMethod.stdExp_add]
      have he : CircleMethod.stdExp ((k : ℝ) * ((h : ℝ) / T)) *
          (CircleMethod.stdExp ((k : ℝ) * β i) * CircleMethod.stdExp (-((k : ℝ) * β j))) =
          CircleMethod.stdExp ((k : ℝ) * (((m i - m j + h : ℤ) : ℝ) / T)) := by
        rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]; congr 1
        dsimp [β]; push_cast; ring
      dsimp [C0]; rw [← he]; ring
    rw [Finset.sum_comm]
    trans ∑ h ∈ Finset.Icc (-(JT : ℤ)) JT, ∑ i : ι, ∑ j : ι, C0 h i j *
        ∑ k ∈ Finset.range T, CircleMethod.stdExp ((k : ℝ) * (((m i - m j + h : ℤ) : ℝ) / T))
    · exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm.trans <| Finset.sum_congr rfl fun i _ ↦
        Finset.sum_comm.trans <| Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [sum_range_stdExp_div_eq_ite (by omega : 1 ≤ T)]
    have hdiag (h : ℤ) (hh : h ∈ Finset.Icc (-(JT : ℤ)) JT) (i j : ι) :
        (if (T : ℤ) ∣ m i - m j + h then (T : ℂ) else 0) =
          if i = j ∧ h = 0 then (T : ℂ) else 0 := by
      rw [Finset.mem_Icc] at hh
      by_cases hij : i = j
      · subst hij; simp only [sub_self, zero_add, true_and]
        by_cases hh0 : h = 0
        · subst hh0; simp
        · have habs : |h| < (T : ℤ) := (abs_le.mpr hh).trans_lt (by exact_mod_cast hJT_lt_T)
          have hndvd : ¬ (T : ℤ) ∣ h := fun hdvd ↦ hh0 (Int.eq_zero_of_abs_lt_dvd hdvd habs)
          simp [hndvd, hh0]
      · simp only [hij, false_and, ↓reduceIte, ite_eq_right_iff]; rintro ⟨q, hq⟩
        have hsub : β i - β j - (q : ℝ) = -((h : ℝ) / T) := by
          dsimp [β]; have : (m i : ℝ) - m j + h = (T : ℝ) * q := by exact_mod_cast hq
          field_simp [hT_pos.ne']; linarith
        have hβ_lt : Real.distInt (β i - β j) < δT :=
          (Real.distInt_le_abs_sub_int _ q).trans_lt <| by
            rw [hsub, abs_neg, abs_div, abs_of_pos hT_pos, div_lt_iff₀ hT_pos]
            exact (by exact_mod_cast (abs_le.mpr hh : |h| ≤ (JT : ℤ)) : |(h : ℝ)| ≤ JT).trans_lt
              (by linarith)
        exact absurd ((isWellSpacedModOne_iff.mp hβ_spac) hij) (not_le.mpr hβ_lt)
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(JT : ℤ)) JT := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single_of_mem 0 h0]
    · have hterm (i : ι) :
          (∑ j : ι, C0 0 i j * if (T : ℤ) ∣ m i - m j + 0 then (T : ℂ) else 0) =
            (T : ℂ) * (2 * (η : ℂ) + 1 / ((JT : ℂ) + 1)) * ((‖b i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hdiag 0 h0 i j]; simp [Ne.symm hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        simp [C0, Complex.mul_conj']; ring
      simp_rw [hterm, ← Finset.mul_sum]; push_cast; ring
    · intro h hh hh0; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hdiag h hh i j]; simp [hh0]
  have hconst_le : (T : ℝ) * (2 * η + 1 / ((JT : ℝ) + 1)) ≤
      (N : ℝ) - 1 + (T : ℝ) / ((T : ℝ) * δ - 1) := by
    rw [mul_add, show (T : ℝ) * (2 * η) = (N : ℝ) - 1 by dsimp [η]; field_simp [hT_pos.ne'],
      mul_one_div]
    linarith [div_le_div_of_nonneg_left hT_pos.le (by linarith) hJT_add_ge]
  exact hstep1.trans (hsum_eval.symm ▸ mul_le_mul_of_nonneg_right hconst_le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Montgomery–Vaughan sharp additive large sieve inequality**: for any $\delta$-well-spaced
family $(\alpha_i)_{i \in \iota}$ modulo $1$ ($\delta \in (0, 1]$) and any trigonometric
polynomial $S_c(M, N; \alpha)$ ($N \ge 1$),
$\sum_i |S_c(M, N; \alpha_i)|^2 \le (N - 1 + \delta^{-1}) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem montgomery_vaughan_additive_large_sieve {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {α : ι → ℝ} (hα : IsWellSpacedModOne δ α)
    (c : ℤ → ℂ) (M : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : ι, ‖CircleMethod.trigPoly c M N (α i)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  set a : ℕ → ℂ := fun k ↦ c (M + 1 + (k : ℤ))
  have hnorm_trig (γ : ℝ) : ‖CircleMethod.trigPoly c M N γ‖ =
      ‖∑ k ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * γ) * a k‖ := by
    rw [show CircleMethod.trigPoly c M N γ = CircleMethod.stdExp (((M + 1 : ℤ) : ℝ) * γ) *
        ∑ k ∈ Finset.range N, CircleMethod.stdExp ((k : ℝ) * γ) * a k by
      rw [CircleMethod.trigPoly_def, Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ (n - (M + 1)).toNat)
        (fun n hn ↦ by rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega)
        (fun n₁ hn₁ n₂ hn₂ heq ↦ by rw [Finset.mem_Ioc] at hn₁ hn₂; omega)
        (fun k hk ↦ ⟨M + 1 + k, by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega,
          by omega⟩) fun n hn ↦ ?_
      rw [Finset.mem_Ioc] at hn
      rw [← show a (n - (M + 1)).toNat = c n from by dsimp [a]; congr 1; omega, mul_comm (a _),
        ← mul_assoc, ← CircleMethod.stdExp_add, ← add_mul,
        show ((M + 1 : ℤ) : ℝ) + ((n - (M + 1)).toNat : ℝ) = n by
          exact_mod_cast (by omega : M + 1 + ((n - (M + 1)).toNat : ℤ) = n), mul_comm],
      norm_mul, CircleMethod.norm_stdExp, one_mul]
  have ha_sq : ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 = ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 :=
    Finset.sum_bij (fun k _ ↦ M + 1 + k)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
      (fun _ _ _ _ heq ↦ by omega) (fun n hn ↦ ⟨(n - (M + 1)).toNat,
        by rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Ioc] at hn; omega⟩) fun _ _ ↦ rfl
  let β : ℕ → ι → ℝ := fun T i ↦ (round ((T : ℝ) * α i) : ℝ) / (T : ℝ)
  set T₀ : ℕ := max (N + 2) (⌈2 / δ⌉₊ + 2)
  have hbound (T : ℕ) (hT : T₀ ≤ T) : ∑ i : ι, ‖CircleMethod.trigPoly c M N (β T i)‖ ^ 2 ≤
      ((N : ℝ) - 1 + (T : ℝ) / ((T : ℝ) * δ - 1)) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
    have hTN : N + 2 ≤ T := le_trans (le_max_left _ _) hT
    have hTδ : ⌈2 / δ⌉₊ + 2 ≤ T := le_trans (le_max_right _ _) hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hlt : 2 / δ < T := (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈2 / δ⌉₊ < T))
    have hC_nn : 0 ≤ (N : ℝ) - 1 + (T : ℝ) / ((T : ℝ) * δ - 1) := by
      linarith [(by exact_mod_cast hN : (1 : ℝ) ≤ N),
        div_nonneg hT_pos.le (by linarith [(div_lt_iff₀ hδ0).mp hlt] : 0 ≤ (T : ℝ) * δ - 1)]
    simp_rw [hnorm_trig]; rw [← ha_sq]
    exact sum_norm_sum_mul_sq_le_of_symm Finset.univ (Finset.range N)
      (fun (i : ι) (k : ℕ) ↦ CircleMethod.stdExp ((k : ℝ) * β T i)) hC_nn
      (fun b ↦ dual_trigPoly_approx_bound hδ0 hδ1 hα hN hTN hTδ b) a
  have hinv_tend : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hβ_tend (i : ι) : Filter.Tendsto (fun T : ℕ ↦ β T i) Filter.atTop (nhds (α i)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (g := fun T : ℕ ↦ (1 / 2 : ℝ) * (T : ℝ)⁻¹)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ by
          have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
          rw [Real.norm_eq_abs, show β T i - α i = ((round ((T : ℝ) * α i) : ℝ) - T * α i) / T by
            dsimp [β]; field_simp [hT_pos.ne'], abs_div, abs_of_pos hT_pos, abs_sub_comm,
            div_le_iff₀ hT_pos]
          linarith [abs_sub_round ((T : ℝ) * α i),
            show (1 / 2 : ℝ) * (T : ℝ)⁻¹ * T = 1 / 2 by field_simp [hT_pos.ne']]⟩)
        (by simpa using hinv_tend.const_mul (1 / 2 : ℝ))
  have hg_cont : Continuous fun γ : ι → ℝ ↦ ∑ i : ι, ‖CircleMethod.trigPoly c M N (γ i)‖ ^ 2 :=
    continuous_finsetSum Finset.univ fun i _ ↦
      ((CircleMethod.continuous_trigPoly c M N).comp (continuous_apply i)).norm.pow 2
  have hev : (fun T : ℕ ↦ (δ - (T : ℝ)⁻¹)⁻¹) =ᶠ[Filter.atTop]
      (fun T : ℕ ↦ (T : ℝ) / ((T : ℝ) * δ - 1)) := Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ by
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hT_ne]⟩
  have hrhs := ((tendsto_const_nhds (x := (N : ℝ) - 1)).add (Filter.Tendsto.congr' hev (by
    simpa using ((tendsto_const_nhds (x := δ)).sub hinv_tend).inv₀
      (by simpa using hδ0.ne')))).mul_const (∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2)
  exact le_of_tendsto_of_tendsto (hg_cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hβ_tend))
    hrhs (Filter.eventually_atTop.mpr ⟨T₀, hbound⟩)

/-! ### 3. Sharp Farey, Multiplicative, and Bilinear Large Sieve Inequalities -/

/-- **Montgomery–Vaughan sharp Farey large sieve inequality**: summing $|S_c(M, N; a/q)|^2$
over reduced fractions $1 \le a \le q \le Q$ ($Q, N \ge 1$) is bounded by
$(N - 1 + Q^2) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem montgomery_vaughan_farey_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ) (M : ℤ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 ≤
      ((N : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 := by
  set idxSet : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma fun q ↦ (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hα : IsWellSpacedModOne (((Q : ℝ) ^ 2)⁻¹)
      (fun p : {p // p ∈ idxSet} ↦ (p.1.2 : ℝ) / p.1.1) :=
    isWellSpacedModOne_iff.mpr fun p p' hne ↦ by
      obtain ⟨hq, ha⟩ := Finset.mem_sigma.mp p.2; obtain ⟨ha_I, hcop⟩ := Finset.mem_filter.mp ha
      obtain ⟨hq', ha'⟩ := Finset.mem_sigma.mp p'.2
      obtain ⟨ha'_I, hcop'⟩ := Finset.mem_filter.mp ha'
      rw [Finset.mem_Icc] at hq hq' ha_I ha'_I
      have hmul : (p.1.1 : ℝ) * p'.1.1 ≤ (Q : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Nat.mul_le_mul hq.2 hq'.2
      have hinv : ((Q : ℝ) ^ 2)⁻¹ ≤ 1 / ((p.1.1 : ℝ) * p'.1.1) := by
        rw [one_div]
        exact inv_anti₀ (mul_pos (Nat.cast_pos.mpr hq.1) (Nat.cast_pos.mpr hq'.1)) hmul
      exact hinv.trans (CircleMethod.inv_mul_le_distInt_div_sub_div hq.1 hq'.1 ha_I.1 ha_I.2
        ha'_I.1 ha'_I.2 hcop hcop' fun heq ↦ hne (Subtype.ext (Sigma.ext (Prod.mk.inj heq).1
          (heq_of_eq (Prod.mk.inj heq).2))))
  have hadd := montgomery_vaughan_additive_large_sieve (δ := ((Q : ℝ) ^ 2)⁻¹)
    (inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hQ)))
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow 2 Q hQ)) hα c M hN
  rw [Finset.univ_eq_attach, Finset.sum_attach idxSet
    (fun p ↦ ‖CircleMethod.trigPoly c M N ((p.2 : ℝ) / p.1)‖ ^ 2), inv_inv] at hadd
  dsimp [idxSet] at hadd; rwa [Finset.sum_sigma] at hadd

private lemma sum_coprime_Icc_eq_sum_units {q : ℕ} [NeZero q] (hq1 : 1 ≤ q)
    {M : Type*} [AddCommMonoid M] {f : ℝ → M} (hf : Function.Periodic f 1) :
    ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), f ((a : ℝ) / q) =
      ∑ u : (ZMod q)ˣ, f (((u : ZMod q).val : ℝ) / q) := by
  rcases eq_or_lt_of_le hq1 with rfl | hq2
  · rw [show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide, Finset.sum_singleton,
      Fintype.sum_unique, Nat.lt_one_iff.mp (ZMod.val_lt ((default : (ZMod 1)ˣ) : ZMod 1))]
    simpa using hf 0
  · have hlt {a : ℕ} (ha : a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q)) : a < q :=
      lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
        fun h ↦ hq2.ne' <| (Nat.coprime_self q).mp (h ▸ (Finset.mem_filter.mp ha).2)
    refine Finset.sum_bij (fun a ha ↦ IsUnit.unit ((ZMod.isUnit_iff_coprime a q).mpr
        (Finset.mem_filter.mp ha).2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        (fun a ha ↦ by simp [IsUnit.unit_spec, ZMod.val_natCast_of_lt (hlt ha)])
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [← ZMod.val_natCast_of_lt (hlt ha₁), ← ZMod.val_natCast_of_lt (hlt ha₂),
        show (a₁ : ZMod q) = (a₂ : ZMod q) by simpa using congrArg Units.val heq]
    · intro u _
      have hcop : Nat.Coprime (u : ZMod q).val q :=
        (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      refine ⟨(u : ZMod q).val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hcop; omega,
          (ZMod.val_lt _).le⟩, hcop⟩, by ext; simp⟩

private lemma gaussSum_shift_sum_eq_units_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℤ) :
    gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) =
      ∑ u : (ZMod q)ˣ, χ⁻¹ u * CircleMethod.stdExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / q)) := by
  rw [gaussSum, show (∑ x : ZMod q, χ⁻¹ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x) =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ IsUnit x),
        χ⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx <;> simp [MulChar.map_nonunit, *]]
  refine (Finset.sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩) (fun _ _ _ _ ↦ Units.ext)
    (fun x hx ↦ ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, IsUnit.unit_spec _⟩)
    fun u _ ↦ ?_).symm
  rw [show (n : ℝ) * (((u : ZMod q).val : ℝ) / q) =
      ((n * ((u : ZMod q).val : ℤ) : ℤ) : ℝ) / q by push_cast; ring,
    CircleMethod.stdExp_div_eq_stdAddChar]; push_cast; rw [ZMod.natCast_zmod_val]

private lemma dirichletChar_units_parseval {q : ℕ} [NeZero q] (w : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2) =
      (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖w u‖ ^ 2 := by
  have hunit_norm (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod q)ˣ) (by
      rw [← map_pow, ← hx.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
        Units.val_one, map_one]) Fintype.card_ne_zero
  have hstar_inv (χ : DirichletCharacter ℂ q) {x : ZMod q} (hx : IsUnit x) :
      star (χ⁻¹ x) = χ x := by
    have hne : χ⁻¹ x ≠ 0 :=
      fun h0 ↦ zero_ne_one <| by have h := hunit_norm χ⁻¹ hx; rwa [h0, norm_zero] at h
    exact mul_right_cancel₀ hne <| by
      rw [Complex.star_def, Complex.conj_mul', hunit_norm χ⁻¹ hx, ← MulChar.mul_apply,
        mul_inv_cancel, MulChar.one_apply hx]; norm_num
  have hC : (∑ χ : DirichletCharacter ℂ q, ((‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2 : ℝ) : ℂ)) =
      (q.totient : ℂ) * ∑ u : (ZMod q)ˣ, ((‖w u‖ ^ 2 : ℝ) : ℂ) := by
    have hexp (χ : DirichletCharacter ℂ q) :
        ((‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2 : ℝ) : ℂ) =
          ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ, (w u * star (w v)) * (χ⁻¹ u * star (χ⁻¹ v)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul]; ring
    simp_rw [hexp]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
    trans ∑ v : (ZMod q)ˣ, (w u * star (w v)) * (if u = v then (q.totient : ℂ) else 0)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
      have hterm (χ : DirichletCharacter ℂ q) : χ⁻¹ u * star (χ⁻¹ v) = χ (u : ZMod q)⁻¹ * χ v := by
        have hu_ne : χ u ≠ 0 := fun h0 ↦
          zero_ne_one <| by have h := hunit_norm χ u.isUnit; rwa [h0, norm_zero] at h
        have hinv : χ⁻¹ u = χ (u : ZMod q)⁻¹ := mul_right_cancel₀ hu_ne <| by
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit, ← map_mul,
            ZMod.inv_mul_of_unit _ u.isUnit, map_one]
        rw [hstar_inv χ v.isUnit, hinv]
      simp_rw [hterm, DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (v : ZMod q)]
      simp [Units.val_inj]
    · rw [Finset.sum_eq_single u (fun _ _ hvu ↦ by simp [Ne.symm hvu]) (fun hu ↦ by simp at hu)]
      simp [Complex.mul_conj', mul_comm]
  exact_mod_cast hC

private lemma local_multiplicative_to_farey {q : ℕ} (hq1 : 1 ≤ q) (c : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖CircleMethod.trigPoly c M N ((a : ℝ) / q)‖ ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  rw [sum_coprime_Icc_eq_sum_units hq1 (f := fun α ↦ ‖CircleMethod.trigPoly c M N α‖ ^ 2)
    (fun α ↦ by simp only [CircleMethod.trigPoly_periodic c M N α])]
  set w : (ZMod q)ˣ → ℂ := fun u ↦ CircleMethod.trigPoly c M N (((u : ZMod q).val : ℝ) / q)
  have hprim_id (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
      (q : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 =
        ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * w u‖ ^ 2 := by
    have hsum_eq : (∑ n ∈ Finset.Ioc M (M + N), c n * χ n) * gaussSum χ⁻¹ ZMod.stdAddChar =
        ∑ u : (ZMod q)ˣ, χ⁻¹ u * w u := by
      rw [Finset.sum_mul]
      trans ∑ n ∈ Finset.Ioc M (M + N), c n * ∑ u : (ZMod q)ˣ,
          χ⁻¹ u * CircleMethod.stdExp ((n : ℝ) * (((u : ZMod q).val : ℝ) / q))
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hshift := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod q)
        rw [inv_inv] at hshift; rw [mul_assoc, ← hshift, gaussSum_shift_sum_eq_units_sum χ n]
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [w]; rw [CircleMethod.trigPoly_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hsum_eq, norm_mul, mul_pow, hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q),
      Real.sq_sqrt (Nat.cast_nonneg q), mul_comm]
  rw [div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)),
    Finset.mul_sum, ← dirichletChar_units_parseval w]
  exact (Finset.sum_congr rfl fun χ hχ ↦ hprim_id χ (Finset.mem_filter.mp hχ).2).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)

/-- **Montgomery–Vaughan sharp Gallagher multiplicative large sieve inequality**: averaging the
squared moduli of primitive character sums with weights $q / \varphi(q)$ over $1 \le q \le Q$
($Q, N \ge 1$) is bounded by $(N - 1 + Q^2) \sum_{n = M + 1}^{M + N} |c_n|^2$. -/
theorem montgomery_vaughan_multiplicative_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (c : ℤ → ℂ)
    (M : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ n ∈ Finset.Ioc M (M + N), c n * χ n‖ ^ 2 ≤
      ((N : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M (M + N), ‖c n‖ ^ 2 :=
  (Finset.sum_le_sum fun _ hq ↦ local_multiplicative_to_farey (Finset.mem_Icc.mp hq).1 c M N).trans
    (montgomery_vaughan_farey_large_sieve hQ c M hN)

/-- **Montgomery–Vaughan sharp bilinear character large sieve inequality**: primitive Dirichlet
character twists of bilinear forms $\sum_{m, n} a_m b_n \chi(m n)$ weighted by $q / \varphi(q)$
satisfy the Cauchy–Schwarz bound with factor $(N_1 - 1 + Q^2)^{1/2} (N_2 - 1 + Q^2)^{1/2}$. -/
theorem montgomery_vaughan_bilinear_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (a b : ℤ → ℂ)
    (M₁ M₂ : ℤ) {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          a m * b n * χ (m * n)‖ ≤
      ((N₁ : ℝ) - 1 + (Q : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        ((N₂ : ℝ) - 1 + (Q : ℝ) ^ 2) ^ (1 / 2 : ℝ) *
        (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) *
        (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2) ^ (1 / 2 : ℝ) := by
  set S : Finset (Σ q : ℕ, DirichletCharacter ℂ q) := (Finset.Icc 1 Q).sigma fun q ↦
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)
  let w : (ℤ → ℂ) → ℤ → ℕ → (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ := fun u M₀ N₀ p ↦
    Real.sqrt ((p.1 : ℝ) / p.1.totient) * ‖∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), u k * p.2 k‖
  have hsq (u : ℤ → ℂ) (M₀ : ℤ) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
      ∑ p ∈ S, (w u M₀ N₀ p) ^ 2 ≤
        ((N₀ : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), ‖u k‖ ^ 2 := by
    rw [show ∑ p ∈ S, (w u M₀ N₀ p) ^ 2 = ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
          ‖∑ k ∈ Finset.Ioc M₀ (M₀ + N₀), u k * χ k‖ ^ 2 by
      dsimp [S, w]; simp_rw [Finset.sum_sigma, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_pow, Real.sq_sqrt (by positivity)]]
    exact montgomery_vaughan_multiplicative_large_sieve hQ u M₀ hN₀
  have hlhs : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive),
        ‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
          a m * b n * χ (m * n)‖) = ∑ p ∈ S, w a M₁ N₁ p * w b M₂ N₂ p := by
    dsimp [S, w]; simp_rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun χ _ ↦ ?_
    have hfac : (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂),
        a m * b n * χ (m * n)) = (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), a m * χ m) *
          (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), b n * χ n) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring
    rw [hfac, norm_mul]
    linear_combination -(Real.mul_self_sqrt (by positivity : 0 ≤ (q : ℝ) / q.totient)) *
      (‖∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), a m * χ m‖ * ‖∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), b n * χ n‖)
  have hAnn {K : ℕ} (hK : 1 ≤ K) : 0 ≤ (K : ℝ) - 1 + (Q : ℝ) ^ 2 := by
    nlinarith [(by exact_mod_cast hK : (1 : ℝ) ≤ K)]
  have hprod := (Finset.sum_mul_sq_le_sq_mul_sq S (w a M₁ N₁) (w b M₂ N₂)).trans
    (mul_le_mul (hsq a M₁ hN₁) (hsq b M₂ hN₂) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (hAnn hN₁) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rw [hlhs]; simp only [← Real.sqrt_eq_rpow]
  rw [show Real.sqrt ((N₁ : ℝ) - 1 + (Q : ℝ) ^ 2) * Real.sqrt ((N₂ : ℝ) - 1 + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2) =
      Real.sqrt ((((N₁ : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ m ∈ Finset.Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) *
        (((N₂ : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2)) by
    rw [Real.sqrt_mul (mul_nonneg (hAnn hN₁) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      Real.sqrt_mul (hAnn hN₁), Real.sqrt_mul (hAnn hN₂)]; ring]
  exact Real.le_sqrt_of_sq_le hprod

/-! ### 4. Sharp Arithmetic Large Sieve and Explicit Brun–Titchmarsh Bounds -/

/-- **Montgomery–Vaughan sharp arithmetic large sieve inequality**: if $A \subseteq (M, M + N]$
is $\omega$-sifted up to $Q$ ($N, Q \ge 1$), then $|A| \le (N - 1 + Q^2) / L(Q; \omega)$. -/
theorem montgomery_vaughan_arithmetic_large_sieve {M : ℤ} {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    {ω : ℕ → ℕ} {A : Finset ℤ} (hA : IsSiftedUpTo M N Q ω A) :
    (#A : ℝ) ≤ ((N : ℝ) - 1 + (Q : ℝ) ^ 2) / largeSieveDenom Q ω := by
  have hL_pos : 0 < largeSieveDenom Q ω := lt_of_lt_of_le zero_lt_one
    (one_le_largeSieveDenom hQ fun p hpQ hp ↦ ((isSiftedUpTo_iff.mp hA).2 p hpQ hp).1)
  rcases Nat.eq_zero_or_pos #A with hA0 | hA_pos
  · rw [hA0, Nat.cast_zero]
    exact div_nonneg (by nlinarith [(by exact_mod_cast hN : (1 : ℝ) ≤ N)]) hL_pos.le
  · set cA : ℤ → ℂ := fun n ↦ if n ∈ A then 1 else 0
    have hnorm : ∑ n ∈ Finset.Ioc M (M + N), ‖cA n‖ ^ 2 = (#A : ℝ) := by
      simp_rw [show ∀ n : ℤ, ‖cA n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 from
        fun n ↦ by dsimp [cA]; split_ifs <;> simp]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (isSiftedUpTo_iff.mp hA).1, Finset.sum_const, nsmul_one]
    have hlo : ((#A : ℝ) ^ 2) * largeSieveDenom Q ω ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖CircleMethod.trigPoly cA M N ((a : ℝ) / q)‖ ^ 2 := by
      rw [largeSieveDenom_def, Finset.mul_sum]
      refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      obtain ⟨hq_I, hq_sq⟩ := Finset.mem_filter.mp hq
      exact montgomery_local_lower_bound hA (Finset.mem_Icc.mp hq_I).1 hq_sq
        fun p hp ↦ (Nat.le_of_mem_primeFactors hp).trans (Finset.mem_Icc.mp hq_I).2
    have hcomb := hlo.trans (hnorm ▸ montgomery_vaughan_farey_large_sieve hQ cA M hN)
    exact (le_div_iff₀ hL_pos).mpr (by nlinarith [(Nat.cast_pos.mpr hA_pos : (0 : ℝ) < #A)])

private noncomputable def siftedCoprimeDensity (k ℓ : ℕ) : ℕ := if ℓ ∣ k then 0 else 1

private lemma largeSieveDenom_siftedCoprimeDensity (k Q : ℕ) :
    largeSieveDenom Q (siftedCoprimeDensity k) =
      ∑ q ∈ (Finset.Icc 1 Q).filter (fun q ↦ Squarefree q ∧ Nat.Coprime q k),
        ((q.totient : ℝ)⁻¹) := by
  rw [largeSieveDenom_def, show (Finset.Icc 1 Q).filter (fun q ↦ Squarefree q ∧ Nat.Coprime q k) =
    ((Finset.Icc 1 Q).filter Squarefree).filter (fun q ↦ Nat.Coprime q k) by ext; simp [and_assoc]]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnc ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun q hq ↦ ?_)
  · obtain ⟨p, hp_p, hp_d⟩ := Nat.exists_prime_and_dvd <|
      Nat.coprime_iff_gcd_eq_one.not.mp fun hc ↦ hnc (Finset.mem_filter.mpr ⟨hq, hc⟩)
    exact Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp_p, hp_d.trans (Nat.gcd_dvd_left q k),
      by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega⟩)
      (by simp [siftedCoprimeDensity, hp_d.trans (Nat.gcd_dvd_right q k)])
  · obtain ⟨hq_sf, hq_c⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_I, hq_sq⟩ := Finset.mem_filter.mp hq_sf
    rw [Nat.totient_eq_div_primeFactors_mul q, Nat.prod_primeFactors_of_squarefree hq_sq,
      Nat.div_self (Finset.mem_Icc.mp hq_I).1, one_mul, Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hp_nk : ¬ p ∣ k := fun hd ↦ hp_p.not_dvd_one
      (hq_c.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
    simp [siftedCoprimeDensity, hp_nk, one_div, Nat.cast_sub hp_p.one_le]

private lemma brun_titchmarsh_sifted_card {k : ℕ} [NeZero k] (a : ZMod k) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (Q : ℕ) :
    ∃ A : Finset ℤ,
      IsSiftedUpTo ⌊(x - a.val) / k⌋ ⌈y / k⌉₊ Q (siftedCoprimeDensity k) A ∧
        (primeCountMod k a (x + y) : ℝ) - (primeCountMod k a x : ℝ) ≤ (Q : ℝ) + (#A : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let P : ℝ → Finset ℕ :=
    fun z ↦ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod k) = a)
  set Pdiff : Finset ℕ := P (x + y) \ P x; set Plarge : Finset ℕ := Pdiff.filter (fun p ↦ ¬ p ≤ Q)
  set A : Finset ℤ := (Finset.Ioc ⌊(x - a.val) / k⌋ (⌊(x - a.val) / k⌋ + ⌈y / k⌉₊)).filter
    (fun m : ℤ ↦ ∃ p ∈ Plarge, (p : ℤ) = (k : ℤ) * m + a.val)
  refine ⟨A, isSiftedUpTo_iff.mpr ⟨fun _ hm ↦ (Finset.mem_filter.mp hm).1, fun ℓ hℓQ hℓ_p ↦ ?_⟩, ?_⟩
  · have : NeZero ℓ := ⟨hℓ_p.ne_zero⟩; dsimp [siftedCoprimeDensity]; split_ifs with hℓk
    · exact ⟨hℓ_p.pos, Nat.zero_le _⟩
    · refine ⟨hℓ_p.two_le, ?_⟩; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hk_u : IsUnit (k : ZMod ℓ) :=
        (ZMod.isUnit_iff_coprime k ℓ).mpr (hℓ_p.coprime_iff_not_dvd.mpr hℓk).symm
      refine Finset.one_le_card.mpr ⟨-(a.val : ZMod ℓ) * (k : ZMod ℓ)⁻¹,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm hm_eq ↦ ?_⟩⟩
      obtain ⟨_, p, hp_l, hp_eq⟩ := Finset.mem_filter.mp hm
      obtain ⟨hp_d, hp_gtQ⟩ := Finset.mem_filter.mp hp_l
      have hp_zmod : (p : ZMod ℓ) = 0 := by
        have hc : (p : ZMod ℓ) = (k : ZMod ℓ) * (m : ZMod ℓ) + (a.val : ZMod ℓ) := by
          rw [← Int.cast_natCast p, hp_eq]; push_cast; rfl
        rw [hc, hm_eq]; linear_combination -((a.val : ZMod ℓ) * ZMod.inv_mul_of_unit _ hk_u)
      exact hp_gtQ (((Nat.prime_dvd_prime_iff_eq hℓ_p
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_d).1).2.1).mp
          ((ZMod.natCast_eq_zero_iff p ℓ).mp hp_zmod)) ▸ hℓQ)
  · have hsub_P : P x ⊆ P (x + y) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
    have hPsmall_le : #(Pdiff.filter (· ≤ Q)) ≤ Q := (Finset.card_le_card (t := Finset.Icc 1 Q)
      fun p hp ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).1).1,
        (Finset.mem_filter.mp hp).2⟩).trans_eq (by simp)
    have hdecomp_p (p : ℕ) (hp : p ∈ Plarge) : p = k * ((p - a.val) / k) + a.val := by
      have hp_mod :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).2.2
      have ha₀ : a.val ≤ p := by
        by_contra! hlt
        have hv := ZMod.val_natCast_of_lt (hlt.trans (ZMod.val_lt a)); rw [hp_mod] at hv; omega
      have := Nat.mul_div_cancel' <| (ZMod.natCast_eq_zero_iff (p - a.val) k).mp <| by
        rw [Nat.cast_sub ha₀, hp_mod, ZMod.natCast_zmod_val, sub_self]
      omega
    have hPlarge_le_A : #Plarge ≤ #A := by
      refine Finset.card_le_card_of_injOn (fun p : ℕ ↦ (((p - a.val : ℕ) / k : ℕ) : ℤ))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          rw [hdecomp_p p₁ hp₁, hdecomp_p p₂ hp₂, Int.ofNat.inj heq])
      have hp_eq := hdecomp_p p hp
      obtain ⟨hp_hi, hp_nlo⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hp_Icc, hp_pr, hp_m⟩ := Finset.mem_filter.mp hp_hi; rw [Finset.mem_Icc] at hp_Icc
      have hp_gt_x : x < p := by by_contra! hpx; exact hp_nlo (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp_Icc.1, Nat.le_floor hpx⟩, hp_pr, hp_m⟩)
      set m : ℕ := (p - a.val) / k
      have hpR : (p : ℝ) = (k : ℝ) * m + a.val := by exact_mod_cast hp_eq
      have hm_gt : ⌊(x - a.val) / k⌋ < (m : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast ((div_lt_iff₀ hk_pos).mpr (by linarith)))
      have hm_le : (m : ℤ) ≤ ⌊(x - a.val) / k⌋ + ⌈y / k⌉₊ := Int.lt_add_one_iff.mp <| by
        have h1 : (m : ℝ) ≤ (x - a.val) / k + y / k := by
          have : (p : ℝ) ≤ x + y := (Nat.cast_le.mpr hp_Icc.2).trans (Nat.floor_le (by linarith))
          rw [show (x - a.val) / k + y / k = (x + y - a.val) / k by ring, le_div_iff₀ hk_pos]
          linarith
        exact_mod_cast (show ((m : ℤ) : ℝ) < ((⌊(x - a.val) / k⌋ + ⌈y / k⌉₊ : ℤ) : ℝ) + 1 by
          push_cast; linarith [Int.sub_one_lt_floor ((x - a.val) / k), Nat.le_ceil (y / k)])
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩, p, hp,
        by dsimp [m]; exact_mod_cast hp_eq⟩
    rw [primeCountMod_def, primeCountMod_def, ← Nat.cast_sub (Finset.card_le_card hsub_P),
      ← Finset.inter_eq_left.mpr hsub_P, ← Finset.card_sdiff]
    have hsplit : #Pdiff = #(Pdiff.filter (· ≤ Q)) + #Plarge :=
      (Finset.card_filter_add_card_filter_not (s := Pdiff) (· ≤ Q)).symm
    exact_mod_cast hsplit.le.trans (Nat.add_le_add hPsmall_le hPlarge_le_A)

private lemma log_lt_sqrt_of_pos {u : ℝ} (hu : 0 < u) : Real.log u < Real.sqrt u := by
  set t : ℝ := Real.sqrt u; have ht : 0 < t := Real.sqrt_pos.mpr hu
  have hlog_t := Real.log_le_sub_one_of_pos (div_pos ht (Real.exp_pos 1))
  rw [Real.log_div ht.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog_t
  have hlt : Real.log t < t / 2 := (by linarith : Real.log t ≤ t / Real.exp 1).trans_lt <|
    div_lt_div_of_pos_left ht two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])
  rw [show Real.log u = 2 * Real.log t by dsimp [t]; rw [Real.log_sqrt hu.le]; ring]; linarith

private lemma brun_titchmarsh_of_Q {k : ℕ} [NeZero k] (a : ZMod k) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 2 * (k : ℝ) ≤ y) {Q : ℕ} (hQ1 : 1 ≤ Q) (c₁ c₂ c₃ : ℝ) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (hnum : (⌈y / k⌉₊ : ℝ) - 1 + (Q : ℝ) ^ 2 < c₁ * (y / k))
    (hden : c₂ * Real.log (y / k) < Real.log ((Q : ℝ) + 1))
    (hQ_ub : (Q : ℝ) ≤ c₃ * (y / k) / Real.log (y / k)) :
    (primeCountMod k a (x + y) : ℝ) - (primeCountMod k a x : ℝ) <
      (c₁ / c₂ + c₃) * y / ((k.totient : ℝ) * Real.log (y / k)) := by
  have hk1 : 1 ≤ k := NeZero.pos k; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have htot_pos : (0 : ℝ) < k.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk1)
  set u : ℝ := y / k; have hu_pos : 0 < u := by linarith [(le_div_iff₀ hk_pos).mpr hy]
  have hLu : 0 < Real.log u := Real.log_pos (by linarith [(le_div_iff₀ hk_pos).mpr hy])
  obtain ⟨A, hA_sifted, hcard_le⟩ := brun_titchmarsh_sifted_card a hx (by linarith : 0 < y) Q
  have hL_gt : (k.totient : ℝ) / k * (c₂ * Real.log u) <
      largeSieveDenom Q (siftedCoprimeDensity k) :=
    (mul_lt_mul_of_pos_left hden (div_pos htot_pos hk_pos)).trans
      (largeSieveDenom_siftedCoprimeDensity k Q ▸ sum_inv_totient_squarefree_coprime_gt hk1 hQ1)
  have hA_bound : (#A : ℝ) < (c₁ / c₂) * y / ((k.totient : ℝ) * Real.log u) := by
    have hnum_nn : 0 ≤ (⌈u⌉₊ : ℝ) - 1 + (Q : ℝ) ^ 2 :=
      add_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.ceil_pos.mpr hu_pos)) (sq_nonneg _)
    have hdiv := div_lt_div₀ hnum hL_gt.le (hnum_nn.trans hnum.le)
      (mul_pos (div_pos htot_pos hk_pos) (mul_pos hc₂ hLu))
    refine (montgomery_vaughan_arithmetic_large_sieve (Nat.ceil_pos.mpr hu_pos) hQ1
      hA_sifted).trans_lt (hdiv.trans_eq ?_)
    dsimp [u]; field_simp [hk_pos.ne', htot_pos.ne', hLu.ne', hc₂.ne']
  have hQ_bound : (Q : ℝ) ≤ c₃ * y / ((k.totient : ℝ) * Real.log u) := by
    have hy_ge : u * (k.totient : ℝ) ≤ y := (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.totient_le k) hu_pos.le).trans_eq (div_mul_cancel₀ y hk_pos.ne')
    refine hQ_ub.trans ?_; rw [div_le_div_iff₀ hLu (mul_pos htot_pos hLu)]
    nlinarith [mul_nonneg hc₃ hLu.le]
  linarith [show (c₁ / c₂) * y / ((k.totient : ℝ) * Real.log u) +
      c₃ * y / ((k.totient : ℝ) * Real.log u) =
      (c₁ / c₂ + c₃) * y / ((k.totient : ℝ) * Real.log u) by ring]

/-- **Montgomery–Vaughan explicit Brun–Titchmarsh bound**: for any nonzero modulus $k \ge 1$, any
$a \in (\mathbb{Z}/k\mathbb{Z})^\times$, and all $x \ge 0$ and $y \ge 2k$,
$\pi(x + y; k, a) - \pi(x; k, a) < \frac{5\, y}{\varphi(k)\, \log(y / k)}$. -/
theorem montgomery_vaughan_brun_titchmarsh_bound {k : ℕ} [NeZero k] {a : ZMod k} (_ha : IsUnit a)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 2 * (k : ℝ) ≤ y) :
    (primeCountMod k a (x + y) : ℝ) - (primeCountMod k a x : ℝ) <
      5 * y / ((k.totient : ℝ) * Real.log (y / k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k); set u : ℝ := y / k
  have hu2 : 2 ≤ u := (le_div_iff₀ hk_pos).mpr hy; have hu_pos : 0 < u := by linarith
  set Q : ℕ := ⌊Real.sqrt u⌋₊
  have hQ_le : (Q : ℝ) ≤ Real.sqrt u := Nat.floor_le (by positivity)
  have hQ2 : (Q : ℝ) ^ 2 ≤ u :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2).trans_eq (Real.sq_sqrt hu_pos.le)
  have hden : (1 / 2 : ℝ) * Real.log u < Real.log ((Q : ℝ) + 1) := by
    rw [show (1 / 2 : ℝ) * Real.log u = Real.log (Real.sqrt u) by
      rw [Real.log_sqrt hu_pos.le]; ring]
    exact Real.log_lt_log (by positivity) (Nat.lt_floor_add_one _)
  have hQ_ub : (Q : ℝ) ≤ 1 * u / Real.log u := by
    have hmul := mul_lt_mul_of_pos_left (log_lt_sqrt_of_pos hu_pos) (Real.sqrt_pos.mpr hu_pos)
    rw [Real.mul_self_sqrt hu_pos.le] at hmul
    exact hQ_le.trans (((lt_div_iff₀ (Real.log_pos (by linarith))).mpr hmul).le.trans_eq (by ring))
  exact (brun_titchmarsh_of_Q a hx hy
    (Nat.floor_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)))
    2 (1 / 2) 1 (by norm_num) zero_le_one (by linarith [Nat.ceil_lt_add_one hu_pos.le])
    hden hQ_ub).trans_eq (by dsimp [u]; norm_num)

/-- **Montgomery–Vaughan asymptotic $(2 + \varepsilon)$ Brun–Titchmarsh bound**: for every
$\varepsilon > 0$, there exists $Y_0 \ge 2$ such that for all nonzero $k \ge 1$, all
$a \in (\mathbb{Z}/k\mathbb{Z})^\times$, and all $x \ge 0$ and $y \ge Y_0 k$,
$\pi(x + y; k, a) - \pi(x; k, a) < \frac{(2 + \varepsilon)\, y}{\varphi(k)\, \log(y / k)}$. -/
theorem montgomery_vaughan_brun_titchmarsh_eps_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ {k : ℕ} [NeZero k] {a : ZMod k}, IsUnit a →
      ∀ {x y : ℝ}, 0 ≤ x → Y₀ * (k : ℝ) ≤ y →
        (primeCountMod k a (x + y) : ℝ) - (primeCountMod k a x : ℝ) <
          (2 + ε) * y / ((k.totient : ℝ) * Real.log (y / k)) := by
  set δ₀ : ℝ := min (1 / 4) (ε / 7); have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  set M₀ : ℝ := 4 / δ₀ ^ 2
  have hM₀_ge : 64 ≤ M₀ := by
    dsimp [M₀]; rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hδ₀_pos.le (min_le_left (1 / 4 : ℝ) (ε / 7)) 2]
  set Y₀ : ℝ := max (Real.exp M₀) ((δ₀⁻¹) ^ 2)
  have hY₀ : 2 ≤ Y₀ := le_trans (by linarith [Real.add_one_le_exp M₀]) (le_max_left _ _)
  refine ⟨Y₀, hY₀, fun {k} _ {a} _ {x y} hx hy ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k); set u : ℝ := y / k
  have hu_ge : Y₀ ≤ u := (le_div_iff₀ hk_pos).mpr hy; have hu_pos : 0 < u := by linarith
  have hy_pos : 0 < y := (div_mul_cancel₀ y hk_pos.ne') ▸ mul_pos hu_pos hk_pos
  set L : ℝ := Real.log u
  have hL_ge : M₀ ≤ L := (Real.le_log_iff_exp_le hu_pos).mpr ((le_max_left _ _).trans hu_ge)
  have hL_pos : 0 < L := by linarith
  set s : ℝ := Real.sqrt u; have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
  have hs_ge : δ₀⁻¹ ≤ s := (Real.sqrt_sq (inv_nonneg.mpr hδ₀_pos.le)).symm.trans_le
    (Real.sqrt_le_sqrt ((le_max_right _ _).trans hu_ge))
  set Q : ℕ := ⌊s / L⌋₊; have hQ_le : (Q : ℝ) ≤ s / L := Nat.floor_le (by positivity)
  have hQ2_le : (Q : ℝ) ^ 2 ≤ δ₀ * u := by
    have h2 : δ₀⁻¹ ≤ M₀ := by
      dsimp [M₀]; rw [inv_eq_one_div, div_le_div_iff₀ hδ₀_pos (by positivity)]
      nlinarith [min_le_left (1 / 4 : ℝ) (ε / 7)]
    have hL2 : δ₀⁻¹ ≤ L ^ 2 := h2.trans (hL_ge.trans (le_self_pow₀ (by linarith) two_ne_zero))
    calc (Q : ℝ) ^ 2 ≤ (s / L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
      _ = u / L ^ 2 := by rw [div_pow, Real.sq_sqrt hu_pos.le]
      _ ≤ u / δ₀⁻¹ := div_le_div_of_nonneg_left hu_pos.le (inv_pos.mpr hδ₀_pos) hL2
      _ = δ₀ * u := by rw [div_inv_eq_mul, mul_comm]
  have hlogL_lt : Real.log L < (1 / 2) * δ₀ * L := by
    have hsL : 2 / δ₀ ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / δ₀), div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact Real.sqrt_le_sqrt hL_ge
    have h2 : 2 ≤ Real.sqrt L * δ₀ := (div_le_iff₀ hδ₀_pos).mp hsL
    exact (log_lt_sqrt_of_pos hL_pos).trans_le
      (by nlinarith [Real.sqrt_nonneg L, Real.mul_self_sqrt hL_pos.le])
  have hden : ((1 - δ₀) / 2) * L < Real.log ((Q : ℝ) + 1) := by
    have hlt := Real.log_lt_log (div_pos hs_pos hL_pos) (Nat.lt_floor_add_one (s / L))
    rw [Real.log_div hs_pos.ne' hL_pos.ne',
      show Real.log s = (1 / 2) * L by dsimp [s, L]; rw [Real.log_sqrt hu_pos.le]; ring] at hlt
    linarith
  have hQ_ub : (Q : ℝ) ≤ δ₀ * u / L := hQ_le.trans <| div_le_div_of_nonneg_right
    (by have h1 : 1 ≤ s * δ₀ := (div_le_iff₀ hδ₀_pos).mp (inv_eq_one_div δ₀ ▸ hs_ge)
        nlinarith [Real.mul_self_sqrt hu_pos.le]) hL_pos.le
  have hbt := brun_titchmarsh_of_Q a hx (by nlinarith : 2 * (k : ℝ) ≤ y)
    (Nat.floor_pos.mpr ((one_lt_div hL_pos).mpr (log_lt_sqrt_of_pos hu_pos)).le)
    (1 + δ₀) ((1 - δ₀) / 2) δ₀ (by linarith [min_le_left (1 / 4 : ℝ) (ε / 7)]) hδ₀_pos.le
    (by change (⌈u⌉₊ : ℝ) - 1 + (Q : ℝ) ^ 2 < (1 + δ₀) * u
        linarith [Nat.ceil_lt_add_one hu_pos.le, hQ2_le]) hden hQ_ub
  have hconst_le : (1 + δ₀) / ((1 - δ₀) / 2) + δ₀ ≤ 2 + ε := by
    have h4 : 4 * δ₀ / (1 - δ₀) ≤ 4 * δ₀ / (3 / 4) := div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 7)])
    have hrw : (1 + δ₀) / ((1 - δ₀) / 2) + δ₀ = 2 + (4 * δ₀ / (1 - δ₀) + δ₀) := by
      field_simp [(by linarith [min_le_left (1 / 4 : ℝ) (ε / 7)] : 1 - δ₀ ≠ 0)]; ring
    linarith [min_le_right (1 / 4 : ℝ) (ε / 7)]
  exact hbt.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hy_pos.le)
    (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos k))) hL_pos).le)

/-! ### 5. Sharpness and Non-Spacing Counterexample Witnesses -/

/-- Extremal equality at $N = 1$ for $R \ge 1$ equally spaced frequencies $k / R$ ($0 \le k < R$)
with spacing $\delta = 1 / R$: both sides equal $R\, |c_{M+1}|^2$. -/
theorem montgomery_vaughan_additive_large_sieve_eq_of_equispaced {R : ℕ} (hR : 1 ≤ R)
    (c : ℤ → ℂ) (M : ℤ) :
    IsWellSpacedModOne ((R : ℝ)⁻¹) (fun k : Fin R ↦ (k.val : ℝ) / R) ∧
      ∑ k : Fin R, ‖CircleMethod.trigPoly c M 1 ((k.val : ℝ) / R)‖ ^ 2 =
        ((1 : ℝ) - 1 + ((R : ℝ)⁻¹)⁻¹) * ∑ n ∈ Finset.Ioc M (M + 1), ‖c n‖ ^ 2 := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine ⟨isWellSpacedModOne_iff.mpr fun i j hij ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((i.val : ℝ) / R - (j.val : ℝ) / R)
    rw [hm, show (i.val : ℝ) / R - (j.val : ℝ) / R - m =
        (((i.val : ℤ) - j.val - m * R : ℤ) : ℝ) / R by push_cast; field_simp [hR_pos.ne'],
      abs_div, abs_of_pos hR_pos, ← one_div]
    refine div_le_div_of_nonneg_right ?_ hR_pos.le
    exact_mod_cast Int.one_le_abs fun h0 ↦ hij (Fin.ext (by
      have hdiv : (R : ℤ) ∣ (i.val : ℤ) - j.val := ⟨m, by
        have : (i.val : ℝ) - j.val - m * R = 0 := by exact_mod_cast h0
        exact_mod_cast (by linarith : (i.val : ℝ) - j.val = R * m)⟩
      have := Int.eq_zero_of_abs_lt_dvd hdiv (abs_lt.mpr ⟨by omega, by omega⟩); omega))
  · have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by ext n; simp; omega
    simp [CircleMethod.trigPoly_def, hIoc, CircleMethod.norm_stdExp]

/-- Non-spacing counterexample witnesses: when two points collide ($\alpha_0 = \alpha_1 = 0$),
the Montgomery–Vaughan bound fails both at $\delta = 1$ on `Fin 2` and at $\delta = 1 / 2$ on
`Fin 3`. -/
theorem exists_not_montgomery_vaughan_of_not_wellSpaced :
    (let α : Fin 2 → ℝ := fun _ ↦ 0;
      α 0 = 0 ∧ α 1 = 0 ∧ ¬ IsWellSpacedModOne 1 α ∧
        ((1 : ℝ) - 1 + (1 : ℝ)⁻¹) * ∑ _n ∈ Finset.Ioc (0 : ℤ) 1, ‖(1 : ℂ)‖ ^ 2 <
          ∑ i : Fin 2, ‖CircleMethod.trigPoly (fun _ ↦ 1) 0 1 (α i)‖ ^ 2) ∧
    (let α : Fin 3 → ℝ := fun i ↦ if i.val = 2 then 1 / 2 else 0;
      α 0 = 0 ∧ α 1 = 0 ∧ ¬ IsWellSpacedModOne (1 / 2) α ∧
        ((1 : ℝ) - 1 + (1 / 2 : ℝ)⁻¹) * ∑ _n ∈ Finset.Ioc (0 : ℤ) 1, ‖(1 : ℂ)‖ ^ 2 <
          ∑ i : Fin 3, ‖CircleMethod.trigPoly (fun _ ↦ 1) 0 1 (α i)‖ ^ 2) := by
  have hIoc0 : Finset.Ioc (0 : ℤ) 1 = {1} := by decide
  have htp (γ : ℝ) : ‖CircleMethod.trigPoly (fun _ ↦ 1) 0 1 γ‖ = 1 := by
    rw [CircleMethod.trigPoly_def, show Finset.Ioc (0 : ℤ) (0 + (1 : ℕ)) = {1} by decide,
      Finset.sum_singleton, one_mul, CircleMethod.norm_stdExp]
  refine ⟨⟨rfl, rfl, fun h ↦ ?_, by simp [htp, hIoc0]⟩,
    ⟨rfl, rfl, fun h ↦ ?_, by simp [htp, hIoc0]; norm_num⟩⟩
  · have h01 := (isWellSpacedModOne_iff.mp h) (show (0 : Fin 2) ≠ 1 by decide)
    simp only [sub_self, Real.distInt_zero] at h01; norm_num at h01
  · have h01 := (isWellSpacedModOne_iff.mp h) (show (0 : Fin 3) ≠ 1 by decide)
    simp only [Fin.val_zero, Fin.val_one, OfNat.one_ne_ofNat, ↓reduceIte] at h01; norm_num at h01

end LargeSieve
