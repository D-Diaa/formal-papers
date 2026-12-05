module

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov
public import PaperLib.NumberTheory.Sieve.BombieriVinogradov

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.NumberTheory.Sieve.FullBombieriVinogradov
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting

/-!
# Siegel–Walfisz Character-Sum Input, Small-Conductor Transfer, and Progression Reductions

Small-conductor Siegel–Walfisz input and progression main-term reductions for the Vaughan-identity
proof of the Bombieri–Vinogradov theorem (R. C. Vaughan, *C. R. Acad. Sci. Paris Sér. A* **285**
(1977), A981–A983; H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM **74**, Springer,
2000, Chapters 22, 24, and 28).

## Main results

- **Siegel–Walfisz character-sum bounds and primitive transfer**: `SiegelWalfiszBound`,
  `nonempty_siegelWalfiszBound`, `classicalSiegelWalfiszBound`,
  `norm_sum_vonMangoldt_le_primitiveCharacter_add`,
  `exists_norm_sum_vonMangoldt_small_conductor_le`.
- **Small-conductor average Bombieri–Vinogradov contribution**: `smallConductorErrorSum`,
  `smallConductorErrorSum_le_sum_primitive`, `exists_smallConductorErrorSum_le_of_bound`,
  `exists_smallConductorErrorSum_rpow_le`, `exists_smallConductorErrorSum_cutoff_le`.
- **Progression main-term equivalence and prime-power stripping**: `psiProg`, `thetaProg`,
  `piProg`, `exists_abs_sum_maxPsiLinearError_sub_le`, `psiProg_sub_thetaProg_bounds`,
  `sum_maxThetaModError_le_of_sum_maxPsiModError_le`,
  `piProg_natCast_eq_thetaProg_div_log_add_sum`.
- **Concrete evaluations and principal-character sharpness**: `psiProg_six_six_five`,
  `psiProg_nine_four_one_sub_thetaProg`, `imprimitive_discrepancy_mod_six_two_four_eight`,
  `smallConductorErrorSum_two_three_six_pos`, `not_exists_principal_poly_decay`,
  `not_exists_principal_mod_three_siegelWalfisz`.
-/
@[expose] public section
namespace NumberTheory.SieveMethods.VaughanDispersion.SiegelWalfiszInput
open ArithmeticFunction Finset
open scoped DirichletCharacter
private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have hexp : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp

private lemma finset_Icc_one_eq_Ioc_zero (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

private lemma floor_le_one_of_lt_two {x : ℝ} (hx : x < 2) : ⌊x⌋₊ ≤ 1 := by
  by_cases hx0 : 0 ≤ x
  · exact Nat.lt_succ_iff.mp ((Nat.floor_lt hx0).mpr (by norm_cast))
  · rw [Nat.floor_of_nonpos (not_le.mp hx0).le]
    omega

private lemma sum_Icc_vonMangoldt_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : (∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n) = 0 := by
  have hfl := floor_le_one_of_lt_two hx
  refine sum_eq_zero fun n hn ↦ ?_
  have hnI := mem_Icc.mp hn
  rw [show n = 1 by omega, vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul]

private lemma exists_rpow_log_le_mul_self (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 3 ≤ x → (Real.log x) ^ B ≤ K * x := by
  let m : ℕ := ⌈max B 0⌉₊
  have hm_ge : B ≤ (m : ℝ) := (le_max_left B 0).trans (Nat.le_ceil (max B 0))
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  refine ⟨(m.factorial : ℝ), hfac_pos, fun x hx ↦ ?_⟩
  have hpow_le : (Real.log x) ^ B ≤ (Real.log x) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_log_of_three_le hx) hm_ge
  have hexp := Real.pow_div_factorial_le_exp (Real.log x)
    (by linarith [one_le_log_of_three_le hx]) m
  rw [Real.exp_log (by linarith)] at hexp
  exact hpow_le.trans (by linarith [(div_le_iff₀ hfac_pos).mp hexp])

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hexp := Real.add_one_le_exp (Real.log (Real.sqrt x))
  rw [Real.exp_log (Real.sqrt_pos.mpr hx), Real.log_sqrt hx.le] at hexp
  linarith

private lemma log_add_one_le_two_mul_log {x q : ℝ} (hx : 3 ≤ x) (hq1 : 1 ≤ q) (hqx : q ≤ x) :
    Real.log (q + 1) ≤ 2 * Real.log x := by
  have hlog := Real.log_le_log (by linarith) (by nlinarith : q + 1 ≤ x ^ 2)
  rwa [Real.log_pow, Nat.cast_ofNat] at hlog

private lemma log_add_two_le_two_mul_log {x : ℝ} (hx : 3 ≤ x) :
    Real.log (x + 2) ≤ 2 * Real.log x := by
  have hlog := Real.log_le_log (by linarith) (by nlinarith : x + 2 ≤ x ^ 2)
  rwa [Real.log_pow, Nat.cast_ofNat] at hlog

private lemma twelve_mul_log_add_one_le {x Q : ℝ} (hx : 3 ≤ x) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) :
    12 * (Real.log Q + 1) ≤ 24 * Real.log x := by
  linarith [one_le_log_of_three_le hx, Real.log_le_log (by linarith) hQx]

/-! ### Section 1: Siegel–Walfisz Character-Sum Bounds and Primitive-to-Induced Transfer -/

/-- Classical Davenport Chapter 22 Siegel–Walfisz character-sum bound of order `A`. -/
structure SiegelWalfiszBound (A : ℝ) where
  /-- Uniform positive constant in the Siegel–Walfisz twisted character-sum bound. -/
  const : ℝ
  /-- Positivity of `const`. -/
  const_pos : 0 < const
  /-- Uniform character-sum estimate across all `x ≥ 3`, `1 ≤ q ≤ (log x) ^ A`, and `χ ≠ 1`. -/
  norm_sum_vonMangoldt_mul_le :
    ∀ {x : ℝ}, 3 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖ ≤ const * x / (Real.log x) ^ A

/-- Identification of the `Icc 1 ⌊x⌋₊` twisted von Mangoldt sum with `Chebyshev.psiTwist`. -/
theorem SiegelWalfiszBound.sum_vonMangoldt_eq_psiTwist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (x : ℝ) : (∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n) = Chebyshev.psiTwist χ x := by
  rw [Chebyshev.psiTwist_def, finset_Icc_one_eq_Ioc_zero]

/-- `Chebyshev.psiTwist` formulation of a `SiegelWalfiszBound A` witness. -/
theorem SiegelWalfiszBound.norm_psiTwist_le {A : ℝ} (sw : SiegelWalfiszBound A) {x : ℝ}
    (hx : 3 ≤ x) (q : ℕ) [NeZero q] (hq : (q : ℝ) ≤ (Real.log x) ^ A)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖Chebyshev.psiTwist χ x‖ ≤ sw.const * x / (Real.log x) ^ A := by
  rw [← SiegelWalfiszBound.sum_vonMangoldt_eq_psiTwist]
  exact sw.norm_sum_vonMangoldt_mul_le hx q hq χ hχ

/-- Monotonicity of `SiegelWalfiszBound` in the exponent `A ≤ B`. -/
def SiegelWalfiszBound.mono {A B : ℝ} (hAB : A ≤ B) (sw : SiegelWalfiszBound B) :
    SiegelWalfiszBound A where
  const := sw.const
  const_pos := sw.const_pos
  norm_sum_vonMangoldt_mul_le := by
    intro x hx q _ hq χ hχ
    have hlog1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
    have hrpow : (Real.log x) ^ A ≤ (Real.log x) ^ B := Real.rpow_le_rpow_of_exponent_le hlog1 hAB
    exact (sw.norm_sum_vonMangoldt_mul_le hx q (hq.trans hrpow) χ hχ).trans
      (div_le_div_of_nonneg_left (mul_nonneg sw.const_pos.le (by linarith))
        (Real.rpow_pos_of_pos (by linarith) A) hrpow)

/-- Definitional specification of `SiegelWalfiszBound.mono`. -/
theorem SiegelWalfiszBound.mono_def {A B : ℝ} (hAB : A ≤ B) (sw : SiegelWalfiszBound B) :
    (sw.mono hAB).const = sw.const ∧ 0 < (sw.mono hAB).const := ⟨rfl, sw.const_pos⟩

/-- The constant of `SiegelWalfiszBound.mono` equals the original constant. -/
@[simp] theorem SiegelWalfiszBound.mono_const {A B : ℝ} (hAB : A ≤ B)
    (sw : SiegelWalfiszBound B) : (sw.mono hAB).const = sw.const := rfl

/-- **Unconditional existence of a Siegel–Walfisz constant for every real exponent `A : ℝ`.** -/
theorem exists_siegelWalfiszBound_const (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 3 ≤ x → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖ ≤ C * x / (Real.log x) ^ A := by
  let A' : ℝ := max A 1
  obtain ⟨C₁, c₁, hC₁_pos, hc₁_pos, htwist⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound A'
      (lt_of_lt_of_le zero_lt_one (le_max_right A 1))
  obtain ⟨K, hK_pos, hK⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le c₁ A hc₁_pos
  refine ⟨C₁ * K, mul_pos hC₁_pos hK_pos, fun {x} hx q _ hq χ hχ ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hq' : (q : ℝ) ≤ (Real.log x) ^ A' :=
    hq.trans (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left A 1))
  rw [SiegelWalfiszBound.sum_vonMangoldt_eq_psiTwist,
    le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) A)]
  calc
    ‖Chebyshev.psiTwist χ x‖ * (Real.log x) ^ A
      ≤ (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) * (Real.log x) ^ A :=
        mul_le_mul_of_nonneg_right (htwist x hx q hq' χ hχ) (by positivity)
    _ = C₁ * x * ((Real.log x) ^ A * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by ring
    _ ≤ C₁ * x * K := mul_le_mul_of_nonneg_left (hK x hx) (mul_nonneg hC₁_pos.le (by linarith))
    _ = C₁ * K * x := by ring

/-- Canonical unconditional `SiegelWalfiszBound A` witness for any real exponent `A : ℝ`. -/
noncomputable def classicalSiegelWalfiszBound (A : ℝ) : SiegelWalfiszBound A where
  const := Classical.choose (exists_siegelWalfiszBound_const A)
  const_pos := (Classical.choose_spec (exists_siegelWalfiszBound_const A)).1
  norm_sum_vonMangoldt_mul_le := (Classical.choose_spec (exists_siegelWalfiszBound_const A)).2

/-- Definitional specification of `classicalSiegelWalfiszBound`. -/
theorem classicalSiegelWalfiszBound_def (A : ℝ) :
    (classicalSiegelWalfiszBound A).const = Classical.choose (exists_siegelWalfiszBound_const A) :=
  rfl

/-- Positivity of the constant of `classicalSiegelWalfiszBound A`. -/
theorem classicalSiegelWalfiszBound_const_pos (A : ℝ) : 0 < (classicalSiegelWalfiszBound A).const :=
  (classicalSiegelWalfiszBound A).const_pos

/-- **Unconditional inhabitation of `SiegelWalfiszBound A` for every `A : ℝ`.** -/
theorem nonempty_siegelWalfiszBound (A : ℝ) : Nonempty (SiegelWalfiszBound A) :=
  ⟨classicalSiegelWalfiszBound A⟩

/-- **Pointwise coprimality discrepancy bound between `χ` and `χ.primitiveCharacter`**. -/
theorem norm_sum_vonMangoldt_sub_primitiveCharacter_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n) -
        (∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ.primitiveCharacter n)‖ ≤
      2 * Real.log ((q : ℝ) + 1) * Real.log (x + 2) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hlogq_nn : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlogx2_nn : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
  by_cases hx2 : x < 2
  · rw [sum_Icc_vonMangoldt_eq_zero_of_lt_two hx2 χ,
      sum_Icc_vonMangoldt_eq_zero_of_lt_two hx2 χ.primitiveCharacter, sub_self, norm_zero]
    positivity
  · have hx_ge2 : 2 ≤ x := not_lt.mp hx2
    rw [SiegelWalfiszBound.sum_vonMangoldt_eq_psiTwist,
      SiegelWalfiszBound.sum_vonMangoldt_eq_psiTwist]
    have hlogq_le : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlogx_le : Real.log x ≤ Real.log (x + 2) := Real.log_le_log (by linarith) (by linarith)
    have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    exact (Chebyshev.norm_psiTwist_sub_primitiveCharacter_le χ hx_ge2).trans (by gcongr)

/-- **Primitive-to-Induced Small-Conductor Transfer Inequality** (Davenport Ch. 28 §4). -/
theorem norm_sum_vonMangoldt_le_primitiveCharacter_add {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖ ≤
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ.primitiveCharacter n‖ +
        2 * Real.log ((q : ℝ) + 1) * Real.log (x + 2) := by
  let S₁ := ∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n
  let S₂ := ∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ.primitiveCharacter n
  have htri : ‖S₁‖ ≤ ‖S₂‖ + ‖S₁ - S₂‖ :=
    (congrArg norm (add_sub_cancel S₂ S₁).symm).trans_le (norm_add_le S₂ (S₁ - S₂))
  exact htri.trans (add_le_add le_rfl (norm_sum_vonMangoldt_sub_primitiveCharacter_le χ hx))

private lemma primitiveCharacter_ne_one_of_one_lt_conductor {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hd : 1 < χ.conductor) : χ.primitiveCharacter ≠ 1 := by
  have hne0 : NeZero χ.conductor := ⟨by omega⟩
  intro h1
  have hc1 : χ.primitiveCharacter.conductor = 1 := by
    rw [h1]
    exact DirichletCharacter.conductor_one
  have hc_eq : χ.primitiveCharacter.conductor = χ.conductor :=
    (DirichletCharacter.isPrimitive_def χ.primitiveCharacter).mp χ.primitiveCharacter_isPrimitive
  omega

/-- **Conditional Small-Conductor Transfer from `SiegelWalfiszBound`**. -/
theorem norm_sum_vonMangoldt_small_conductor_le_of_bound {A₀ A₁ : ℝ} (hA : A₀ ≤ A₁)
    (sw : SiegelWalfiszBound A₁) {x : ℝ} (hx : 3 ≤ x) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hd_gt : 1 < χ.conductor)
    (hd_le : (χ.conductor : ℝ) ≤ (Real.log x) ^ A₀) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖ ≤
      sw.const * x / (Real.log x) ^ A₁ + 2 * Real.log ((q : ℝ) + 1) * Real.log (x + 2) := by
  have hne_d : NeZero χ.conductor := ⟨by omega⟩
  have hd_A1 : (χ.conductor : ℝ) ≤ (Real.log x) ^ A₁ :=
    hd_le.trans (Real.rpow_le_rpow_of_exponent_le (one_le_log_of_three_le hx) hA)
  have hprim_bd := sw.norm_sum_vonMangoldt_mul_le hx χ.conductor hd_A1 χ.primitiveCharacter
    (primitiveCharacter_ne_one_of_one_lt_conductor hd_gt)
  exact (norm_sum_vonMangoldt_le_primitiveCharacter_add χ (by linarith)).trans
    (add_le_add hprim_bd le_rfl)

/-- **Unconditional Small-Conductor Saving Inside Large Composite Moduli**. -/
theorem exists_norm_sum_vonMangoldt_small_conductor_le (A A₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 3 ≤ x → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ x →
      ∀ (χ : DirichletCharacter ℂ q), 1 < χ.conductor →
        (χ.conductor : ℝ) ≤ (Real.log x) ^ A₀ →
          ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖ ≤ C * x / (Real.log x) ^ A := by
  let A_pos : ℝ := max A 0
  let A₁ : ℝ := max A₀ A_pos
  let sw := classicalSiegelWalfiszBound A₁
  obtain ⟨K, hK_pos, hK⟩ := exists_rpow_log_le_mul_self (A_pos + 2)
  refine ⟨sw.const + 8 * K, add_pos sw.const_pos (by positivity),
    fun {x} hx q hq1 hqx χ hd_gt hd_le ↦ ?_⟩
  have hne_q : NeZero q := ⟨by omega⟩
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hstep1 :=
    norm_sum_vonMangoldt_small_conductor_le_of_bound (le_max_left A₀ A_pos) sw hx χ hd_gt hd_le
  have hrpow_A : (Real.log x) ^ A ≤ (Real.log x) ^ A₁ :=
    Real.rpow_le_rpow_of_exponent_le hlog1 ((le_max_left A 0).trans (le_max_right A₀ A_pos))
  have hfirst : sw.const * x / (Real.log x) ^ A₁ ≤ sw.const * x / (Real.log x) ^ A :=
    div_le_div_of_nonneg_left (mul_nonneg sw.const_pos.le (by linarith))
      (Real.rpow_pos_of_pos hlog_pos A) hrpow_A
  have hq_log := log_add_one_le_two_mul_log hx (Nat.one_le_cast.mpr hq1) hqx
  have hx_log := log_add_two_le_two_mul_log hx
  have hlog_prod : 2 * Real.log ((q : ℝ) + 1) * Real.log (x + 2) ≤ 8 * (Real.log x) ^ 2 := by
    have hnn1 : 0 ≤ Real.log ((q : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
    have hnn2 : 0 ≤ Real.log (x + 2) := Real.log_nonneg (by linarith)
    calc
      2 * Real.log ((q : ℝ) + 1) * Real.log (x + 2)
        ≤ 2 * (2 * Real.log x) * (2 * Real.log x) := by gcongr
      _ = 8 * (Real.log x) ^ 2 := by ring
  have hsecond : 8 * (Real.log x) ^ 2 ≤ 8 * K * x / (Real.log x) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    have hpow_A : (Real.log x) ^ A ≤ (Real.log x) ^ A_pos :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left A 0)
    have hcomb : (Real.log x) ^ 2 * (Real.log x) ^ A_pos = (Real.log x) ^ (A_pos + 2) := by
      rw [Real.rpow_add hlog_pos, Real.rpow_two, mul_comm]
    calc
      8 * (Real.log x) ^ 2 * (Real.log x) ^ A
        ≤ 8 * (Real.log x) ^ 2 * (Real.log x) ^ A_pos := by gcongr
      _ = 8 * (Real.log x) ^ (A_pos + 2) := by rw [mul_assoc, hcomb]
      _ ≤ 8 * (K * x) := mul_le_mul_of_nonneg_left (hK x hx) (by norm_num)
      _ = 8 * K * x := by ring
  calc
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
      ≤ sw.const * x / (Real.log x) ^ A₁ + 2 * Real.log ((q : ℝ) + 1) * Real.log (x + 2) := hstep1
    _ ≤ sw.const * x / (Real.log x) ^ A + 8 * K * x / (Real.log x) ^ A :=
        add_le_add hfirst (hlog_prod.trans hsecond)
    _ = (sw.const + 8 * K) * x / (Real.log x) ^ A := by ring

/-! ### Section 2: Small-Conductor Average Bombieri–Vinogradov Contribution -/

/-- Small-conductor average Bombieri–Vinogradov character-sum error across `1 ≤ q ≤ ⌊Q⌋₊`. -/
noncomputable def smallConductorErrorSum (x Q_log Q : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ Q_log),
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖

/-- Definitional formula for `smallConductorErrorSum`. -/
theorem smallConductorErrorSum_def (x Q_log Q : ℝ) :
    smallConductorErrorSum x Q_log Q =
      ∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ Q_log),
          ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖ := rfl

/-- For `Q < 1`, `smallConductorErrorSum` vanishes. -/
theorem smallConductorErrorSum_of_lt_one_level {Q : ℝ} (hQ : Q < 1) (x Q_log : ℝ) :
    smallConductorErrorSum x Q_log Q = 0 := by
  rw [smallConductorErrorSum_def, Nat.floor_eq_zero.mpr hQ]
  simp

/-- For `Q_log < 2`, `smallConductorErrorSum` vanishes. -/
theorem smallConductorErrorSum_of_lt_two_conductor {Q_log : ℝ} (hQl : Q_log < 2)
    (x Q : ℝ) : smallConductorErrorSum x Q_log Q = 0 := by
  rw [smallConductorErrorSum_def]
  refine sum_eq_zero fun q _ ↦ ?_
  have hemp : (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ Q_log) = ∅ := by
    refine filter_eq_empty_iff.mpr fun χ _ hcond ↦ ?_
    have h2 : (2 : ℝ) ≤ χ.conductor := by exact_mod_cast (by omega : 2 ≤ χ.conductor)
    linarith [hcond.2]
  rw [hemp, sum_empty, mul_zero]

/-- For `x < 2`, `smallConductorErrorSum` vanishes because `Λ(1) = 0`. -/
theorem smallConductorErrorSum_of_lt_two_cutoff {x : ℝ} (hx : x < 2) (Q_log Q : ℝ) :
    smallConductorErrorSum x Q_log Q = 0 := by
  rw [smallConductorErrorSum_def]
  refine sum_eq_zero fun q _ ↦ ?_
  have h0 : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ Q_log),
        ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖) = 0 := by
    refine sum_eq_zero fun χ _ ↦ ?_
    rw [sum_Icc_vonMangoldt_eq_zero_of_lt_two hx χ, norm_zero]
  rw [h0, mul_zero]

/-- Nonnegativity of `smallConductorErrorSum`. -/
@[simp] theorem smallConductorErrorSum_nonneg (x Q_log Q : ℝ) :
    0 ≤ smallConductorErrorSum x Q_log Q := by
  rw [smallConductorErrorSum_def]
  exact sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Monotonicity of `smallConductorErrorSum` in `Q_log` and `Q`. -/
theorem smallConductorErrorSum_mono (x : ℝ) {Q_log₁ Q_log₂ Q₁ Q₂ : ℝ}
    (hQl : Q_log₁ ≤ Q_log₂) (hQ : Q₁ ≤ Q₂) :
    smallConductorErrorSum x Q_log₁ Q₁ ≤ smallConductorErrorSum x Q_log₂ Q₂ := by
  rw [smallConductorErrorSum_def, smallConductorErrorSum_def]
  let term (Ql : ℝ) (q : ℕ) : ℝ := (q.totient : ℝ)⁻¹ *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ Ql),
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
  have hstep1 : (∑ q ∈ Icc 1 ⌊Q₁⌋₊, term Q_log₁ q) ≤ ∑ q ∈ Icc 1 ⌊Q₁⌋₊, term Q_log₂ q := by
    refine sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_le_sum_of_subset_of_nonneg (fun χ hχ ↦ ?_) fun _ _ _ ↦ norm_nonneg _
    rcases mem_filter.mp hχ with ⟨hu, h1, hle⟩
    exact mem_filter.mpr ⟨hu, h1, hle.trans hQl⟩
  refine hstep1.trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hQ)) ?_)
  exact fun _ _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Per-modulus reduction of small-conductor character sums modulo `q` to primitive characters. -/
theorem sum_small_conductor_mod_le_divisors_primitive {x Q : ℝ} (Q_log : ℝ) (hx : 2 ≤ x)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ ⌊Q⌋₊) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ Q_log),
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖) ≤
      ∑ d ∈ q.divisors.filter (fun d ↦ 2 ≤ d ∧ d ≤ min ⌊Q⌋₊ ⌊Q_log⌋₊),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          (‖Chebyshev.psiTwist χ x‖ + 2 * Real.log Q * Real.log x) := by
  classical
  have hne_q : NeZero q := ⟨by omega⟩
  have hQ_ge1 : 1 ≤ Q := by
    by_contra hlt
    have h0 : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr (not_le.mp hlt)
    omega
  have hq_real_le : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (by linarith))
  have hlogq_le : Real.log (q : ℝ) ≤ Real.log Q := Real.log_le_log (Nat.cast_pos.mpr hq1) hq_real_le
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let D : ℕ := min ⌊Q⌋₊ ⌊Q_log⌋₊
  let S_src := (univ : Finset (DirichletCharacter ℂ q)).filter
    (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ Q_log)
  let S_dst := (q.divisors.filter (fun d ↦ 2 ≤ d ∧ d ≤ D)).sigma fun d ↦
    (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let Φ : DirichletCharacter ℂ q → Σ d : ℕ, DirichletCharacter ℂ d :=
    fun χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩
  let lift : (Σ d : ℕ, DirichletCharacter ℂ d) → DirichletCharacter ℂ q :=
    fun p ↦ if hd : p.1 ∣ q then DirichletCharacter.changeLevel hd p.2 else 1
  have hlift : Function.LeftInverse lift Φ := fun χ ↦ by
    simp only [lift, Φ, χ.conductor_dvd_level, ↓reduceDIte,
      DirichletCharacter.changeLevel_primitiveCharacter]
  have hmap_sub : S_src.image Φ ⊆ S_dst := by
    rintro p hp
    obtain ⟨χ, hχ_mem, rfl⟩ := mem_image.mp hp
    rcases (mem_filter.mp hχ_mem).2 with ⟨hd_gt1, hd_le_Ql⟩
    have hd_dvd : χ.conductor ∣ q := χ.conductor_dvd_level
    refine mem_sigma.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, Nat.succ_le_of_lt hd_gt1,
        le_min ((Nat.le_of_dvd hq1 hd_dvd).trans hqQ) (Nat.le_floor hd_le_Ql)⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  have hpt : ∀ χ ∈ S_src, ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖ ≤
      ‖Chebyshev.psiTwist χ.primitiveCharacter x‖ + 2 * Real.log Q * Real.log x := by
    intro χ _
    rw [SiegelWalfiszBound.sum_vonMangoldt_eq_psiTwist]
    have htri : ‖Chebyshev.psiTwist χ x‖ ≤ ‖Chebyshev.psiTwist χ.primitiveCharacter x‖ +
        ‖Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ.primitiveCharacter x‖ :=
      (congrArg norm (add_sub_cancel (Chebyshev.psiTwist χ.primitiveCharacter x)
        (Chebyshev.psiTwist χ x)).symm).trans_le (norm_add_le _ _)
    have hsub := Chebyshev.norm_psiTwist_sub_primitiveCharacter_le χ hx
    have hlog_step : 2 * Real.log (q : ℝ) * Real.log x ≤ 2 * Real.log Q * Real.log x := by gcongr
    exact htri.trans (add_le_add le_rfl (hsub.trans hlog_step))
  calc
    (∑ χ ∈ S_src, ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖)
      ≤ ∑ χ ∈ S_src,
          (‖Chebyshev.psiTwist χ.primitiveCharacter x‖ + 2 * Real.log Q * Real.log x) :=
        sum_le_sum hpt
    _ = ∑ p ∈ S_src.image Φ, (‖Chebyshev.psiTwist p.2 x‖ + 2 * Real.log Q * Real.log x) := by
        symm
        exact sum_image (f := fun p : Σ d : ℕ, DirichletCharacter ℂ d ↦
          ‖Chebyshev.psiTwist p.2 x‖ + 2 * Real.log Q * Real.log x)
          fun _ _ _ _ h ↦ hlift.injective h
    _ ≤ ∑ p ∈ S_dst, (‖Chebyshev.psiTwist p.2 x‖ + 2 * Real.log Q * Real.log x) := by
        refine sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ ?_
        have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
        positivity
    _ = ∑ d ∈ q.divisors.filter (fun d ↦ 2 ≤ d ∧ d ≤ D),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
            (‖Chebyshev.psiTwist χ x‖ + 2 * Real.log Q * Real.log x) := by rw [sum_sigma']

/-- **Master Conductor-Factorization Reindexing Bound** for `smallConductorErrorSum`. -/
theorem smallConductorErrorSum_le_sum_primitive {x Q : ℝ} (Q_log : ℝ) (hx : 2 ≤ x) (hQ : 1 ≤ Q) :
    smallConductorErrorSum x Q_log Q ≤
      12 * (Real.log Q + 1) *
        ∑ d ∈ Icc 2 (min ⌊Q⌋₊ ⌊Q_log⌋₊), (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
            (‖Chebyshev.psiTwist χ x‖ + 2 * Real.log Q * Real.log x) := by
  classical
  let M : ℕ := ⌊Q⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hQ
  let D : ℕ := min M ⌊Q_log⌋₊
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let g : ℕ → ℝ := fun d ↦
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
      (‖Chebyshev.psiTwist χ x‖ + 2 * Real.log Q * Real.log x)
  have hg_nn : ∀ d, 0 ≤ g d := fun _ ↦ sum_nonneg fun _ _ ↦ by positivity
  let LHS_set := (Icc 1 M).sigma fun q ↦ q.divisors.filter (fun d ↦ 2 ≤ d ∧ d ≤ D)
  let RHS_set := (Icc 2 D).sigma fun d ↦ Icc 1 (M / d)
  let φ_div : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p ↦ ⟨p.2, p.1 / p.2⟩
  have hmaps : ∀ p ∈ LHS_set, φ_div p ∈ RHS_set := by
    intro p hp
    rcases mem_sigma.mp hp with ⟨hqI, hd_mem⟩
    rcases mem_Icc.mp hqI with ⟨hq1, hqM⟩
    rcases mem_filter.mp hd_mem with ⟨hd_div, hd2, hdD⟩
    have hdvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors hd_div
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd2, hdD⟩, mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hq1 hdvd) (Nat.pos_of_mem_divisors hd_div),
        Nat.div_le_div_right hqM⟩⟩
  have hinj : Set.InjOn φ_div (LHS_set : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨q₁, d₁⟩ hp₁ ⟨q₂, d₂⟩ hp₂ heq
    have hd1 : d₁ ∣ q₁ := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp₁).2).1
    have hd2 : d₂ ∣ q₂ := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp₂).2).1
    have hd_eq : d₁ = d₂ := congrArg Sigma.fst heq
    subst hd_eq
    have hq_div : q₁ / d₁ = q₂ / d₁ := eq_of_heq (Sigma.ext_iff.mp heq).2
    have hq_eq : q₁ = q₂ := by rw [← Nat.mul_div_cancel' hd1, hq_div, Nat.mul_div_cancel' hd2]
    subst hq_eq
    rfl
  have hpt_eq : ∀ p ∈ LHS_set, (p.1.totient : ℝ)⁻¹ * g p.2 =
      (((φ_div p).1 * (φ_div p).2).totient : ℝ)⁻¹ * g (φ_div p).1 := by
    intro p hp
    dsimp only [φ_div]
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp).2).1)]
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log Q :=
    Real.log_le_log (Nat.cast_pos.mpr hM1) (Nat.floor_le (by linarith))
  have htot_sum_M : (∑ r ∈ Icc 1 M, (r.totient : ℝ)⁻¹) ≤ 12 * (Real.log Q + 1) :=
    (Nat.sum_Icc_inv_totient_le M).trans (by linarith)
  rw [smallConductorErrorSum_def]
  calc
    (∑ q ∈ Icc 1 M, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
            (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ Q_log),
          ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖)
      ≤ ∑ q ∈ Icc 1 M, (q.totient : ℝ)⁻¹ *
          ∑ d ∈ q.divisors.filter (fun d ↦ 2 ≤ d ∧ d ≤ D), g d := by
        refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_small_conductor_mod_le_divisors_primitive Q_log hx (mem_Icc.mp hq).1
          (mem_Icc.mp hq).2
    _ = ∑ r ∈ LHS_set.image φ_div, (((r.1 * r.2).totient : ℝ)⁻¹ * g r.1) := by
        simp_rw [mul_sum]
        rw [sum_sigma', sum_congr rfl hpt_eq, sum_image hinj]
    _ ≤ ∑ r ∈ RHS_set, (((r.1 * r.2).totient : ℝ)⁻¹ * g r.1) := by
        refine sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) fun r _ _ ↦
          mul_nonneg (by positivity) (hg_nn r.1)
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
        exact hmaps p hp
    _ = ∑ d ∈ Icc 2 D, ∑ r ∈ Icc 1 (M / d), (((d * r).totient : ℝ)⁻¹ * g d) := by rw [sum_sigma']
    _ ≤ ∑ d ∈ Icc 2 D, ((d.totient : ℝ)⁻¹ * g d) * (12 * (Real.log Q + 1)) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hd2 : 2 ≤ d := (mem_Icc.mp hd).1
        have hstep_r : ∀ r ∈ Icc 1 (M / d),
            ((d * r).totient : ℝ)⁻¹ * g d ≤ ((d.totient : ℝ)⁻¹ * g d) * (r.totient : ℝ)⁻¹ := by
          intro r hr
          have hd_tot : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
          have hr_tot : (0 : ℝ) < r.totient :=
            Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp hr).1)
          have hsup : (d.totient : ℝ) * r.totient ≤ (d * r).totient := by
            exact_mod_cast Nat.totient_super_multiplicative d r
          have hinv : ((d * r).totient : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ * (r.totient : ℝ)⁻¹ := by
            rw [← mul_inv]
            exact inv_anti₀ (mul_pos hd_tot hr_tot) hsup
          exact (mul_le_mul_of_nonneg_right hinv (hg_nn d)).trans_eq (by ring)
        calc
          (∑ r ∈ Icc 1 (M / d), ((d * r).totient : ℝ)⁻¹ * g d)
            ≤ ∑ r ∈ Icc 1 (M / d), ((d.totient : ℝ)⁻¹ * g d) * (r.totient : ℝ)⁻¹ :=
              sum_le_sum hstep_r
          _ = ((d.totient : ℝ)⁻¹ * g d) * ∑ r ∈ Icc 1 (M / d), (r.totient : ℝ)⁻¹ := by
              rw [← mul_sum]
          _ ≤ ((d.totient : ℝ)⁻¹ * g d) * ∑ r ∈ Icc 1 M, (r.totient : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self M d))
                  fun _ _ _ ↦ by positivity)
                (mul_nonneg (by positivity) (hg_nn d))
          _ ≤ ((d.totient : ℝ)⁻¹ * g d) * (12 * (Real.log Q + 1)) :=
              mul_le_mul_of_nonneg_left htot_sum_M (mul_nonneg (by positivity) (hg_nn d))
    _ = 12 * (Real.log Q + 1) * ∑ d ∈ Icc 2 D, (d.totient : ℝ)⁻¹ * g d := by
        rw [← sum_mul, mul_comm]

/-- **Polynomial-Profile Small-Conductor Transfer at `A₁ = A + A₀ + 2`**. -/
theorem exists_smallConductorErrorSum_le_of_bound {A A₀ : ℝ} (hA : 0 < A) (hA₀ : 0 ≤ A₀)
    (sw : SiegelWalfiszBound (A + A₀ + 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Q : ℝ}, 3 ≤ x → Q ≤ x →
      smallConductorErrorSum x ((Real.log x) ^ A₀) Q ≤ C * x / (Real.log x) ^ A := by
  obtain ⟨K, hK_pos, hK⟩ := exists_rpow_log_le_mul_self (A + A₀ + 3)
  have hsc_pos : 0 < sw.const := sw.const_pos
  let C : ℝ := 24 * sw.const + 48 * K
  have hC_pos : 0 < C := by
    dsimp only [C]
    linarith [hsc_pos, hK_pos]
  refine ⟨C, hC_pos, fun {x Q} hx hQx ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hlog_pos : 0 < Real.log x := by linarith
  by_cases hQ1 : Q < 1
  · rw [smallConductorErrorSum_of_lt_one_level hQ1]
    exact div_nonneg (mul_nonneg hC_pos.le (by linarith)) (by positivity)
  have hQ_ge1 : 1 ≤ Q := not_lt.mp hQ1
  let Q_log : ℝ := (Real.log x) ^ A₀
  have hQl_pos : 0 < Q_log := lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hlog1 hA₀)
  let D : ℕ := min ⌊Q⌋₊ ⌊Q_log⌋₊
  have hD_le : (D : ℝ) ≤ Q_log :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hQl_pos.le)
  have hlogQ_le : Real.log Q ≤ Real.log x := Real.log_le_log (by linarith) hQx
  have h12_le : 12 * (Real.log Q + 1) ≤ 24 * Real.log x :=
    twelve_mul_log_add_one_le hx hQ_ge1 hQx
  let B_pt : ℝ := sw.const * x / (Real.log x) ^ (A + A₀ + 2) + 2 * (Real.log x) ^ 2
  have hB_pt_nn : 0 ≤ B_pt :=
    add_nonneg (div_nonneg (mul_nonneg hsc_pos.le (by linarith)) (by positivity)) (by positivity)
  have hper_d : ∀ d ∈ Icc 2 D, (d.totient : ℝ)⁻¹ *
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
        (‖Chebyshev.psiTwist χ x‖ + 2 * Real.log Q * Real.log x)) ≤ B_pt := by
    intro d hd
    rcases mem_Icc.mp hd with ⟨hd2, hdD⟩
    have hne_d : NeZero d := ⟨by omega⟩
    have hd_tot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hd_le_A1 : (d : ℝ) ≤ (Real.log x) ^ (A + A₀ + 2) :=
      ((Nat.cast_le.mpr hdD).trans hD_le).trans
        (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith))
    let prim_d := (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
    have hcard_prim : (prim_d.card : ℝ) ≤ d.totient := by
      have h1 := card_filter_le (univ : Finset (DirichletCharacter ℂ d))
        DirichletCharacter.IsPrimitive
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d] at h1
      exact_mod_cast h1
    have hchi : ∀ χ ∈ prim_d,
        ‖Chebyshev.psiTwist χ x‖ + 2 * Real.log Q * Real.log x ≤ B_pt := by
      intro χ hχ
      have hprim : χ.IsPrimitive := (mem_filter.mp hχ).2
      have hχ_ne1 : χ ≠ 1 := by
        intro h1
        have hc1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
        have hc_d := (DirichletCharacter.isPrimitive_def χ).mp hprim
        omega
      have hnn : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
      have h2 : 2 * Real.log Q * Real.log x ≤ 2 * (Real.log x) ^ 2 := by
        calc
          2 * Real.log Q * Real.log x ≤ 2 * Real.log x * Real.log x := by gcongr
          _ = 2 * (Real.log x) ^ 2 := by ring
      exact add_le_add (sw.norm_psiTwist_le hx d hd_le_A1 χ hχ_ne1) h2
    have hsum_chi := sum_le_card_nsmul prim_d _ B_pt hchi
    rw [nsmul_eq_mul] at hsum_chi
    calc
      (d.totient : ℝ)⁻¹ * ∑ χ ∈ prim_d, (‖Chebyshev.psiTwist χ x‖ + 2 * Real.log Q * Real.log x)
        ≤ (d.totient : ℝ)⁻¹ * ((d.totient : ℝ) * B_pt) :=
          mul_le_mul_of_nonneg_left
            (hsum_chi.trans (mul_le_mul_of_nonneg_right hcard_prim hB_pt_nn)) (by positivity)
      _ = B_pt := inv_mul_cancel_left₀ hd_tot_pos.ne' B_pt
  have hcard_D : ((Icc 2 D).card : ℝ) ≤ Q_log := by
    have h1 : (Icc 2 D).card ≤ D := by
      rw [Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr h1).trans hD_le
  have hsum_D : (∑ d ∈ Icc 2 D, (d.totient : ℝ)⁻¹ *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
        (‖Chebyshev.psiTwist χ x‖ + 2 * Real.log Q * Real.log x)) ≤ Q_log * B_pt := by
    have hns := sum_le_card_nsmul (Icc 2 D) _ B_pt hper_d
    rw [nsmul_eq_mul] at hns
    exact hns.trans (mul_le_mul_of_nonneg_right hcard_D hB_pt_nn)
  have hmaster := smallConductorErrorSum_le_sum_primitive Q_log (by linarith : 2 ≤ x) hQ_ge1
  have hprod_le : smallConductorErrorSum x Q_log Q ≤ (24 * Real.log x) * (Q_log * B_pt) := by
    refine hmaster.trans (mul_le_mul h12_le hsum_D ?_ (by positivity))
    exact sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by
      have : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
      positivity)
  have hterm1 : 24 * Real.log x * Q_log * (sw.const * x / (Real.log x) ^ (A + A₀ + 2)) ≤
      24 * sw.const * x / (Real.log x) ^ A := by
    have hexp_eq : (Real.log x) ^ (A + A₀ + 2) = (Real.log x) ^ (A + 1) * Q_log * Real.log x := by
      dsimp only [Q_log]
      rw [show A + A₀ + 2 = (A + 1) + A₀ + 1 by ring, Real.rpow_add hlog_pos,
        Real.rpow_add hlog_pos, Real.rpow_one]
    have hsimp : 24 * Real.log x * Q_log * (sw.const * x / (Real.log x) ^ (A + A₀ + 2)) =
        24 * sw.const * x / (Real.log x) ^ (A + 1) := by
      rw [hexp_eq]
      field_simp [hlog_pos.ne', hQl_pos.ne']
    rw [hsimp]
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hsc_pos.le) (by linarith))
      (Real.rpow_pos_of_pos hlog_pos A)
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith : A ≤ A + 1))
  have hterm2 : 24 * Real.log x * Q_log * (2 * (Real.log x) ^ 2) ≤
      48 * K * x / (Real.log x) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    have hexp_eq :
        Real.log x * Q_log * (Real.log x) ^ 2 * (Real.log x) ^ A = (Real.log x) ^ (A + A₀ + 3) := by
      dsimp only [Q_log]
      rw [show A + A₀ + 3 = 1 + A₀ + 2 + A by ring, Real.rpow_add hlog_pos,
        Real.rpow_add hlog_pos, Real.rpow_add hlog_pos, Real.rpow_one, Real.rpow_two]
    calc
      24 * Real.log x * Q_log * (2 * (Real.log x) ^ 2) * (Real.log x) ^ A
        = 48 * (Real.log x * Q_log * (Real.log x) ^ 2 * (Real.log x) ^ A) := by ring
      _ = 48 * (Real.log x) ^ (A + A₀ + 3) := by rw [hexp_eq]
      _ ≤ 48 * (K * x) := mul_le_mul_of_nonneg_left (hK x hx) (by norm_num)
      _ = 48 * K * x := by ring
  calc
    smallConductorErrorSum x Q_log Q
      ≤ (24 * Real.log x) * (Q_log * B_pt) := hprod_le
    _ = 24 * Real.log x * Q_log * (sw.const * x / (Real.log x) ^ (A + A₀ + 2)) +
          24 * Real.log x * Q_log * (2 * (Real.log x) ^ 2) := by
        dsimp only [B_pt]
        ring
    _ ≤ 24 * sw.const * x / (Real.log x) ^ A + 48 * K * x / (Real.log x) ^ A :=
        add_le_add hterm1 hterm2
    _ = C * x / (Real.log x) ^ A := by
        dsimp only [C]
        ring

/-- **Unconditional Small-Conductor Bombieri–Vinogradov Bound** for arbitrary `A, A₀ > 0`. -/
theorem exists_smallConductorErrorSum_rpow_le {A A₀ : ℝ} (hA : 0 < A) (hA₀ : 0 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Q : ℝ}, 3 ≤ x → Q ≤ x →
      smallConductorErrorSum x ((Real.log x) ^ A₀) Q ≤ C * x / (Real.log x) ^ A :=
  exists_smallConductorErrorSum_le_of_bound hA hA₀.le (classicalSiegelWalfiszBound (A + A₀ + 2))

/-- **Canonical Vaughan–Davenport Small-Conductor Cutoff Bound** at `A₀ = 2 * A + B₀ + 4`. -/
theorem exists_smallConductorErrorSum_cutoff_le {A B₀ : ℝ} (hA : 0 < A) (hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Q : ℝ}, 3 ≤ x → Q ≤ x →
      smallConductorErrorSum x ((Real.log x) ^ (2 * A + B₀ + 4)) Q ≤ C * x / (Real.log x) ^ A :=
  exists_smallConductorErrorSum_rpow_le hA (by linarith : 0 < 2 * A + B₀ + 4)

/-! ### Section 3: Equivalence of Progression Main Terms and Prime-Power Stripping -/

/-- Progression Chebyshev function `ψ(x; q, a) = ∑_{1 ≤ n ≤ ⌊x⌋₊, n ≡ a (mod q)} Λ(n)`. -/
noncomputable def psiProg (x : ℝ) (q : ℕ) (a : ℤ) : ℝ := Chebyshev.psiIntMod x q a

/-- Explicit summation formula for `psiProg`. -/
theorem psiProg_def (x : ℝ) (q : ℕ) (a : ℤ) :
    psiProg x q a =
      ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), vonMangoldt n :=
  Chebyshev.psiIntMod_def x q a

/-- Identification of `psiProg` with `Chebyshev.psiIntMod`. -/
theorem psiProg_eq_psiIntMod (x : ℝ) (q : ℕ) (a : ℤ) :
    psiProg x q a = Chebyshev.psiIntMod x q a := rfl

/-- For `x < 2`, `psiProg x q a = 0`. -/
@[simp] theorem psiProg_of_lt_two {x : ℝ} (hx : x < 2) (q : ℕ) (a : ℤ) : psiProg x q a = 0 := by
  rw [psiProg_def]
  have hfl := floor_le_one_of_lt_two hx
  refine sum_eq_zero fun n hn ↦ ?_
  have hnI := mem_Ioc.mp (mem_filter.mp hn).1
  rw [show n = 1 by omega, vonMangoldt_apply_one]

/-- Nonnegativity of `psiProg`. -/
theorem psiProg_nonneg (x : ℝ) (q : ℕ) (a : ℤ) : 0 ≤ psiProg x q a := by
  rw [psiProg_def]
  exact sum_nonneg fun _ _ ↦ vonMangoldt_nonneg

/-- Progression prime-logarithm Chebyshev function `ϑ(x; q, a)`. -/
noncomputable def thetaProg (x : ℝ) (q : ℕ) (a : ℤ) : ℝ := Chebyshev.thetaIntMod x q a

/-- Explicit summation formula for `thetaProg`. -/
theorem thetaProg_def (x : ℝ) (q : ℕ) (a : ℤ) :
    thetaProg x q a =
      ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]), Real.log p :=
  Chebyshev.thetaIntMod_def x q a

/-- Identification of `thetaProg` with `Chebyshev.thetaIntMod`. -/
theorem thetaProg_eq_thetaIntMod (x : ℝ) (q : ℕ) (a : ℤ) :
    thetaProg x q a = Chebyshev.thetaIntMod x q a := rfl

/-- For `x < 2`, `thetaProg x q a = 0`. -/
@[simp] theorem thetaProg_of_lt_two {x : ℝ} (hx : x < 2) (q : ℕ) (a : ℤ) : thetaProg x q a = 0 := by
  rw [thetaProg_def]
  have hfl := floor_le_one_of_lt_two hx
  refine sum_eq_zero fun p hp ↦ ?_
  rcases mem_filter.mp hp with ⟨hpI, hpr, _⟩
  have hp_le1 : p ≤ 1 := (mem_Ioc.mp hpI).2.trans hfl
  have hp2 : 2 ≤ p := hpr.two_le
  omega

/-- Nonnegativity of `thetaProg`. -/
theorem thetaProg_nonneg (x : ℝ) (q : ℕ) (a : ℤ) : 0 ≤ thetaProg x q a := by
  rw [thetaProg_def]
  exact sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p

/-- Real-valued progression prime-counting function `π(x; q, a)`. -/
noncomputable def piProg (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  ((((Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])).card : ℕ) : ℝ)

/-- Definitional formula for `piProg`. -/
theorem piProg_def (x : ℝ) (q : ℕ) (a : ℤ) :
    piProg x q a =
      ((((Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])).card : ℕ) : ℝ) := rfl

/-- For `x < 2`, `piProg x q a = 0`. -/
@[simp] theorem piProg_of_lt_two {x : ℝ} (hx : x < 2) (q : ℕ) (a : ℤ) : piProg x q a = 0 := by
  rw [piProg_def]
  have hfl := floor_le_one_of_lt_two hx
  have hemp : (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]) = ∅ := by
    refine filter_eq_empty_iff.mpr fun p hpI hpr ↦ ?_
    have hp_le1 : p ≤ 1 := (mem_Ioc.mp hpI).2.trans hfl
    have hp2 : 2 ≤ p := hpr.1.two_le
    omega
  simp [hemp]

/-- Nonnegativity of `piProg`. -/
theorem piProg_nonneg (x : ℝ) (q : ℕ) (a : ℤ) : 0 ≤ piProg x q a := by
  rw [piProg_def]
  exact Nat.cast_nonneg _

/-- Maximum coprime progression error for `psiProg` relative to `x / φ(q)`. -/
noncomputable def maxPsiLinearError (x : ℝ) (q : ℕ) : ℝ :=
  ((((range q).filter (·.Coprime q)).sup
    fun a : ℕ ↦ Real.toNNReal |psiProg x q a - x / q.totient| : NNReal) : ℝ)

/-- Definitional formula for `maxPsiLinearError`. -/
theorem maxPsiLinearError_def (x : ℝ) (q : ℕ) :
    maxPsiLinearError x q =
      ((((range q).filter (·.Coprime q)).sup
        fun a : ℕ ↦ Real.toNNReal |psiProg x q a - x / q.totient| : NNReal) : ℝ) := rfl

/-- At modulus `q = 0`, `maxPsiLinearError` vanishes. -/
@[simp] theorem maxPsiLinearError_zero_right (x : ℝ) : maxPsiLinearError x 0 = 0 := by
  simp [maxPsiLinearError_def]

/-- Nonnegativity of `maxPsiLinearError`. -/
@[simp] theorem maxPsiLinearError_nonneg (x : ℝ) (q : ℕ) : 0 ≤ maxPsiLinearError x q :=
  NNReal.coe_nonneg _

/-- Pointwise coprime progression bound against `maxPsiLinearError`. -/
theorem abs_psiProg_sub_le_maxPsiLinearError (x : ℝ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) : |psiProg x q a - x / q.totient| ≤ maxPsiLinearError x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := Chebyshev.exists_mem_range_coprime_modEq hq hc
  rw [psiProg_eq_psiIntMod, ← Chebyshev.psiIntMod_congr x q hr_mod, maxPsiLinearError_def]
  have hcoe := NNReal.coe_le_coe.mpr (le_sup
    (f := fun b : ℕ ↦ Real.toNNReal |psiProg x q b - x / q.totient|) hr_mem)
  rw [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe
  simpa [psiProg_eq_psiIntMod] using hcoe

/-- Upper-bound criterion for `maxPsiLinearError`. -/
theorem maxPsiLinearError_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (range q).filter (·.Coprime q), |psiProg x q a - x / q.totient| ≤ B) :
    maxPsiLinearError x q ≤ B := by
  rw [maxPsiLinearError_def, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  exact Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal (h a ha)

/-- Maximum coprime progression error for `thetaProg` relative to `x / φ(q)`. -/
noncomputable def maxThetaLinearError (x : ℝ) (q : ℕ) : ℝ :=
  ((((range q).filter (·.Coprime q)).sup
    fun a : ℕ ↦ Real.toNNReal |thetaProg x q a - x / q.totient| : NNReal) : ℝ)

/-- Definitional formula for `maxThetaLinearError`. -/
theorem maxThetaLinearError_def (x : ℝ) (q : ℕ) :
    maxThetaLinearError x q =
      ((((range q).filter (·.Coprime q)).sup
        fun a : ℕ ↦ Real.toNNReal |thetaProg x q a - x / q.totient| : NNReal) : ℝ) := rfl

/-- At modulus `q = 0`, `maxThetaLinearError` vanishes. -/
@[simp] theorem maxThetaLinearError_zero_right (x : ℝ) : maxThetaLinearError x 0 = 0 := by
  simp [maxThetaLinearError_def]

/-- Nonnegativity of `maxThetaLinearError`. -/
@[simp] theorem maxThetaLinearError_nonneg (x : ℝ) (q : ℕ) : 0 ≤ maxThetaLinearError x q :=
  NNReal.coe_nonneg _

/-- Pointwise coprime progression bound against `maxThetaLinearError`. -/
theorem abs_thetaProg_sub_le_maxThetaLinearError (x : ℝ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) : |thetaProg x q a - x / q.totient| ≤ maxThetaLinearError x q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := Chebyshev.exists_mem_range_coprime_modEq hq hc
  rw [thetaProg_eq_thetaIntMod, ← Chebyshev.thetaIntMod_congr x q hr_mod, maxThetaLinearError_def]
  have hcoe := NNReal.coe_le_coe.mpr (le_sup
    (f := fun b : ℕ ↦ Real.toNNReal |thetaProg x q b - x / q.totient|) hr_mem)
  rw [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe
  simpa [thetaProg_eq_thetaIntMod] using hcoe

/-- Upper-bound criterion for `maxThetaLinearError`. -/
theorem maxThetaLinearError_le {x B : ℝ} (hB : 0 ≤ B) {q : ℕ}
    (h : ∀ a ∈ (range q).filter (·.Coprime q), |thetaProg x q a - x / q.totient| ≤ B) :
    maxThetaLinearError x q ≤ B := by
  rw [maxThetaLinearError_def, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  exact Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal (h a ha)

/-- **Per-Modulus Main-Term Replacement Bound** between `ψ(x)/φ(q)` and `x/φ(q)`. -/
theorem abs_maxPsiLinearError_sub_maxPsiModError_le (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    |maxPsiLinearError x q - Chebyshev.maxPsiModError x q| ≤
      |Chebyshev.psi x - x| / q.totient := by
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hshift_nn : 0 ≤ |Chebyshev.psi x - x| / q.totient := div_nonneg (abs_nonneg _) htot_pos.le
  have h1 : maxPsiLinearError x q ≤
      Chebyshev.maxPsiModError x q + |Chebyshev.psi x - x| / q.totient := by
    refine maxPsiLinearError_le (add_nonneg (Chebyshev.maxPsiModError_nonneg x q) hshift_nn)
      fun a ha ↦ ?_
    have hcopZ : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr (mem_filter.mp ha).2
    have hmod_le := Chebyshev.abs_psiIntMod_sub_le_maxPsiModError x hq hcopZ
    have htri : |psiProg x q a - x / q.totient| ≤
        |Chebyshev.psiIntMod x q a - Chebyshev.psi x / q.totient| +
          |(Chebyshev.psi x - x) / q.totient| := by
      rw [psiProg_eq_psiIntMod]
      simpa [sub_div, sub_add_sub_cancel] using
        abs_add_le (Chebyshev.psiIntMod x q a - Chebyshev.psi x / q.totient)
          ((Chebyshev.psi x - x) / q.totient)
    rw [abs_div, abs_of_pos htot_pos] at htri
    exact htri.trans (add_le_add hmod_le le_rfl)
  have h2 : Chebyshev.maxPsiModError x q ≤
      maxPsiLinearError x q + |Chebyshev.psi x - x| / q.totient := by
    refine Chebyshev.maxPsiModError_le (add_nonneg (maxPsiLinearError_nonneg x q) hshift_nn)
      fun a ha ↦ ?_
    have hcopZ : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr (mem_filter.mp ha).2
    have hlin_le := abs_psiProg_sub_le_maxPsiLinearError x hq hcopZ
    have htri : |Chebyshev.psiIntMod x q a - Chebyshev.psi x / q.totient| ≤
        |psiProg x q a - x / q.totient| + |(x - Chebyshev.psi x) / q.totient| := by
      rw [psiProg_eq_psiIntMod]
      simpa [sub_div, sub_add_sub_cancel] using
        abs_add_le (Chebyshev.psiIntMod x q a - x / q.totient) ((x - Chebyshev.psi x) / q.totient)
    rw [abs_div, abs_of_pos htot_pos, abs_sub_comm x (Chebyshev.psi x)] at htri
    exact htri.trans (add_le_add hlin_le le_rfl)
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Average Main-Term Replacement Inequality** across `1 ≤ q ≤ ⌊Q⌋₊`. -/
theorem abs_sum_maxPsiLinearError_sub_maxPsiModError_le (x Q : ℝ) :
    |(∑ q ∈ Icc 1 ⌊Q⌋₊, maxPsiLinearError x q) -
        (∑ q ∈ Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModError x q)| ≤
      |Chebyshev.psi x - x| * ∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq ↦ ?_)
  simpa [div_eq_mul_inv] using abs_maxPsiLinearError_sub_maxPsiModError_le x (mem_Icc.mp hq).1

/-- **Unconditional Polylogarithmic Equivalence of `ψ(x)/φ(q)` and `x/φ(q)`** across `1 ≤ q ≤ Q`. -/
theorem exists_abs_sum_maxPsiLinearError_sub_le (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Q : ℝ}, 3 ≤ x → Q ≤ x →
      |(∑ q ∈ Icc 1 ⌊Q⌋₊, maxPsiLinearError x q) -
          (∑ q ∈ Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModError x q)| ≤
        |Chebyshev.psi x - x| * (∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) ∧
      |Chebyshev.psi x - x| * (∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC₁_pos, hPNT⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error (A + 1)
  refine ⟨24 * C₁, by positivity, fun {x Q} hx hQx ↦ ⟨?_, ?_⟩⟩
  · exact abs_sum_maxPsiLinearError_sub_maxPsiModError_le x Q
  · have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hx)
    by_cases hQ1 : Q < 1
    · rw [Nat.floor_eq_zero.mpr hQ1]
      simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, mul_zero]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    · have hQ_ge1 : 1 ≤ Q := not_lt.mp hQ1
      have hlogM_le : Real.log (⌊Q⌋₊ : ℝ) ≤ Real.log Q :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hQ_ge1)) (Nat.floor_le (by linarith))
      have htot_le : (∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹) ≤ 24 * Real.log x :=
        ((Nat.sum_Icc_inv_totient_le ⌊Q⌋₊).trans (by linarith)).trans
          (twelve_mul_log_add_one_le hx hQ_ge1 hQx)
      calc
        |Chebyshev.psi x - x| * (∑ q ∈ Icc 1 ⌊Q⌋₊, (q.totient : ℝ)⁻¹)
          ≤ (C₁ * x / (Real.log x) ^ (A + 1)) * (24 * Real.log x) :=
            mul_le_mul (hPNT x hx) htot_le (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 24 * C₁ * x / (Real.log x) ^ A := by
            rw [Real.rpow_add hlog_pos, Real.rpow_one]
            field_simp [hlog_pos.ne']

/-- **Prime-Power Stripping Chain**: `0 ≤ ψ(x;q,a) - ϑ(x;q,a) ≤ ψ(x) - ϑ(x) ≤ 2 √x log x`. -/
theorem psiProg_sub_thetaProg_bounds {x : ℝ} (hx : 2 ≤ x) (q : ℕ) (a : ℤ) :
    0 ≤ psiProg x q a - thetaProg x q a ∧
      psiProg x q a - thetaProg x q a ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x * Real.log x := by
  refine ⟨?_, ?_, Chebyshev.psi_sub_theta_le (by linarith)⟩
  · rw [psiProg_eq_psiIntMod, thetaProg_eq_thetaIntMod, sub_nonneg]
    exact Chebyshev.thetaIntMod_le_psiIntMod x q a
  · rw [psiProg_eq_psiIntMod, thetaProg_eq_thetaIntMod]
    exact Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta x q a

/-- Per-modulus prime-power stripping bound for `maxThetaLinearError`. -/
theorem maxThetaLinearError_le_maxPsiLinearError_add {x : ℝ} (hx : 2 ≤ x) (q : ℕ) :
    maxThetaLinearError x q ≤ maxPsiLinearError x q + 2 * Real.sqrt x * Real.log x := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  refine maxThetaLinearError_le (add_nonneg (maxPsiLinearError_nonneg x q) (by positivity))
    fun a ha ↦ ?_
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by
    have := mem_range.mp (mem_filter.mp ha).1
    omega)
  have hcopZ : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr (mem_filter.mp ha).2
  have hpsi_le := abs_psiProg_sub_le_maxPsiLinearError x hq1 hcopZ
  rcases psiProg_sub_thetaProg_bounds hx q a with ⟨hdiff_nn, hdiff_le, h2sqrt⟩
  have hstrip : |psiProg x q a - thetaProg x q a| ≤ 2 * Real.sqrt x * Real.log x := by
    rw [abs_of_nonneg hdiff_nn]
    exact hdiff_le.trans h2sqrt
  have htri : |thetaProg x q a - x / q.totient| ≤
      |psiProg x q a - x / q.totient| + |psiProg x q a - thetaProg x q a| := by
    rw [show thetaProg x q a - x / q.totient =
      (psiProg x q a - x / q.totient) - (psiProg x q a - thetaProg x q a) by ring]
    exact abs_sub _ _
  exact htri.trans (add_le_add hpsi_le hstrip)

private lemma floor_mul_sqrt_mul_log_le {A x Q : ℝ} (hx : 3 ≤ x) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ Real.sqrt x / (Real.log x) ^ (A + 2)) :
    (⌊Q⌋₊ : ℝ) * (Real.sqrt x * Real.log x) ≤ x / (Real.log x) ^ A := by
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := by linarith
  calc
    (⌊Q⌋₊ : ℝ) * (Real.sqrt x * Real.log x)
      ≤ (Real.sqrt x / (Real.log x) ^ (A + 2)) * (Real.sqrt x * Real.log x) :=
        mul_le_mul_of_nonneg_right ((Nat.floor_le hQ0).trans hQ) (by positivity)
    _ = x / (Real.log x) ^ (A + 1) := by
        rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add hlog_pos, Real.rpow_one,
          div_mul_eq_mul_div, ← mul_assoc (Real.sqrt x) (Real.sqrt x) (Real.log x),
          Real.mul_self_sqrt hx_pos.le]
        field_simp [hlog_pos.ne']
    _ ≤ x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hlog_pos A)
          (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith))

/-- **Average Bombieri–Vinogradov Transfer `ψ → ϑ`** (Chebyshev main terms). -/
theorem sum_maxThetaModError_le_of_sum_maxPsiModError_le {A C x Q : ℝ} (hx : 3 ≤ x)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.sqrt x / (Real.log x) ^ (A + 2))
    (hpsi : (∑ q ∈ Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModError x q) ≤ C * x / (Real.log x) ^ A) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, Chebyshev.maxThetaModError x q) ≤ (C + 4) * x / (Real.log x) ^ A := by
  have htail := floor_mul_sqrt_mul_log_le hx hQ0 hQ
  calc
    (∑ q ∈ Icc 1 ⌊Q⌋₊, Chebyshev.maxThetaModError x q)
      ≤ ∑ q ∈ Icc 1 ⌊Q⌋₊, (Chebyshev.maxPsiModError x q + 4 * Real.sqrt x * Real.log x) :=
        sum_le_sum fun q hq ↦
          Chebyshev.maxThetaModError_le_maxPsiModError_add (by linarith) (mem_Icc.mp hq).1
    _ = (∑ q ∈ Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModError x q) +
          4 * ((⌊Q⌋₊ : ℝ) * (Real.sqrt x * Real.log x)) := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
        ring
    _ ≤ C * x / (Real.log x) ^ A + 4 * (x / (Real.log x) ^ A) :=
        add_le_add hpsi (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ = (C + 4) * x / (Real.log x) ^ A := by ring

/-- **Average Bombieri–Vinogradov Transfer `ψ → ϑ`** (linear main term `x / φ(q)`). -/
theorem sum_maxThetaLinearError_le_of_sum_maxPsiLinearError_le {A C x Q : ℝ} (hx : 3 ≤ x)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.sqrt x / (Real.log x) ^ (A + 2))
    (hpsi : (∑ q ∈ Icc 1 ⌊Q⌋₊, maxPsiLinearError x q) ≤ C * x / (Real.log x) ^ A) :
    (∑ q ∈ Icc 1 ⌊Q⌋₊, maxThetaLinearError x q) ≤ (C + 2) * x / (Real.log x) ^ A := by
  have htail := floor_mul_sqrt_mul_log_le hx hQ0 hQ
  calc
    (∑ q ∈ Icc 1 ⌊Q⌋₊, maxThetaLinearError x q)
      ≤ ∑ q ∈ Icc 1 ⌊Q⌋₊, (maxPsiLinearError x q + 2 * Real.sqrt x * Real.log x) :=
        sum_le_sum fun q _ ↦ maxThetaLinearError_le_maxPsiLinearError_add (by linarith) q
    _ = (∑ q ∈ Icc 1 ⌊Q⌋₊, maxPsiLinearError x q) +
          2 * ((⌊Q⌋₊ : ℝ) * (Real.sqrt x * Real.log x)) := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
        ring
    _ ≤ C * x / (Real.log x) ^ A + 2 * (x / (Real.log x) ^ A) :=
        add_le_add hpsi (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ = (C + 2) * x / (Real.log x) ^ A := by ring

/-- **Discrete Abel Summation Identity** expressing `piProg N q a` from `thetaProg k q a`. -/
theorem piProg_natCast_eq_thetaProg_div_log_add_sum {N : ℕ} (hN : 2 ≤ N) (q : ℕ) (a : ℤ) :
    piProg (N : ℝ) q a = thetaProg (N : ℝ) q a / Real.log N +
      ∑ k ∈ Icc 2 (N - 1),
        thetaProg (k : ℝ) q a * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [show Icc 2 (2 - 1) = ∅ by decide, sum_empty, add_zero, piProg_def, thetaProg_def,
      Nat.cast_ofNat, Nat.floor_ofNat, show Ioc 0 2 = {1, 2} by decide]
    by_cases hmod : (2 : ℤ) ≡ a [ZMOD q]
    · have hfilt : ({1, 2} : Finset ℕ).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]) =
          {2} := by
        ext p
        simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h12, hp, _⟩ ↦ h12.resolve_left fun h1 ↦ Nat.not_prime_one (h1 ▸ hp),
          fun hp2 ↦ by
            subst hp2
            exact ⟨Or.inr rfl, Nat.prime_two, hmod⟩⟩
      rw [hfilt, card_singleton, Nat.cast_one, sum_singleton, Nat.cast_ofNat, div_self hlog2_ne]
    · have hfilt : ({1, 2} : Finset ℕ).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]) =
          ∅ := filter_eq_empty_iff.mpr fun p hpI hpr ↦ by
        rcases mem_insert.mp hpI with rfl | hp2
        · exact Nat.not_prime_one hpr.1
        · rw [mem_singleton.mp hp2, Nat.cast_ofNat] at hpr
          exact hmod hpr.2
      rw [hfilt, card_empty, Nat.cast_zero, sum_empty, zero_div]
  | succ m hm ih =>
    have hlog_m1_ne : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))).ne'
    have hIoc_succ : Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega
    have hnot_mem : m + 1 ∉ Ioc 0 m := by
      simp only [mem_Ioc]
      omega
    have hstep_pi_theta : piProg ((m + 1 : ℕ) : ℝ) q a - piProg (m : ℝ) q a =
        (thetaProg ((m + 1 : ℕ) : ℝ) q a - thetaProg (m : ℝ) q a) /
          Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [piProg_def, piProg_def, thetaProg_def, thetaProg_def, Nat.floor_natCast,
        Nat.floor_natCast, hIoc_succ, filter_insert]
      split_ifs with hcond
      · have hnot_f : m + 1 ∉ (Ioc 0 m).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]) :=
          fun h ↦ hnot_mem (mem_filter.mp h).1
        rw [card_insert_of_notMem hnot_f, sum_insert hnot_f, Nat.cast_add,
          Nat.cast_one, add_sub_cancel_left, add_sub_cancel_right, div_self hlog_m1_ne]
      · rw [sub_self, sub_self, zero_div]
    have hsum_succ :
        (∑ k ∈ Icc 2 m, thetaProg (k : ℝ) q a * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ))) =
        (∑ k ∈ Icc 2 (m - 1),
          thetaProg (k : ℝ) q a * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
          thetaProg (m : ℝ) q a * (1 / Real.log m - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq]
      rw [sum_Icc_succ_top (by omega)]
      simp only [← hm_eq]
    have hpi_eq : piProg ((m + 1 : ℕ) : ℝ) q a = piProg (m : ℝ) q a +
        (thetaProg ((m + 1 : ℕ) : ℝ) q a - thetaProg (m : ℝ) q a) /
          Real.log ((m + 1 : ℕ) : ℝ) := by linarith [hstep_pi_theta]
    rw [Nat.add_sub_cancel, hsum_succ, hpi_eq, ih]
    ring

/-- Elementary comparison `thetaProg x q a ≤ piProg x q a * log x` for all `x ≥ 1`. -/
theorem thetaProg_le_piProg_mul_log {x : ℝ} (hx : 1 ≤ x) (q : ℕ) (a : ℤ) :
    thetaProg x q a ≤ piProg x q a * Real.log x := by
  rw [thetaProg_def, piProg_def]
  calc
    (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]), Real.log p)
      ≤ ∑ _p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q]), Real.log x := by
        refine sum_le_sum fun p hp ↦ ?_
        rcases mem_filter.mp hp with ⟨hpI, hpr, _⟩
        exact Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
          ((Nat.cast_le.mpr (mem_Ioc.mp hpI).2).trans (Nat.floor_le (by linarith)))
    _ = ((((Ioc 0 ⌊x⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])).card : ℕ) : ℝ) * Real.log x := by
        simp [sum_const, nsmul_eq_mul]

/-! ### Section 4: Small-Parameter Evaluations, Non-Vacuity Witnesses, and Sharpness -/

/-- Exact evaluation `psiProg 6 6 5 = Real.log 5`. -/
theorem psiProg_six_six_five : psiProg 6 6 5 = Real.log 5 := by
  rw [psiProg_def, show ⌊(6 : ℝ)⌋₊ = 6 by norm_num,
    show (Ioc 0 6).filter (fun n : ℕ ↦ (n : ℤ) ≡ 5 [ZMOD ((6 : ℕ) : ℤ)]) = {5} by decide,
    sum_singleton, vonMangoldt_apply_prime (by decide)]
  norm_num

/-- Exact evaluation `thetaProg 6 6 5 = Real.log 5`. -/
theorem thetaProg_six_six_five : thetaProg 6 6 5 = Real.log 5 := by
  rw [thetaProg_def, show ⌊(6 : ℝ)⌋₊ = 6 by norm_num,
    show (Ioc 0 6).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 5 [ZMOD ((6 : ℕ) : ℤ)]) = {5} by decide,
    sum_singleton]
  norm_num

/-- Exact evaluation `piProg 6 6 5 = 1`. -/
theorem piProg_six_six_five : piProg 6 6 5 = 1 := by
  rw [piProg_def, show ⌊(6 : ℝ)⌋₊ = 6 by norm_num,
    show (Ioc 0 6).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 5 [ZMOD ((6 : ℕ) : ℤ)]) = {5} by decide,
    card_singleton, Nat.cast_one]

/-- Strict prime-power excess witness `psiProg 9 4 1 - thetaProg 9 4 1 = Real.log 3 > 0`. -/
theorem psiProg_nine_four_one_sub_thetaProg :
    psiProg 9 4 1 - thetaProg 9 4 1 = Real.log 3 ∧ 0 < psiProg 9 4 1 - thetaProg 9 4 1 := by
  have heq : psiProg 9 4 1 - thetaProg 9 4 1 = Real.log 3 := by
    rw [psiProg_def, thetaProg_def, show ⌊(9 : ℝ)⌋₊ = 9 by norm_num,
      show (Ioc 0 9).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD ((4 : ℕ) : ℤ)]) = {1, 5, 9} by decide,
      show (Ioc 0 9).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD ((4 : ℕ) : ℤ)]) = {5} by
        decide]
    have hΛ9 : vonMangoldt 9 = Real.log 3 := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, vonMangoldt_apply_pow two_ne_zero,
        vonMangoldt_apply_prime Nat.prime_three]
      norm_num
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, sum_singleton,
      vonMangoldt_apply_one, vonMangoldt_apply_prime (by decide), hΛ9]
    norm_num
  exact ⟨heq, heq.symm ▸ Real.log_pos (by norm_num)⟩

/-- The unique primitive (quadratic) complex Dirichlet character modulo `3`. -/
noncomputable def quadCharModThree : DirichletCharacter ℂ 3 :=
  Classical.choose DirichletCharacter.exists_isPrimitive_mod_three

/-- Definitional specification of `quadCharModThree`. -/
theorem quadCharModThree_def :
    quadCharModThree = Classical.choose DirichletCharacter.exists_isPrimitive_mod_three := rfl

/-- `quadCharModThree` is primitive modulo `3`. -/
theorem quadCharModThree_isPrimitive : quadCharModThree.IsPrimitive :=
  Classical.choose_spec DirichletCharacter.exists_isPrimitive_mod_three

/-- Evaluation `quadCharModThree 0 = 0`. -/
@[simp] theorem quadCharModThree_zero : quadCharModThree 0 = 0 :=
  DirichletCharacter.map_zero' quadCharModThree (by decide)

/-- Evaluation `quadCharModThree 1 = 1`. -/
@[simp] theorem quadCharModThree_one : quadCharModThree 1 = 1 := map_one quadCharModThree

/-- Evaluation `quadCharModThree 2 = -1`. -/
@[simp] theorem quadCharModThree_two : quadCharModThree 2 = -1 := by
  have hcond : quadCharModThree.conductor = 3 :=
    (DirichletCharacter.isPrimitive_def quadCharModThree).mp quadCharModThree_isPrimitive
  have hne1 : quadCharModThree ≠ 1 := by
    intro h1
    rw [h1, DirichletCharacter.conductor_one] at hcond
    omega
  have hsq : (quadCharModThree (2 : ZMod 3)) ^ 2 = 1 := by
    rw [← map_pow, show (2 : ZMod 3) ^ 2 = 1 by decide, map_one]
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · exfalso
    refine hne1 (MulChar.ext' fun a : ZMod 3 ↦ ?_)
    have ha_lt : a.val < 3 := ZMod.val_lt a
    rw [← ZMod.natCast_zmod_val a]
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2) with h0 | h1 | h2
    · rw [h0, Nat.cast_zero, quadCharModThree_zero, MulChar.map_nonunit 1 (by decide)]
    · rw [h1, Nat.cast_one, quadCharModThree_one, map_one]
    · rw [h2, Nat.cast_ofNat, hpos, MulChar.one_apply (by decide)]
  · exact hneg

/-- The imprimitive complex Dirichlet character modulo `6` induced by `quadCharModThree`. -/
noncomputable def inducedCharModSix : DirichletCharacter ℂ 6 :=
  DirichletCharacter.changeLevel (by decide : 3 ∣ 6) quadCharModThree

/-- Definitional specification of `inducedCharModSix`. -/
theorem inducedCharModSix_def :
    inducedCharModSix = DirichletCharacter.changeLevel (by decide : 3 ∣ 6) quadCharModThree := rfl

/-- The conductor of `inducedCharModSix` equals `3` (`1 < 3 < 6`). -/
@[simp] theorem inducedCharModSix_conductor : inducedCharModSix.conductor = 3 := by
  rw [inducedCharModSix_def, DirichletCharacter.conductor_changeLevel]
  exact (DirichletCharacter.isPrimitive_def quadCharModThree).mp quadCharModThree_isPrimitive

private lemma inducedCharModSix_primitive_apply_nat (n : ℕ) :
    inducedCharModSix.primitiveCharacter n = quadCharModThree n := by
  have hstep1 :
      inducedCharModSix.primitiveCharacter ((n : ℤ) : ZMod inducedCharModSix.conductor) =
        quadCharModThree.primitiveCharacter ((n : ℤ) : ZMod quadCharModThree.conductor) := by
    rw [inducedCharModSix_def]
    exact DirichletCharacter.primitiveCharacter_changeLevel_apply (by decide : 3 ∣ 6)
      quadCharModThree (n : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at hstep1
  rw [hstep1]
  by_cases hcop : IsCoprime (n : ℤ) (3 : ℤ)
  · simpa using quadCharModThree.primitiveCharacter_apply_of_isCoprime hcop
  · have hcond3 : quadCharModThree.conductor = 3 :=
      (DirichletCharacter.isPrimitive_def quadCharModThree).mp quadCharModThree_isPrimitive
    have hncop_c : ¬ IsCoprime (n : ℤ) (quadCharModThree.conductor : ℤ) := by rwa [hcond3]
    have h0_prim : quadCharModThree.primitiveCharacter ((n : ℤ) : ZMod _) = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ (n : ℤ)).mpr hncop_c
    have h0_quad : quadCharModThree ((n : ℤ) : ZMod 3) = 0 :=
      (DirichletCharacter.apply_eq_zero_iff _ (n : ℤ)).mpr hcop
    simpa using h0_prim.trans h0_quad.symm

/-- On positive powers of `2`, `inducedCharModSix` vanishes while `quadCharModThree` is `±1`. -/
theorem inducedCharModSix_two_pow {k : ℕ} (hk : 1 ≤ k) :
    inducedCharModSix ((2 ^ k : ℕ) : ZMod 6) = 0 ∧
      quadCharModThree ((2 ^ k : ℕ) : ZMod 3) = (-1 : ℂ) ^ k := by
  refine ⟨?_, ?_⟩
  · have hncop : ¬ Nat.Coprime (2 ^ k) 6 := by
      intro hcop
      have hdvd2 : 2 ∣ Nat.gcd (2 ^ k) 6 := Nat.dvd_gcd (dvd_pow_self 2 (by omega)) (by decide)
      rw [hcop.gcd_eq_one] at hdvd2
      omega
    exact MulChar.map_nonunit inducedCharModSix (by rwa [ZMod.isUnit_iff_coprime])
  · rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, quadCharModThree_two]

/-- At `N = 2`, `∑_{n=1}^2 Λ(n) χ₆(n) = 0`. -/
theorem sum_vonMangoldt_inducedCharModSix_two :
    (∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * inducedCharModSix n) = 0 := by
  have h2_zero : inducedCharModSix ((2 : ℕ) : ZMod 6) = 0 :=
    MulChar.map_nonunit inducedCharModSix (by decide)
  rw [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_insert (by decide), sum_singleton,
    vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul, zero_add, h2_zero, mul_zero]

/-- At `N = 2`, `∑_{n=1}^2 Λ(n) χ₃(n) = -Real.log 2 ≠ 0`. -/
theorem sum_vonMangoldt_quadCharModThree_two :
    (∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * quadCharModThree n) = -(Real.log 2 : ℂ) ∧
      (∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * quadCharModThree n) ≠ 0 := by
  have heq : (∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * quadCharModThree n) = -(Real.log 2 : ℂ) := by
    rw [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_insert (by decide), sum_singleton,
      vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul, zero_add,
      vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat, Nat.cast_ofNat, quadCharModThree_two,
      mul_neg_one]
  refine ⟨heq, ?_⟩
  rw [heq, neg_ne_zero, Complex.ofReal_ne_zero]
  exact (Real.log_pos one_lt_two).ne'

private lemma vonMangoldt_two_pow {k : ℕ} (hk : k ≠ 0) : vonMangoldt (2 ^ k) = Real.log 2 := by
  rw [vonMangoldt_apply_pow hk, vonMangoldt_apply_prime Nat.prime_two]
  norm_num

/-- **Dyadic Prime-Power Discrepancy Trajectory at `q = 6, d = 3` (`N = 2, 4, 8`)**. -/
theorem imprimitive_discrepancy_mod_six_two_four_eight :
    Chebyshev.psiTwist inducedCharModSix 2 -
        Chebyshev.psiTwist inducedCharModSix.primitiveCharacter 2 = (Real.log 2 : ℂ) ∧
      Chebyshev.psiTwist inducedCharModSix 4 -
        Chebyshev.psiTwist inducedCharModSix.primitiveCharacter 4 = 0 ∧
      Chebyshev.psiTwist inducedCharModSix 8 -
        Chebyshev.psiTwist inducedCharModSix.primitiveCharacter 8 = (Real.log 2 : ℂ) := by
  have hterm : ∀ n ∈ ({1, 3, 5, 6, 7} : Finset ℕ),
      (vonMangoldt n : ℂ) * (inducedCharModSix n - quadCharModThree n) = 0 := by
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · rw [vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul]
    · rw [MulChar.map_nonunit inducedCharModSix (by decide),
        show ((3 : ℕ) : ZMod 3) = 0 by decide, quadCharModThree_zero, sub_self, mul_zero]
    · have h5 : inducedCharModSix ((5 : ℕ) : ZMod 6) = quadCharModThree ((5 : ℕ) : ZMod 3) := by
        rw [← inducedCharModSix_primitive_apply_nat 5]
        simpa using
          (inducedCharModSix.primitiveCharacter_apply_of_isCoprime (a := (5 : ℤ)) (by decide)).symm
      rw [h5, sub_self, mul_zero]
    · rw [vonMangoldt_eq_zero_iff.mpr (by decide), Complex.ofReal_zero, zero_mul]
    · have h7 : inducedCharModSix ((7 : ℕ) : ZMod 6) = quadCharModThree ((7 : ℕ) : ZMod 3) := by
        rw [← inducedCharModSix_primitive_apply_nat 7]
        simpa using
          (inducedCharModSix.primitiveCharacter_apply_of_isCoprime (a := (7 : ℤ)) (by decide)).symm
      rw [h7, sub_self, mul_zero]
  have ht2 : (vonMangoldt 2 : ℂ) * (inducedCharModSix (2 : ℕ) - quadCharModThree (2 : ℕ)) =
      (Real.log 2 : ℂ) := by
    have h := inducedCharModSix_two_pow (k := 1) le_rfl
    simp only [pow_one] at h
    rw [vonMangoldt_apply_prime Nat.prime_two, h.1, h.2]
    norm_num
  have ht4 : (vonMangoldt 4 : ℂ) * (inducedCharModSix (4 : ℕ) - quadCharModThree (4 : ℕ)) =
      -(Real.log 2 : ℂ) := by
    have h := inducedCharModSix_two_pow (k := 2) (by decide)
    simp only [show 2 ^ 2 = 4 by norm_num] at h
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, vonMangoldt_two_pow two_ne_zero]
    simp only [show 2 ^ 2 = 4 by norm_num]
    rw [h.1, h.2]
    norm_num
  have ht8 : (vonMangoldt 8 : ℂ) * (inducedCharModSix (8 : ℕ) - quadCharModThree (8 : ℕ)) =
      (Real.log 2 : ℂ) := by
    have h := inducedCharModSix_two_pow (k := 3) (by decide)
    simp only [show 2 ^ 3 = 8 by norm_num] at h
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, vonMangoldt_two_pow (by decide : 3 ≠ 0)]
    simp only [show 2 ^ 3 = 8 by norm_num]
    rw [h.1, h.2]
    norm_num
  have hdiff_eq : ∀ N : ℕ, Chebyshev.psiTwist inducedCharModSix (N : ℝ) -
      Chebyshev.psiTwist inducedCharModSix.primitiveCharacter (N : ℝ) =
      ∑ n ∈ Ioc 0 N, (vonMangoldt n : ℂ) * (inducedCharModSix n - quadCharModThree n) := by
    intro N
    rw [Chebyshev.psiTwist_def, Chebyshev.psiTwist_def, Nat.floor_natCast, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ ↦ by rw [inducedCharModSix_primitive_apply_nat, mul_sub]
  refine ⟨?_, ?_, ?_⟩
  · have h2 := hdiff_eq 2
    rw [Nat.cast_ofNat, show Ioc 0 2 = ({1, 2} : Finset ℕ) by decide] at h2
    rw [h2, sum_insert (by decide), sum_singleton, hterm 1 (by decide), ht2, zero_add]
  · have h4 := hdiff_eq 4
    rw [Nat.cast_ofNat, show Ioc 0 4 = ({1, 2, 3, 4} : Finset ℕ) by decide] at h4
    rw [h4, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
      hterm 1 (by decide), ht2, hterm 3 (by decide), ht4]
    ring
  · have h8 := hdiff_eq 8
    rw [Nat.cast_ofNat, show Ioc 0 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) by decide] at h8
    rw [h8, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, hterm 1 (by decide), ht2, hterm 3 (by decide), ht4,
      hterm 5 (by decide), hterm 6 (by decide), hterm 7 (by decide), ht8]
    ring

/-- **Strict Non-Vacuity Witness**: `smallConductorErrorSum 2 3 6 ≥ (Real.log 2) / 2 > 0`. -/
theorem smallConductorErrorSum_two_three_six_pos :
    Real.log 2 / 2 ≤ smallConductorErrorSum 2 3 6 ∧ 0 < smallConductorErrorSum 2 3 6 := by
  have hle : Real.log 2 / 2 ≤ smallConductorErrorSum 2 3 6 := by
    rw [smallConductorErrorSum_def, show ⌊(6 : ℝ)⌋₊ = 6 by norm_num,
      show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    have hcond3 : quadCharModThree.conductor = 3 :=
      (DirichletCharacter.isPrimitive_def quadCharModThree).mp quadCharModThree_isPrimitive
    let F (q : ℕ) := (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ ↦ 1 < χ.conductor ∧ (χ.conductor : ℝ) ≤ 3)
    have hχ3_mem : quadCharModThree ∈ F 3 := by
      refine mem_filter.mpr ⟨mem_univ _, by omega, ?_⟩
      rw [hcond3]
      norm_num
    have hnorm3 : ‖∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * quadCharModThree n‖ = Real.log 2 := by
      rw [sum_vonMangoldt_quadCharModThree_two.1, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg one_le_two)]
    have hchi_ge :
        Real.log 2 ≤ ∑ χ ∈ F 3, ‖∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * χ n‖ := by
      rw [← hnorm3]
      exact single_le_sum (f := fun χ : DirichletCharacter ℂ 3 ↦
        ‖∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * χ n‖) (fun _ _ ↦ norm_nonneg _) hχ3_mem
    have htot3 : Nat.totient 3 = 2 := by decide
    have hterm_ge : Real.log 2 / 2 ≤
        (Nat.totient 3 : ℝ)⁻¹ * ∑ χ ∈ F 3, ‖∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * χ n‖ := by
      rw [htot3, Nat.cast_ofNat, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hchi_ge (by norm_num)
    refine hterm_ge.trans (single_le_sum (f := fun q : ℕ ↦ (q.totient : ℝ)⁻¹ *
      ∑ χ ∈ F q, ‖∑ n ∈ Icc 1 2, (vonMangoldt n : ℂ) * χ n‖) ?_ (by decide : (3 : ℕ) ∈ Icc 1 6))
    exact fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact ⟨hle, lt_of_lt_of_le (div_pos (Real.log_pos one_lt_two) zero_lt_two) hle⟩

/-- Concrete ground witness 1 for `SiegelWalfiszBound` at exponent `A = 1`. -/
noncomputable def siegelWalfiszBoundOne : SiegelWalfiszBound 1 :=
  classicalSiegelWalfiszBound 1

/-- Definitional specification of `siegelWalfiszBoundOne`. -/
theorem siegelWalfiszBoundOne_def :
    siegelWalfiszBoundOne = classicalSiegelWalfiszBound 1 := rfl

/-- Concrete ground witness 2 for `SiegelWalfiszBound` at exponent `A = 2`. -/
noncomputable def siegelWalfiszBoundTwo : SiegelWalfiszBound 2 :=
  classicalSiegelWalfiszBound 2

/-- Definitional specification of `siegelWalfiszBoundTwo`. -/
theorem siegelWalfiszBoundTwo_def :
    siegelWalfiszBoundTwo = classicalSiegelWalfiszBound 2 := rfl

/-- Concrete non-vacuous instantiation of `siegelWalfiszBoundOne` (`q = 3`) and
`siegelWalfiszBoundTwo` (`q = 6`) at `x = Real.exp 3`. -/
theorem siegelWalfiszBound_one_two_witness :
    ‖Chebyshev.psiTwist quadCharModThree (Real.exp 3)‖ ≤
        siegelWalfiszBoundOne.const * Real.exp 3 / 3 ∧
      ‖Chebyshev.psiTwist inducedCharModSix (Real.exp 3)‖ ≤
        siegelWalfiszBoundTwo.const * Real.exp 3 / 9 := by
  have hx3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hq3 : ((3 : ℕ) : ℝ) ≤ (Real.log (Real.exp 3)) ^ (1 : ℝ) := by
    rw [Real.log_exp, Real.rpow_one]
    norm_num
  have hq6 : ((6 : ℕ) : ℝ) ≤ (Real.log (Real.exp 3)) ^ (2 : ℝ) := by
    rw [Real.log_exp, Real.rpow_two]
    norm_num
  have hne3 : quadCharModThree ≠ 1 := fun h1 ↦ by
    have hc :=
      (DirichletCharacter.isPrimitive_def quadCharModThree).mp quadCharModThree_isPrimitive
    rw [h1, DirichletCharacter.conductor_one] at hc
    omega
  have hne6 : inducedCharModSix ≠ 1 := fun h1 ↦ by
    have hc := inducedCharModSix_conductor
    rw [h1, DirichletCharacter.conductor_one] at hc
    omega
  have hb1 := siegelWalfiszBoundOne.norm_psiTwist_le hx3 3 hq3 quadCharModThree hne3
  have hb2 := siegelWalfiszBoundTwo.norm_psiTwist_le hx3 6 hq6 inducedCharModSix hne6
  rw [Real.log_exp, Real.rpow_one] at hb1
  rw [Real.log_exp, Real.rpow_two] at hb2
  exact ⟨hb1, by simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using hb2⟩

private lemma psiTwist_one_eq_psi {d : ℕ} (hd : d = 1) (x : ℝ) :
    Chebyshev.psiTwist (1 : DirichletCharacter ℂ d) x = (Chebyshev.psi x : ℂ) := by
  subst hd
  exact Chebyshev.psiTwist_modOne x

/-- **Principal-Character Coprimality Defect** bounded by `2 log q log x`. -/
theorem norm_sum_vonMangoldt_principal_sub_psi_le {q : ℕ} [NeZero q] {x : ℝ} (hx : 2 ≤ x) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n) -
      (Chebyshev.psi x : ℂ)‖ ≤ 2 * Real.log q * Real.log x := by
  have hprim1 : Chebyshev.psiTwist (1 : DirichletCharacter ℂ q).primitiveCharacter x =
      (Chebyshev.psi x : ℂ) := by
    rw [DirichletCharacter.primitiveCharacter_one,
      psiTwist_one_eq_psi DirichletCharacter.conductor_one x]
  rw [SiegelWalfiszBound.sum_vonMangoldt_eq_psiTwist, ← hprim1]
  exact Chebyshev.norm_psiTwist_sub_primitiveCharacter_le (1 : DirichletCharacter ℂ q) hx

/-- **Linear Lower Bound for the Principal-Character Twisted Sum** (`x / 2 ≤ ‖∑ Λ(n) 1_q(n)‖`). -/
theorem exists_linear_lower_bound_principal_sum (q : ℕ) [NeZero q] :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ {x : ℝ}, X₀ ≤ x →
      x / 2 ≤ ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n‖ := by
  obtain ⟨C₁, hC₁_pos, hPNT⟩ := MeasureTheory.PolynomialSiegelWalfisz.exists_pnt_psi_poly_error 1
  let X₀ : ℝ := max 3 (max (Real.exp (4 * C₁)) ((16 * Real.log q + 1) ^ 2))
  have hX₀_ge3 : 3 ≤ X₀ := le_max_left _ _
  refine ⟨X₀, hX₀_ge3, fun {x} hx ↦ ?_⟩
  have hx3 : 3 ≤ x := hX₀_ge3.trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hx3)
  have hexp_le : Real.exp (4 * C₁) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hlog_ge_4C : 4 * C₁ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hpnt_quarter : |Chebyshev.psi x - x| ≤ x / 4 := by
    have h1 := hPNT x hx3
    rw [Real.rpow_one] at h1
    have h2 : C₁ * x / Real.log x ≤ x / 4 := by
      rw [div_le_div_iff₀ hlog_pos (by norm_num)]
      nlinarith
    exact h1.trans h2
  have hpsi_ge : 3 * x / 4 ≤ Chebyshev.psi x := by linarith [(abs_le.mp hpnt_quarter).1]
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos q)
  have hsq_le : (16 * Real.log (q : ℝ) + 1) ^ 2 ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hsqrt_ge : 16 * Real.log (q : ℝ) + 1 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * Real.log (q : ℝ) + 1)]
    exact Real.sqrt_le_sqrt hsq_le
  have hdef_quarter : 2 * Real.log (q : ℝ) * Real.log x ≤ x / 4 := by
    have hmul : 4 * Real.log (q : ℝ) * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x / 4 := by
      nlinarith [Real.sqrt_nonneg x]
    rw [Real.mul_self_sqrt hx_pos.le] at hmul
    calc
      2 * Real.log (q : ℝ) * Real.log x
        ≤ 2 * Real.log (q : ℝ) * (2 * Real.sqrt x) := by
          gcongr
          exact log_le_two_mul_sqrt hx_pos
      _ = 4 * Real.log (q : ℝ) * Real.sqrt x := by ring
      _ ≤ x / 4 := hmul
  let S := ∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n
  have hdef := norm_sum_vonMangoldt_principal_sub_psi_le (q := q) (by linarith : 2 ≤ x)
  have htri : ‖(Chebyshev.psi x : ℂ)‖ ≤ ‖S‖ + ‖S - (Chebyshev.psi x : ℂ)‖ :=
    (congrArg norm (sub_sub_cancel S (Chebyshev.psi x : ℂ)).symm).trans_le (norm_sub_le _ _)
  rw [Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg x)] at htri
  linarith

private lemma not_exists_principal_poly_decay_of_threshold (q : ℕ) [NeZero q] {A M₀ : ℝ}
    (hA : 0 < A) (hM₀ : 0 ≤ M₀) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → M₀ ≤ (Real.log x) ^ A →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n‖ ≤
        C * x / (Real.log x) ^ A := by
  rintro ⟨C, hC_pos, hbd⟩
  obtain ⟨X₀, hX₀_3, hlin⟩ := exists_linear_lower_bound_principal_sum q
  let u : ℝ := max (Real.log X₀) (max ((4 * C) ^ (1 / A)) (M₀ ^ (1 / A)))
  have hu_pos : 0 < u :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_log_of_three_le hX₀_3)) (le_max_left _ _)
  let x : ℝ := Real.exp u
  have hx_pos : 0 < x := Real.exp_pos u
  have hx_X₀ : X₀ ≤ x := by
    rw [← Real.exp_log (by linarith : 0 < X₀)]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  have hlogx : Real.log x = u := Real.log_exp u
  have hrpow_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos (hlogx.symm ▸ hu_pos) A
  have hM_le : M₀ ≤ (Real.log x) ^ A := by
    rcases eq_or_lt_of_le hM₀ with rfl | hM_pos
    · exact hrpow_pos.le
    · rw [hlogx]
      have hu_M : M₀ ^ (1 / A) ≤ u :=
        (le_max_right ((4 * C) ^ (1 / A)) (M₀ ^ (1 / A))).trans (le_max_right (Real.log X₀) _)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le (1 / A)) hu_M hA.le
      rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hA.ne', Real.rpow_one] at h2
  have huA_ge : 4 * C ≤ (Real.log x) ^ A := by
    rw [hlogx]
    have hu_C : (4 * C) ^ (1 / A) ≤ u :=
      (le_max_left ((4 * C) ^ (1 / A)) (M₀ ^ (1 / A))).trans (le_max_right (Real.log X₀) _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) (1 / A)) hu_C hA.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hA.ne', Real.rpow_one] at h2
  have hlo := hlin hx_X₀
  have hhi := hbd x (hX₀_3.trans hx_X₀) hM_le
  have hquarter : C * x / (Real.log x) ^ A ≤ x / 4 := by
    rw [div_le_div_iff₀ hrpow_pos (by norm_num)]
    nlinarith
  linarith

/-- **Sharpness Counterexample (General Modulus `q ≠ 0`)**: `χ = 1` fails `(log x) ^ (-A)` decay. -/
theorem not_exists_principal_poly_decay (q : ℕ) [NeZero q] {A : ℝ} (hA : 0 < A) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) n‖ ≤
        C * x / (Real.log x) ^ A := by
  rintro ⟨C, hC, hbd⟩
  exact not_exists_principal_poly_decay_of_threshold q hA le_rfl ⟨C, hC, fun x hx _ ↦ hbd x hx⟩

/-- **Sharpness Counterexample at `q = 3` Inside the Siegel–Walfisz Modulus Window**. -/
theorem not_exists_principal_mod_three_siegelWalfisz {A : ℝ} (hA : 0 < A) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → (3 : ℝ) ≤ (Real.log x) ^ A →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ 3) n‖ ≤
        C * x / (Real.log x) ^ A :=
  not_exists_principal_poly_decay_of_threshold 3 hA (by norm_num)

end NumberTheory.SieveMethods.VaughanDispersion.SiegelWalfiszInput
