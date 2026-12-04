module

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.NumberTheory.MahlerMeasure.SmythNonreciprocalDobrow.SmythBlaschkeRatio

import PaperLib.NumberTheory.MahlerMeasure.SmythNonreciprocalDobrow.DobrowolskiVandermonde
import PaperLib.NumberTheory.MahlerMeasure.SmythNonreciprocalDobrow.SmythSchurHardy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mahler Measure Pillars: Jensen, Landau, Kronecker, Dobrowolski, Smyth, and Lehmer

This module establishes the core Mahler measure pillars under standard Lean axioms:
1. `plasticConstant` and `plasticCubic` ($X^3 - X - 1$), bounds $1.3247 < \theta_0 < 1.3248$,
   non-reciprocity, and $M(X^3 - X - 1) = \theta_0$.
2. `mahlerMeasure_jensenLogIntegral_landauL2Bound`: Jensen's unit-interval integral and
   root-product formulas together with Landau's $L^2$ bound.
3. `kroneckerTheorem_intMahlerOne_iff_signed_cyclo` and
   `kroneckerTheorem_monicIntMahlerOne_iff_cyclo`.
4. `dobrowolski_mahlerMeasure_lower_bound`: unconditional Dobrowolski lower bound for $d \ge 3$.
5. `smythLowerBound_nonreciprocal_plasticRoot`, `plasticCubic_smyth_sharpness`, and
   `lehmerDegreeTen_salemMahler1176_witness` ($M(L) \in (1.17628, 1.17629) < \theta_0$).
-/

public section

open Complex MeasureTheory Metric Polynomial Set
open scoped BigOperators ComplexConjugate IntermediateField Topology

namespace NumberTheory.GaussKuzminPellSmyth

/-! ### Section 1: The Plastic Constant and Plastic Cubic -/

/-- The **plastic constant** $\theta_0 \approx 1.324717957$, the unique real root of
$x^3 - x - 1 = 0$, defined via Cardano's formula `Real.cardanoRoot (-1) (-1)`. -/
@[expose] noncomputable def plasticConstant : ℝ := Real.cardanoRoot (-1) (-1)

/-- Definitional expansion of `plasticConstant`. -/
theorem plasticConstant_def : plasticConstant = Real.cardanoRoot (-1) (-1) := rfl

/-- The **plastic cubic** $X^3 - X - 1 \in \mathbb{Z}[X]$. -/
@[expose] noncomputable def plasticCubic : ℤ[X] := X ^ 3 - X - 1

/-- Definitional expansion of `plasticCubic`. -/
theorem plasticCubic_def : plasticCubic = X ^ 3 - X - 1 := rfl

/-- Evaluation of `plasticCubic` at an integer. -/
@[simp] theorem plasticCubic_eval (x : ℤ) : plasticCubic.eval x = x ^ 3 - x - 1 := by
  simp [plasticCubic_def]

/-- The defining cubic relation `plasticConstant ^ 3 = plasticConstant + 1`. -/
@[simp] theorem plasticConstant_cube : plasticConstant ^ 3 = plasticConstant + 1 := by
  have hΔ : Real.depressedCubicDiscriminant (-1) (-1) ≤ 0 := by
    rw [Real.depressedCubicDiscriminant_def]; norm_num
  have hroot := Real.depressedCubic_cardanoRoot hΔ
  rw [Real.depressedCubic_def] at hroot; rw [plasticConstant_def]; linarith [hroot]

/-- Uniqueness characterization: a real number satisfies `x ^ 3 = x + 1` if and only if
`x = plasticConstant`. -/
theorem plasticConstant_eq_iff (x : ℝ) : x ^ 3 = x + 1 ↔ x = plasticConstant := by
  have hΔ : Real.depressedCubicDiscriminant (-1) (-1) < 0 := by
    rw [Real.depressedCubicDiscriminant_def]; norm_num
  have heq := Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ x
  rw [Real.depressedCubic_def] at heq; rw [plasticConstant_def, ← heq]
  constructor <;> intro h <;> linarith

private lemma plasticConstant_mem_Ioo :
    (13247 : ℝ) / 10000 < plasticConstant ∧ plasticConstant < (13248 : ℝ) / 10000 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x - 1
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (13247 : ℝ) / 10000 ≤ 13248 / 10000)
    (by fun_prop : ContinuousOn f (Icc (13247 / 10000) (13248 / 10000)))
    (⟨by dsimp [f]; norm_num, by dsimp [f]; norm_num⟩ : (0 : ℝ) ∈ Ioo (f _) (f _))
  exact ((plasticConstant_eq_iff x).mp (by dsimp [f] at hfx; linarith)) ▸ hx

/-- Sharp lower bound `13247 / 10000 < plasticConstant`. -/
theorem plasticConstant_gt_13247 : (13247 : ℝ) / 10000 < plasticConstant :=
  plasticConstant_mem_Ioo.1

/-- Sharp upper bound `plasticConstant < 13248 / 10000`. -/
theorem plasticConstant_lt_13248 : plasticConstant < (13248 : ℝ) / 10000 :=
  plasticConstant_mem_Ioo.2

/-- The plastic cubic `X ^ 3 - X - 1` is nonreciprocal. -/
theorem plasticCubic_not_reciprocal : ¬ IsReciprocalPoly plasticCubic := by
  have hdeg : plasticCubic.natDegree = 3 := by
    have h1 : (X + 1 : ℤ[X]).natDegree ≤ 1 := by compute_degree!
    rw [plasticCubic_def, sub_sub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; omega), Polynomial.natDegree_X_pow]
  have hc1 : plasticCubic.coeff 1 = -1 := by
    simp [plasticCubic_def, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have hrev1 : plasticCubic.reverse.coeff 1 = 0 := by
    rw [Polynomial.coeff_reverse, hdeg, Polynomial.revAt_le (by omega)]
    simp [plasticCubic_def, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  intro hrec; rw [isReciprocalPoly_def] at hrec; rcases hrec with h | h <;>
    exact absurd (congrArg (fun p : ℤ[X] ↦ p.coeff 1) h) (by simp [hrev1, hc1])

private lemma quadratic_neg_disc_mahlerMeasure_eq {b c : ℝ} (hb_disc : b ^ 2 < 4 * c) :
    ((X ^ 2 + C (b : ℂ) * X + C (c : ℂ) : ℂ[X])).mahlerMeasure = max 1 c := by
  let Q : ℂ[X] := X ^ 2 + C (b : ℂ) * X + C (c : ℂ)
  have hQ_mon : Q.Monic := by
    have h1 : (C (b : ℂ) * X + C (c : ℂ) : ℂ[X]).degree ≤ 1 := by compute_degree!
    dsimp [Q]; rw [add_assoc]; exact (Polynomial.monic_X_pow 2).add_of_left
      (h1.trans_lt (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)))
  have hQ_deg : Q.natDegree = 2 := by
    have h1 : (C (b : ℂ) * X + C (c : ℂ) : ℂ[X]).natDegree ≤ 1 := by compute_degree!
    dsimp [Q]; rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; omega), Polynomial.natDegree_X_pow]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q
    (by rw [Polynomial.degree_eq_natDegree hQ_mon.ne_zero, hQ_deg]; simp)
  have hz_eval : z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 := by simpa [Q, Polynomial.IsRoot.def] using hz
  have hz_im : z.im ≠ 0 := fun him ↦ by
    rw [show z = (z.re : ℂ) from Complex.ext rfl him] at hz_eval
    have hre : z.re ^ 2 + b * z.re + c = 0 := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re hz_eval
    nlinarith [sq_nonneg (z.re + b / 2)]
  have hz_conj_ne : z ≠ starRingEnd ℂ z := fun h ↦
    hz_im (by have him := congrArg Complex.im h; simp only [Complex.conj_im] at him; linarith)
  have hconj_root : Q.IsRoot (starRingEnd ℂ z) := by
    simpa [Q, Polynomial.IsRoot.def] using congrArg (starRingEnd ℂ) hz_eval
  have hroots : Q.roots = ({z, starRingEnd ℂ z} : Finset ℂ).val := by
    refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero ?_
      (by rw [Finset.card_pair hz_conj_ne, hQ_deg]) hQ_mon.ne_zero
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · exact hz
    · rw [Finset.mem_singleton.mp hmem]; exact hconj_root
  have hQ_fac : Q = (X - C z) * (X - C (starRingEnd ℂ z)) := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ_mon
      (by rw [hroots, Finset.card_val, Finset.card_pair hz_conj_ne, hQ_deg])
    rw [hroots] at h1; change (∏ a ∈ ({z, starRingEnd ℂ z} : Finset ℂ), (X - C a)) = Q at h1
    rw [Finset.prod_pair hz_conj_ne] at h1; exact h1.symm
  have hprod : z * starRingEnd ℂ z = (c : ℂ) := by
    have hc0 := congrArg (Polynomial.eval 0) hQ_fac; simp [Q] at hc0; exact hc0.symm
  have hznorm_sq : ‖z‖ ^ 2 = c := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_inj, ← Complex.mul_conj, hprod]
  have hprod_max : max 1 ‖z‖ * max 1 ‖starRingEnd ℂ z‖ = max 1 c := by
    rw [Complex.norm_conj, ← sq]; rcases le_total c 1 with hc1 | hc1
    · rw [max_eq_left (by nlinarith [norm_nonneg z] : ‖z‖ ≤ 1), one_pow, max_eq_left hc1]
    · rw [max_eq_right (by nlinarith [norm_nonneg z] : 1 ≤ ‖z‖), hznorm_sq, max_eq_right hc1]
  change Q.mahlerMeasure = max 1 c; rw [hQ_fac, Polynomial.mahlerMeasure_mul,
    Polynomial.mahlerMeasure_X_sub_C, Polynomial.mahlerMeasure_X_sub_C, hprod_max]

private lemma quadratic_unit_roots_mahlerMeasure_eq_one {b : ℝ} (hb_disc : b ^ 2 < 4) :
    ((X ^ 2 + C (b : ℂ) * X + 1 : ℂ[X])).mahlerMeasure = 1 := by
  simpa using quadratic_neg_disc_mahlerMeasure_eq (b := b) (c := 1) (by linarith)

/-- The Mahler measure of `plasticCubic = X ^ 3 - X - 1` equals `plasticConstant`. -/
theorem plasticCubic_mahlerMeasure_eq :
    (plasticCubic.map (Int.castRingHom ℂ)).mahlerMeasure = plasticConstant := by
  let θ : ℂ := (plasticConstant : ℂ)
  have hθ_cube : θ ^ 3 = θ + 1 := by dsimp [θ]; exact_mod_cast plasticConstant_cube
  let Q : ℂ[X] := X ^ 2 + C θ * X + C (θ ^ 2 - 1)
  have hfac : plasticCubic.map (Int.castRingHom ℂ) = (X - C θ) * Q := by
    have hX3 : (X - C θ) * Q = X ^ 3 - X - C (θ ^ 3 - θ) := by
      dsimp [Q]; simp only [map_sub, map_pow, map_one]; ring
    rw [hX3, show θ ^ 3 - θ = 1 by linear_combination hθ_cube, map_one, plasticCubic_def]; simp
  have hc_lt1 : plasticConstant ^ 2 - 1 < 1 := by
    have : (plasticConstant ^ 2 - 1) * plasticConstant = 1 := by linarith [plasticConstant_cube]
    nlinarith [plasticConstant_gt_13247]
  have hQ_m : Q.mahlerMeasure = 1 := by
    have h1 := quadratic_neg_disc_mahlerMeasure_eq (b := plasticConstant)
      (c := plasticConstant ^ 2 - 1) (by nlinarith [plasticConstant_gt_13247])
    rw [max_eq_left hc_lt1.le] at h1; simpa [Q, θ] using h1
  rw [hfac, Polynomial.mahlerMeasure_mul, hQ_m, mul_one, Polynomial.mahlerMeasure_X_sub_C]
  dsimp [θ]; rw [Complex.norm_of_nonneg (by linarith [plasticConstant_gt_13247]),
    max_eq_right (by linarith [plasticConstant_gt_13247])]

/-! ### Section 2: Jensen's Integral Formula and Landau's $L^2$ Bound -/

/-- **Jensen's integral formula, Jensen's root-product formula, and Landau's $L^2$ inequality**:
for any nonzero `P : ℂ[X]`, `Real.log P.mahlerMeasure` equals both the unit-interval log-modulus
integral and `Real.log ‖P.leadingCoeff‖ + ∑_{a ∈ P.roots} Real.posLog ‖a‖`, and
`P.mahlerMeasure ≤ √(∑ i ∈ P.support, ‖P.coeff i‖ ^ 2)`. -/
theorem mahlerMeasure_jensenLogIntegral_landauL2Bound {P : Polynomial ℂ} (hP : P ≠ 0) :
    Real.log P.mahlerMeasure =
        ∫ t in (0 : ℝ)..1, Real.log ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ∧
      Real.log P.mahlerMeasure =
        Real.log ‖P.leadingCoeff‖ + (P.roots.map fun a ↦ Real.posLog ‖a‖).sum ∧
      P.mahlerMeasure ≤ Real.sqrt (∑ i ∈ P.support, ‖P.coeff i‖ ^ 2) := by
  refine ⟨?_, ?_, Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff P⟩
  · rw [Polynomial.mahlerMeasure_def_of_ne_zero hP, Real.log_exp]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ ↦ Real.log ‖P.eval (circleMap 0 1 x)‖) Real.two_pi_pos.ne' (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp; rw [← hcomp]
    congr 1; ext t; simp [circleMap, mul_comm, mul_left_comm]
  · rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    exact Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots P

/-! ### Section 3: Kronecker's Theorem -/

/-- **Kronecker's theorem (general integer polynomials)**: a nonzero `P : ℤ[X]` has Mahler
measure `1` if and only if `P = C s * X ^ k * ∏_{m ∈ ms} Φ_m` for some `s ∈ {1, -1}`, `k : ℕ`,
and multiset `ms` of positive integers. -/
theorem kroneckerTheorem_intMahlerOne_iff_signed_cyclo {P : ℤ[X]} (hP : P ≠ 0) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ↔
      ∃ (s : ℤ) (k : ℕ) (ms : Multiset ℕ), (s = 1 ∨ s = -1) ∧ (∀ m ∈ ms, 0 < m) ∧
        P = C s * X ^ k * (ms.map fun m ↦ Polynomial.cyclotomic m ℤ).prod := by
  have hXM : (X : ℂ[X]).mahlerMeasure = 1 := by simpa using Polynomial.mahlerMeasure_X_sub_C (0 : ℂ)
  constructor
  · intro hM
    suffices h : ∀ n : ℕ, ∀ Q : ℤ[X], Q.natDegree = n → Q ≠ 0 →
        (Q.map (Int.castRingHom ℂ)).mahlerMeasure = 1 →
        ∃ (s : ℤ) (k : ℕ) (ms : Multiset ℕ), (s = 1 ∨ s = -1) ∧ (∀ m ∈ ms, 0 < m) ∧
          Q = C s * X ^ k * (ms.map fun m ↦ Polynomial.cyclotomic m ℤ).prod from
      h P.natDegree P rfl hP hM
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro Q hdeg hQ hQM; rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨s, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
        have hs_abs := Polynomial.abs_leadingCoeff_eq_one_of_mahlerMeasure_eq_one hQM
        rw [Polynomial.leadingCoeff_C] at hs_abs
        exact ⟨s, 0, 0, (abs_eq (zero_le_one' ℤ)).mp hs_abs,
          fun _ hm ↦ (Multiset.notMem_zero _ hm).elim, by simp⟩
      · by_cases hX : X ∣ Q
        · obtain ⟨R, hQR⟩ := hX; have hR0 : R ≠ 0 := fun h0 ↦ hQ (by rw [hQR, h0, mul_zero])
          have hdeg_add : Q.natDegree = 1 + R.natDegree := by
            rw [hQR, Polynomial.natDegree_mul Polynomial.X_ne_zero hR0, Polynomial.natDegree_X]
          have hRM : (R.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
            have := congrArg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℂ)).mahlerMeasure) hQR
            simpa [Polynomial.map_mul, Polynomial.mahlerMeasure_mul, hQM, hXM] using this.symm
          obtain ⟨s, k, ms, hs, hms, hR_eq⟩ := ih R.natDegree (by omega) R rfl hR0 hRM
          exact ⟨s, k + 1, ms, hs, hms, by rw [hQR, hR_eq]; ring⟩
        · have hQdeg : Q.degree ≠ 0 := fun hd ↦ by
            have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le; omega
          obtain ⟨m, hm, R, hQR⟩ := Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one hQM hX hQdeg
          have hR0 : R ≠ 0 := fun h0 ↦ hQ (by rw [hQR, h0, mul_zero])
          have hdeg_add : Q.natDegree = m.totient + R.natDegree := by
            rw [hQR, Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero m ℤ) hR0,
              Polynomial.natDegree_cyclotomic]
          have hRM : (R.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
            have hmul := congrArg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℂ)).mahlerMeasure) hQR
            rw [Polynomial.map_mul, Polynomial.mahlerMeasure_mul, hQM] at hmul
            erw [Polynomial.cyclotomic_mahlerMeasure_eq_one (R := ℤ) m, one_mul] at hmul
            exact hmul.symm
          obtain ⟨s, k, ms, hs, hms, hR_eq⟩ := ih R.natDegree
            (by have := Nat.totient_pos.mpr hm; omega) R rfl hR0 hRM
          exact ⟨s, k, m ::ₘ ms, hs, fun a ha ↦ (Multiset.mem_cons.mp ha).elim (· ▸ hm) (hms a),
            by rw [hQR, hR_eq, Multiset.map_cons, Multiset.prod_cons]; ring⟩
  · rintro ⟨s, k, ms, hs, _, rfl⟩
    have hXk : (X ^ k : ℂ[X]).mahlerMeasure = 1 := by
      clear hP; induction k with
      | zero => simp | succ k ih => rw [pow_succ, Polynomial.mahlerMeasure_mul, ih, hXM, one_mul]
    have hs_norm : ‖((Int.castRingHom ℂ) s)‖ = 1 := by rcases hs with rfl | rfl <;> simp
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_multiset_prod, Multiset.map_map,
      Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_const,
      hXk, hs_norm, one_mul, one_mul, Polynomial.prod_mahlerMeasure_eq_mahlerMeasure_prod,
      Multiset.map_map]
    exact Multiset.prod_eq_one fun t ht ↦ by
      obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp ht
      exact Polynomial.cyclotomic_mahlerMeasure_eq_one (R := ℤ) m

/-- **Kronecker's theorem (monic integer polynomials)**: a monic integer polynomial `P : ℤ[X]` has
Mahler measure `1` if and only if `P = X ^ k * ∏_{m ∈ ms} Φ_m` for some `k : ℕ` and multiset
`ms` of positive integers. -/
theorem kroneckerTheorem_monicIntMahlerOne_iff_cyclo {P : ℤ[X]} (hP : P.Monic) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1 ↔
      ∃ (k : ℕ) (ms : Multiset ℕ), (∀ m ∈ ms, 0 < m) ∧
        P = X ^ k * (ms.map fun m ↦ Polynomial.cyclotomic m ℤ).prod := by
  have hQ_mon : ∀ k (ms : Multiset ℕ),
      (X ^ k * (ms.map fun m ↦ Polynomial.cyclotomic m ℤ).prod).Monic := fun k ms ↦
    (Polynomial.monic_X_pow k).mul
      (Polynomial.monic_multiset_prod_of_monic _ _ fun m _ ↦ Polynomial.cyclotomic.monic m ℤ)
  constructor
  · intro hM
    obtain ⟨s, k, ms, _, hms, hP_eq⟩ :=
      (kroneckerTheorem_intMahlerOne_iff_signed_cyclo hP.ne_zero).mp hM
    have hlead := congrArg Polynomial.leadingCoeff hP_eq
    rw [hP.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow,
      (Polynomial.monic_multiset_prod_of_monic _ _ fun m _ ↦
        Polynomial.cyclotomic.monic m ℤ).leadingCoeff, mul_one, mul_one] at hlead
    exact ⟨k, ms, hms, by rw [hP_eq, ← hlead, map_one, one_mul]⟩
  · rintro ⟨k, ms, hms, rfl⟩
    exact (kroneckerTheorem_intMahlerOne_iff_signed_cyclo (hQ_mon k ms).ne_zero).mpr
      ⟨1, k, ms, Or.inl rfl, hms, by simp⟩

/-! ### Section 4: Dobrowolski's Lower Bound -/

private lemma dobrowolski_bad_primes_sum_log_le {α : ℂ} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0)
    (B : ℕ) :
    let d := (minpoly ℤ α).natDegree
    let bad := (Nat.primesLE B).filter (fun p ↦ (minpoly ℚ (α ^ p)).natDegree ≠ d)
    ∑ p ∈ bad, Real.log (p : ℝ) ≤ 3 * Real.log (d : ℝ) := by
  intro d bad
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    have ha := minpoly.aeval ℤ α
    rw [Polynomial.eq_one_of_monic_natDegree_zero (minpoly.monic hα) hd0, map_one] at ha
    exact one_ne_zero ha
  have hα_rat : IsIntegral ℚ α := hα.tower_top
  have hdeg_rat : (minpoly ℚ α).natDegree = d := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hfin_α : Module.finrank ℚ ℚ⟮α⟯ = d := by
    rw [IntermediateField.adjoin.finrank hα_rat, hdeg_rat]
  have hbad_prime : ∀ p ∈ bad, Nat.Prime p :=
    fun p hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hbad_dichotomy : ∀ p ∈ bad, p ∣ d ∨ (3 ≤ p ∧ ∃ η ∈ ℚ⟮α⟯, IsPrimitiveRoot η p) := by
    intro p hp; have hp_prime := hbad_prime p hp; have hp_ne_d := (Finset.mem_filter.mp hp).2
    let K₁ := ℚ⟮α ^ p⟯
    have hK₁_le : K₁ ≤ ℚ⟮α⟯ := IntermediateField.adjoin_simple_le_iff.mpr
      (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p)
    let K₁_sub : IntermediateField ℚ ℚ⟮α⟯ := IntermediateField.restrict hK₁_le
    have hK₁_equiv : K₁ ≃ₐ[ℚ] K₁_sub := IntermediateField.restrictAlgEquiv hK₁_le
    have : Module.Finite ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_rat
    have : Module.Finite K₁_sub ℚ⟮α⟯ := Module.Finite.of_restrictScalars_finite ℚ K₁_sub ℚ⟮α⟯
    have hfin_mul := Module.finrank_mul_finrank ℚ K₁_sub ℚ⟮α⟯
    have hfin_K₁ : Module.finrank ℚ K₁_sub = (minpoly ℚ (α ^ p)).natDegree := by
      rw [← hK₁_equiv.toLinearEquiv.finrank_eq]
      exact IntermediateField.adjoin.finrank (hα_rat.pow p)
    let k := Module.finrank K₁_sub ℚ⟮α⟯
    have hk_dvd : k ∣ d := ⟨Module.finrank ℚ K₁_sub, by rw [← hfin_α, ← hfin_mul, mul_comm]⟩
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by have : 0 < k := Module.finrank_pos; omega
      change Module.finrank ℚ K₁_sub * k = _ at hfin_mul
      rw [hk1, mul_one, hfin_K₁] at hfin_mul; exact hp_ne_d (hfin_mul.trans hfin_α)
    let αK : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
    have hαK_int : IsIntegral K₁_sub αK := IsIntegral.of_finite K₁_sub αK
    have hrat_top : (ℚ⟮αK⟯ : IntermediateField ℚ ℚ⟮α⟯) = ⊤ := IntermediateField.lift_injective ℚ⟮α⟯
      <| by rw [IntermediateField.lift_top, IntermediateField.lift_adjoin_simple]; rfl
    have hk_top : (K₁_sub⟮αK⟯ : IntermediateField K₁_sub ℚ⟮α⟯) = ⊤ := eq_top_iff.mpr fun _ _ ↦
      (IntermediateField.adjoin_simple_le_iff (K := (K₁_sub⟮αK⟯).restrictScalars ℚ)).mpr
        (IntermediateField.mem_adjoin_simple_self K₁_sub αK) (hrat_top ▸ IntermediateField.mem_top)
    have hk_deg : k = (minpoly K₁_sub αK).natDegree := by
      dsimp [k]; rw [← IntermediateField.finrank_top' (F := K₁_sub) (E := ℚ⟮α⟯), ← hk_top,
        IntermediateField.adjoin.finrank hαK_int]
    let β : K₁_sub := ⟨⟨α ^ p, hK₁_le (IntermediateField.mem_adjoin_simple_self ℚ (α ^ p))⟩,
      (IntermediateField.mem_restrict hK₁_le _).mpr
        (IntermediateField.mem_adjoin_simple_self ℚ (α ^ p))⟩
    have hαK_pow : αK ^ p = algebraMap K₁_sub ℚ⟮α⟯ β :=
      Subtype.ext (by rw [IntermediateField.coe_pow]; rfl)
    have hdvd_p : minpoly K₁_sub αK ∣ (X ^ p - C β) :=
      minpoly.dvd K₁_sub αK (by simp [map_sub, map_pow, hαK_pow])
    have hX_sub_ne : (X ^ p - C β : K₁_sub[X]) ≠ 0 := fun h0 ↦ by
      have hd := congrArg Polynomial.natDegree h0; have := hp_prime.pos
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hd; omega
    have hk_le_p : k ≤ p := hk_deg ▸ (Polynomial.natDegree_le_of_dvd hdvd_p hX_sub_ne).trans_eq
      (Polynomial.natDegree_X_pow_sub_C β)
    rcases eq_or_lt_of_le hk_le_p with hk_eq_p | hk_lt_p
    · exact Or.inl (hk_eq_p ▸ hk_dvd)
    · let ι : K₁_sub →+* ℂ := (IntermediateField.val ℚ⟮α⟯).toRingHom.comp (algebraMap K₁_sub ℚ⟮α⟯)
      let f : ℂ[X] := (minpoly K₁_sub αK).map ι
      have hf_mon : f.Monic := (minpoly.monic hαK_int).map ι
      have hf_deg : f.natDegree = k := by
        rw [hk_deg, Polynomial.natDegree_map_eq_of_injective (RingHom.injective ι)]
      have hf_split : f.Splits := IsAlgClosed.splits f
      have hf_prod : f = (f.roots.map fun r ↦ X - C r).prod :=
        (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf_mon
          hf_split.natDegree_eq_card_roots.symm).symm
      have hf_dvd : f ∣ (X ^ p - C (α ^ p) : ℂ[X]) := by
        simpa [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          show ∀ x : K₁_sub, ι x = ((x : ℚ⟮α⟯) : ℂ) from fun _ ↦ rfl,
          show ((β : ℚ⟮α⟯) : ℂ) = α ^ p from rfl] using Polynomial.map_dvd ι hdvd_p
      have hroots_pow : ∀ r ∈ f.roots, r ^ p = α ^ p := fun r hr ↦ by
        obtain ⟨q, hq⟩ := hf_dvd; have hq0 := congrArg (Polynomial.eval r) hq
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_mul, ((Polynomial.mem_roots hf_mon.ne_zero).mp hr).eq_zero,
          zero_mul] at hq0; exact sub_eq_zero.mp hq0
      let η : ℂ := (f.roots.map (· / α)).prod
      have hη_pow : η ^ p = 1 := by
        have hpow_map : ((f.roots.map (· / α)).prod) ^ p =
            (f.roots.map fun r ↦ (r / α) ^ p).prod := by
          clear hroots_pow; induction f.roots using Multiset.induction_on with
          | empty => simp
          | @cons r s ih => simp only [Multiset.map_cons, Multiset.prod_cons, mul_pow, ih]
        dsimp [η]; rw [hpow_map]; exact Multiset.prod_eq_one fun t ht ↦ by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht
          rw [div_pow, hroots_pow r hr, div_self (pow_ne_zero p hα0)]
      let c₀ : K₁_sub := (minpoly K₁_sub αK).coeff 0
      have hη_eq : η = ((-1 : ℂ) ^ k * ι c₀) / α ^ k := by
        have hneg : ∀ s : Multiset ℂ, (s.map fun r ↦ -r).prod = (-1 : ℂ) ^ s.card * s.prod :=
          fun s ↦ by induction s using Multiset.induction_on with
            | empty => simp
            | @cons _ _ ih =>
              simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, ih]
              ring
        have hdiv : ∀ s : Multiset ℂ, (s.map (· / α)).prod = s.prod / α ^ s.card :=
          fun s ↦ by induction s using Multiset.induction_on with
          | empty => simp
          | @cons _ _ ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
            field_simp [hα0]; ring
        have hev := congrArg (Polynomial.eval 0) hf_prod
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod,
          Multiset.map_map, show (f.roots.map (Polynomial.eval 0 ∘ fun r ↦ X - C r)) =
            f.roots.map fun r ↦ -r from Multiset.map_congr rfl fun _ _ ↦ by simp,
          hneg, ← hf_split.natDegree_eq_card_roots, hf_deg] at hev
        have hm1 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
        dsimp [η]; rw [hdiv, ← hf_split.natDegree_eq_card_roots, hf_deg,
          show f.roots.prod = (-1 : ℂ) ^ k * ι c₀ by
            rw [show ι c₀ = f.coeff 0 by simp [f, c₀], hev, ← mul_assoc, hm1, one_mul]]
      have hη_mem : η ∈ ℚ⟮α⟯ := by
        rw [hη_eq]; exact div_mem (mul_mem (pow_mem (neg_mem (one_mem _)) k) (c₀ : ℚ⟮α⟯).2)
          (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) k)
      have hη_ne1 : η ≠ 1 := fun h1 ↦ by
        have hαk_K₁ : α ^ k ∈ K₁ := by
          rw [h1] at hη_eq
          rw [((div_eq_iff (pow_ne_zero k hα0)).mp hη_eq.symm).trans (one_mul _) |>.symm]
          exact mul_mem (pow_mem (neg_mem (one_mem _)) k)
            ((IntermediateField.mem_restrict hK₁_le (c₀ : ℚ⟮α⟯)).mp c₀.2)
        have hcop := hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk_lt_p)
        have hbez := Nat.gcd_eq_gcd_ab k p; rw [hcop.symm.gcd_eq_one, Nat.cast_one] at hbez
        have hα_K₁ : α ∈ K₁ := by
          rw [show α = (α ^ k) ^ (Nat.gcdA k p) * (α ^ p) ^ (Nat.gcdB k p) by
            rw [← zpow_natCast α k, ← zpow_natCast α p, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hα0,
              ← hbez, zpow_one]]
          exact mul_mem (zpow_mem hαk_K₁ _)
            (zpow_mem (IntermediateField.mem_adjoin_simple_self ℚ (α ^ p)) _)
        rw [← hK₁_equiv.toLinearEquiv.finrank_eq, le_antisymm hK₁_le
          (IntermediateField.adjoin_simple_le_iff.mpr hα_K₁)] at hfin_mul
        change Module.finrank ℚ ℚ⟮α⟯ * k = Module.finrank ℚ ℚ⟮α⟯ at hfin_mul
        nlinarith [hfin_mul, hk_ge2, show 0 < Module.finrank ℚ ℚ⟮α⟯ from Module.finrank_pos]
      have hprim : IsPrimitiveRoot η p := ⟨hη_pow, fun l hl ↦ by
        by_contra hnd; have hcop := hp_prime.coprime_iff_not_dvd.mpr hnd
        have hbez := Nat.gcd_eq_gcd_ab p l; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
        have hη0 : η ≠ 0 := fun h0 ↦ by
          rw [h0, zero_pow hp_prime.pos.ne'] at hη_pow; exact zero_ne_one hη_pow
        have h1 : η = (η ^ p) ^ (Nat.gcdA p l) * (η ^ l) ^ (Nat.gcdB p l) := by
          rw [← zpow_natCast η p, ← zpow_natCast η l, ← zpow_mul, ← zpow_mul,
            ← zpow_add₀ hη0, ← hbez, zpow_one]
        rw [hη_pow, hl, one_zpow, one_zpow, mul_one] at h1; exact hη_ne1 h1⟩
      refine Or.inr ⟨by omega, η, hη_mem, hprim⟩
  let bad₁ := bad.filter (· ∣ d); let bad₂ := bad.filter (¬ · ∣ d)
  have hbad₁_prod_dvd : (∏ p ∈ bad₁, p) ∣ d := by
    suffices h : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∣ d) → (∏ p ∈ s, p) ∣ d from
      h bad₁ fun p hp ↦ ⟨hbad_prime p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    intro s hpr; induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps]; exact (Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes
        (hpr p (Finset.mem_insert_self p s)).1 (hpr q (Finset.mem_insert_of_mem hq)).1).mpr
        (fun heq ↦ hps (heq ▸ hq))).mul_dvd_of_dvd_of_dvd
        (hpr p (Finset.mem_insert_self p s)).2 (ih fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq))
  have hlog_sum_le : ∀ (s : Finset ℕ) (N : ℕ), (∀ p ∈ s, Nat.Prime p) →
      (∏ p ∈ s, p) ≤ N → ∑ p ∈ s, Real.log (p : ℝ) ≤ Real.log (N : ℝ) := fun s N hpr hle ↦ by
    rw [← Real.log_prod fun p hp ↦ (Nat.cast_pos.mpr (hpr p hp).pos).ne', ← Nat.cast_prod]
    exact Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (hpr p hp).pos))
      (by exact_mod_cast hle)
  have hbad₁_le : ∑ p ∈ bad₁, Real.log (p : ℝ) ≤ Real.log (d : ℝ) := hlog_sum_le bad₁ d
    (fun p hp ↦ hbad_prime p (Finset.mem_filter.mp hp).1) (Nat.le_of_dvd hd_pos hbad₁_prod_dvd)
  have hbad₂_prim : ∀ p ∈ bad₂, 3 ≤ p ∧ ∃ η ∈ ℚ⟮α⟯, IsPrimitiveRoot η p := fun p hp ↦
    (hbad_dichotomy p (Finset.mem_filter.mp hp).1).resolve_left (Finset.mem_filter.mp hp).2
  have hpow_cop : ∀ {u v : ℂ} {b l : ℕ}, v ^ b = 1 → (u * v) ^ l = 1 → u ^ (l * b) = 1 :=
    fun {u v} {b l} hvb huv ↦ by
      have := congrArg (· ^ b) huv; simp only [mul_pow, ← pow_mul, one_pow] at this
      rwa [show v ^ (l * b) = (v ^ b) ^ l by rw [mul_comm, pow_mul], hvb, one_pow, mul_one] at this
  have hcomb_prim : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      (∀ p ∈ s, ∃ η ∈ ℚ⟮α⟯, IsPrimitiveRoot η p) → ∃ η ∈ ℚ⟮α⟯,
        IsPrimitiveRoot η (∏ p ∈ s, p) ∧ Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
    intro s hpr hη; induction s using Finset.induction_on with
    | empty => exact ⟨1, IntermediateField.one_mem _, by simp, by simp⟩
    | @insert p s hps ih =>
      obtain ⟨η₂, hη₂_mem, hprim₂, htot₂⟩ := ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hη q (Finset.mem_insert_of_mem hq))
      obtain ⟨η₁, hη₁_mem, hprim₁⟩ := hη p (Finset.mem_insert_self p s)
      have hp_pr := hpr p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr
          (fun heq ↦ hps (heq ▸ hq))
      rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
        Nat.totient_prime hp_pr, htot₂]
      exact ⟨η₁ * η₂, mul_mem hη₁_mem hη₂_mem, ⟨by rw [mul_pow, pow_mul, hprim₁.pow_eq_one,
        one_pow, one_mul, mul_comm p _, pow_mul, hprim₂.pow_eq_one, one_pow], fun l hl ↦
        hcop.mul_dvd_of_dvd_of_dvd (hcop.dvd_of_dvd_mul_right (hprim₁.dvd_of_pow_eq_one _
          (hpow_cop hprim₂.pow_eq_one hl))) (hcop.symm.dvd_of_dvd_mul_right
            (hprim₂.dvd_of_pow_eq_one _
              (hpow_cop hprim₁.pow_eq_one (by rw [mul_comm]; exact hl))))⟩, rfl⟩
  obtain ⟨η_M, hη_M_mem, hprim_M, htot_M⟩ := hcomb_prim bad₂
    (fun p hp ↦ hbad_prime p (Finset.mem_filter.mp hp).1) (fun p hp ↦ (hbad₂_prim p hp).2)
  let M : ℕ := ∏ p ∈ bad₂, p; let y_M : ℚ⟮α⟯ := ⟨η_M, hη_M_mem⟩
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ (hbad_prime p (Finset.mem_filter.mp hp).1).pos
  have hy_prim : IsPrimitiveRoot y_M M := ⟨Subtype.ext hprim_M.pow_eq_one,
    fun l hl ↦ hprim_M.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hy_int : IsIntegral ℚ y_M := (hy_prim.isIntegral hM_pos).tower_top
  have htot_dvd : Nat.totient M ∣ d := by
    have hd := minpoly.degree_dvd (K := ℚ) (L := ℚ⟮α⟯) hy_int
    rwa [(Polynomial.cyclotomic_eq_minpoly_rat hy_prim hM_pos).symm,
      Polynomial.natDegree_cyclotomic, hfin_α] at hd
  have hprod2_le : (∏ p ∈ bad₂, p) ≤ d ^ 2 := by
    have hle_each : (∏ p ∈ bad₂, p) ≤ ∏ p ∈ bad₂, (p - 1) ^ 2 := Finset.prod_le_prod fun p hp ↦ by
      have := (hbad₂_prim p hp).1
      nlinarith [(by omega : p - 1 + 1 = p), (by omega : 2 ≤ p - 1)]
    rw [Finset.prod_pow] at hle_each; exact hle_each.trans
      (Nat.pow_le_pow_left (by rw [← htot_M]; exact Nat.le_of_dvd hd_pos htot_dvd) 2)
  have hbad₂_le : ∑ p ∈ bad₂, Real.log (p : ℝ) ≤ 2 * Real.log (d : ℝ) :=
    (hlog_sum_le bad₂ (d ^ 2) (fun p hp ↦ hbad_prime p (Finset.mem_filter.mp hp).1)
      hprod2_le).trans_eq (by rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat])
  have hsplit := Finset.sum_filter_add_sum_filter_not bad (· ∣ d) (fun p ↦ Real.log (p : ℝ))
  change (∑ p ∈ bad₁, Real.log (p : ℝ)) + (∑ p ∈ bad₂, Real.log (p : ℝ)) = _ at hsplit
  linarith [hbad₁_le, hbad₂_le, hsplit]

private lemma logMahlerMeasure_minpoly_nonneg {α : ℂ} (hα : IsIntegral ℤ α) :
    0 ≤ ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure := by
  rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_nonneg (Polynomial.one_le_mahlerMeasure_of_ne_zero (minpoly.monic hα).ne_zero)

private lemma chebyshev_bounds_of_ge_400000 {B : ℕ} (hB : 400000 ≤ B) :
    (11 : ℝ) / 20 * (B : ℝ) ≤ Chebyshev.theta B ∧
      ((Nat.primeCounting B : ℕ) : ℝ) ≤ 4 * (B : ℝ) / Real.log (B : ℝ) := by
  have hB_real : (400000 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  let v : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (B : ℝ)))
  have hv4 : Real.sqrt (B : ℝ) = v ^ 4 := by
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hv8 : v ^ 8 = (B : ℝ) := by
    rw [show v ^ 8 = (v ^ 4) ^ 2 by ring, ← hv4, Real.sq_sqrt hB_pos.le]
  have hv5 : 5 < v := by
    by_contra hle; push Not at hle
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 8; norm_num at hp; linarith [hv8, hB_real]
  have hv3 : (125 : ℝ) ≤ v ^ 3 := by
    have h1 := pow_le_pow_left₀ (by norm_num) hv5.le 3; norm_num at h1; exact h1
  have hlogB_le : Real.log (B : ℝ) ≤ 8 * v := by
    rw [← hv8, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < v)]
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  have hlogBp1_le : Real.log ((B : ℝ) + 1) ≤ (1 : ℝ) / 100 * (B : ℝ) := by
    have h1 := Real.log_le_log (by linarith) (by linarith : (B : ℝ) + 1 ≤ 2 * B)
    rw [Real.log_mul (by norm_num) hB_pos.ne'] at h1
    have h8 : 8 * v * 5 ^ 7 ≤ 8 * v ^ 8 := by
      have hv7 := pow_le_pow_left₀ (by norm_num) hv5.le 7; nlinarith [hv5]
    rw [hv8] at h8; linarith [Real.log_two_lt_d9]
  have hsqrt_log_le : 2 * Real.sqrt (B : ℝ) * Real.log (B : ℝ) ≤ (16 : ℝ) / 125 * (B : ℝ) := by
    have hv5_bd : v ^ 5 ≤ (1 / 125 : ℝ) * v ^ 8 := by
      nlinarith [(by positivity : 0 ≤ v ^ 5), hv3]
    rw [hv4]
    linarith [mul_le_mul_of_nonneg_left hlogB_le (by positivity : 0 ≤ 2 * v ^ 4), hv5_bd, hv8]
  refine ⟨?_, ?_⟩
  · have hlog2 : (693 : ℝ) / 1000 * (B : ℝ) ≤ (B : ℝ) * Real.log 2 := by
      nlinarith [Real.log_two_gt_d9]
    linarith [Chebyshev.theta_ge B, hlog2, hlogBp1_le, hsqrt_log_le]
  · have hpi_le := Chebyshev.pi_le_log4_mul_div (by linarith : (1 : ℝ) < (B : ℝ))
    rw [Nat.floor_natCast] at hpi_le
    have hlogB_sq : Real.log (B : ℝ) ≤ Real.sqrt (B : ℝ) := by
      linarith [hlogB_le, hv4, show 8 * v ≤ v ^ 4 by nlinarith [hv5, hv3]]
    have hsqrt_div : Real.sqrt (B : ℝ) ≤ (B : ℝ) / Real.log (B : ℝ) := (le_div_iff₀ hlogB_pos).mpr
      ((mul_le_mul_of_nonneg_left hlogB_sq (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hB_pos.le))
    have hterm1 : Real.log 4 * (B : ℝ) / Real.log (Real.sqrt (B : ℝ)) ≤
        3 * (B : ℝ) / Real.log (B : ℝ) := by
      rw [Real.log_sqrt hB_pos.le, Real.log_four_eq, div_div_eq_mul_div, show
        2 * Real.log 2 * (B : ℝ) * 2 / Real.log (B : ℝ) = (4 * Real.log 2) * (B : ℝ) / Real.log B
        by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [Real.log_two_lt_d9]) hB_pos.le) hlogB_pos.le
    linarith [hpi_le, hterm1, hsqrt_div, show 3 * (B : ℝ) / Real.log (B : ℝ) +
      (B : ℝ) / Real.log (B : ℝ) = 4 * (B : ℝ) / Real.log (B : ℝ) by ring]

private lemma dobrowolski_run_step {α : ℂ} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0)
    (hord : ¬ IsOfFinOrder α) {B t : ℕ} (hB400 : 400000 ≤ B) (ht1 : 1 ≤ t) :
    let d := (minpoly ℤ α).natDegree
    let S := (Nat.primesLE B).filter (fun p ↦ (minpoly ℚ (α ^ p)).natDegree = d)
    (t : ℝ) * ((11 : ℝ) / 20 * (B : ℝ) - 3 * Real.log (d : ℝ)) ≤
      (((t ^ 2 + S.card : ℕ) : ℝ) / 2) * Real.log ((d * (t + S.card) : ℕ) : ℝ) +
        (((t + S.card : ℕ) : ℝ) * ((t : ℝ) + (S.card : ℝ) * (B : ℝ))) *
          ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure := by
  intro d S
  have hdvd :=
    PaperLib.NumberTheory.MahlerMeasure.dobrowolski_confluentVandermonde_inequality (S := S)
      hα hα0 hord
      (fun p hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) ht1
  change (t : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) ≤
      (((t ^ 2 + S.card : ℕ) : ℝ) / 2) * Real.log ((d * (t + S.card) : ℕ) : ℝ) +
        (((t + S.card : ℕ) : ℝ) * ((t : ℝ) + ∑ p ∈ S, (p : ℝ))) *
          ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure at hdvd
  have hbad : ∑ p ∈ (Nat.primesLE B).filter (fun p ↦ ¬(minpoly ℚ (α ^ p)).natDegree = d),
      Real.log (p : ℝ) ≤ 3 * Real.log (d : ℝ) :=
    by convert dobrowolski_bad_primes_sum_log_le hα hα0 B
  have hsplit := Finset.sum_filter_add_sum_filter_not (Nat.primesLE B)
    (fun p ↦ (minpoly ℚ (α ^ p)).natDegree = d) (fun p ↦ Real.log (p : ℝ))
  rw [← Chebyshev.theta_eq_sum_primesLE_log B] at hsplit
  have hS_sum_p : ∑ p ∈ S, (p : ℝ) ≤ (S.card : ℝ) * (B : ℝ) := (Finset.sum_le_sum fun p hp ↦
    Nat.cast_le.mpr (Nat.le_of_mem_primesLE (Finset.mem_filter.mp hp).1)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])
  have hLHS := mul_le_mul_of_nonneg_left (by linarith [(chebyshev_bounds_of_ge_400000 hB400).1] :
    (11 : ℝ) / 20 * B - 3 * Real.log (d : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ)) (Nat.cast_nonneg t)
  have hRHS := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (t : ℝ)) hS_sum_p) (Nat.cast_nonneg (t + S.card)))
    (logMahlerMeasure_minpoly_nonneg hα)
  linarith [hdvd, hLHS, hRHS]

private lemma dobrowolski_large_d_bound {α : ℂ} (hα : IsIntegral ℤ α) (hα0 : α ≠ 0)
    (hord : ¬ IsOfFinOrder α) (hL_le : 55 < Real.log ((minpoly ℤ α).natDegree : ℝ)) :
    (1 / 10 ^ 9 : ℝ) * (Real.log (Real.log ((minpoly ℤ α).natDegree : ℝ)) /
        Real.log ((minpoly ℤ α).natDegree : ℝ)) ^ 3 ≤
      ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure := by
  let d := (minpoly ℤ α).natDegree; let L : ℝ := Real.log (d : ℝ); let LL : ℝ := Real.log L
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    have ha := minpoly.aeval ℤ α
    rw [Polynomial.eq_one_of_monic_natDegree_zero (minpoly.monic hα) hd0, map_one] at ha
    exact one_ne_zero ha
  have hd_pos_R : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hLL_gt4 : 4 < LL := by
    have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2719 / 1000)
      (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
    exact (Real.log_exp 4 ▸ Real.log_lt_log (Real.exp_pos 4) (by linarith : Real.exp 4 < 55)).trans
      (Real.log_lt_log (by norm_num : (0 : ℝ) < 55) hL_le)
  have hLL_pos : 0 < LL := by linarith
  have hL_div_LL : 5 < L / LL := by
    let u := Real.sqrt (Real.sqrt L); have hu4 : u ^ 4 = L := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
    have hu_gt : 272 / 100 < u := by
      by_contra hle; push Not at hle
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 4; norm_num at hpow; linarith
    have hLL_le_4u : LL ≤ 4 * u := by
      have h1 : LL = 4 * Real.log u := by dsimp [LL]; rw [← hu4, Real.log_pow]; norm_num
      linarith [h1, Real.log_le_sub_one_of_pos (by linarith : 0 < u)]
    have hu3 : (20 : ℝ) < u ^ 3 := by
      have h1 := pow_lt_pow_left₀ hu_gt (by norm_num) (by norm_num : 3 ≠ 0)
      norm_num at h1; linarith
    rw [lt_div_iff₀ hLL_pos, ← hu4]; nlinarith [hu_gt, hLL_le_4u]
  have h5LL : 5 * LL < L := (lt_div_iff₀ hLL_pos).mp hL_div_LL
  let t : ℕ := Nat.ceil (60 * L / LL); let B : ℕ := Nat.ceil (1600 * L ^ 2 / LL)
  have hB_ge : 1600 * L ^ 2 / LL ≤ (B : ℝ) := Nat.le_ceil _
  have hB_400 : 400000 ≤ B := Nat.le_of_lt (by exact_mod_cast (by
    nlinarith [hL_le, hL_div_LL, hB_ge, show 1600 * L * (L / LL) = 1600 * L ^ 2 / LL by ring] :
      (400000 : ℝ) < B))
  have ht_ge : 60 * L / LL ≤ (t : ℝ) := Nat.le_ceil _
  have ht1 : 1 ≤ t := Nat.succ_le_of_lt (by
    exact_mod_cast (by positivity : (0 : ℝ) < 60 * L / LL).trans_le ht_ge)
  have ht_le : (t : ℝ) ≤ 61 * L / LL := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 60 * L / LL), show 1 ≤ L / LL by linarith,
      show 60 * L / LL + L / LL = 61 * L / LL by ring]
  have hB_le : (B : ℝ) ≤ 1601 * L ^ 2 / LL := by
    have h2 : 1 ≤ L ^ 2 / LL := by rw [show L ^ 2 / LL = L * (L / LL) by ring]; nlinarith
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1600 * L ^ 2 / LL),
      show 1600 * L ^ 2 / LL + L ^ 2 / LL = 1601 * L ^ 2 / LL by ring]
  have hdob := dobrowolski_run_step hα hα0 hord hB_400 ht1
  let S := (Nat.primesLE B).filter (fun p ↦ (minpoly ℚ (α ^ p)).natDegree = d)
  have hS_card_le : (S.card : ℝ) ≤ 6404 * L ^ 2 / LL ^ 2 := by
    have hlogB_ge : LL ≤ Real.log (B : ℝ) := Real.log_le_log (by linarith) (by
      rw [show 1600 * L ^ 2 / LL = 1600 * L * (L / LL) by ring] at hB_ge; nlinarith)
    have h1 : (S.card : ℝ) ≤ (Nat.primeCounting B : ℝ) := by
      dsimp [S]; rw [← Nat.primesLE_card_eq_primeCounting]; exact_mod_cast Finset.card_filter_le _ _
    have h3 : 4 * (B : ℝ) / Real.log (B : ℝ) ≤ 4 * (1601 * L ^ 2 / LL) / LL :=
      (div_le_div_of_nonneg_right (by linarith) (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hLL_pos hlogB_ge)
    linarith [(chebyshev_bounds_of_ge_400000 hB_400).2,
      show 4 * (1601 * L ^ 2 / LL) / LL = 6404 * L ^ 2 / LL ^ 2 by field_simp [hLL_pos.ne']; ring]
  have hlogN_le : Real.log ((d * (t + S.card) : ℕ) : ℝ) ≤ (8 : ℝ) / 5 * L := by
    push_cast; rw [Real.log_mul hd_pos_R.ne' (by positivity)]
    have hts_bd : (t : ℝ) + (S.card : ℝ) ≤ 6465 * L ^ 2 := by
      have h1 : (t : ℝ) ≤ 61 * L := ht_le.trans (div_le_self (by positivity) (by linarith))
      have h2 : (S.card : ℝ) ≤ 6404 * L ^ 2 :=
        hS_card_le.trans (div_le_self (by positivity) (one_le_pow₀ (n := 2) (by linarith)))
      nlinarith [le_self_pow₀ (by linarith : 1 ≤ L) (by norm_num : 2 ≠ 0)]
    have hlog6465 : Real.log 6465 ≤ 9 := (Real.log_lt_log (by norm_num) (by
      have h1 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] :
        (2718 / 1000 : ℝ) < Real.exp 1) (by norm_num) (by norm_num : 9 ≠ 0)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1; linarith)).le.trans_eq (Real.log_exp 9)
    have hlog_ts := Real.log_le_log (by positivity) hts_bd
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (by linarith)), Real.log_pow,
      Nat.cast_ofNat, show Real.log L = LL from rfl] at hlog_ts
    rw [show Real.log (d : ℝ) = L from rfl]; linarith [hL_le, h5LL, hlog6465, hlog_ts]
  have hLHS_ge : 48000 * L ^ 3 / LL ^ 2 ≤ (t : ℝ) * ((11 : ℝ) / 20 * (B : ℝ) - 3 * L) := by
    have h3L : 3 * L ≤ (1 : ℝ) / 20 * (B : ℝ) := by
      rw [show 1600 * L ^ 2 / LL = 1600 * L * (L / LL) by ring] at hB_ge; nlinarith
    calc 48000 * L ^ 3 / LL ^ 2 = (60 * L / LL) * (800 * L ^ 2 / LL) := by
          field_simp [hLL_pos.ne']; ring
      _ ≤ (t : ℝ) * (800 * L ^ 2 / LL) := mul_le_mul_of_nonneg_right ht_ge (by positivity)
      _ ≤ (t : ℝ) * ((11 : ℝ) / 20 * (B : ℝ) - 3 * L) := mul_le_mul_of_nonneg_left
        (by linarith [show (1 : ℝ) / 2 * (1600 * L ^ 2 / LL) = 800 * L ^ 2 / LL by ring])
        (Nat.cast_nonneg _)
  have hquad_N : (((t ^ 2 + S.card : ℕ) : ℝ) / 2) * Real.log ((d * (t + S.card) : ℕ) : ℝ) ≤
      8100 * L ^ 3 / LL ^ 2 := by
    have ht2 := (pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 2).trans_eq
      (by field_simp [hLL_pos.ne']; ring : (61 * L / LL) ^ 2 = 3721 * L ^ 2 / LL ^ 2)
    have h_half : (((t ^ 2 + S.card : ℕ) : ℝ) / 2) ≤ (50625 / 10) * L ^ 2 / LL ^ 2 := by
      push_cast; linarith [ht2, hS_card_le, show (3721 * L ^ 2 / LL ^ 2 +
        6404 * L ^ 2 / LL ^ 2) / 2 = (50625 / 10) * L ^ 2 / LL ^ 2 by ring]
    have hpos : (1 : ℝ) ≤ ((d * (t + S.card) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hd_pos (Nat.add_pos_left ht1 S.card))
    exact (mul_le_mul h_half hlogN_le (Real.log_nonneg hpos) (by positivity)).trans_eq
      (by field_simp [hLL_pos.ne']; ring)
  have hcoef_M : (((t + S.card : ℕ) : ℝ) * ((t : ℝ) + (S.card : ℝ) * (B : ℝ))) ≤
      7 * 10 ^ 10 * L ^ 6 / LL ^ 5 := by
    push_cast; have hL1 : 1 ≤ L / LL := by linarith
    have hL2 : 1 ≤ L ^ 2 / LL := by rw [show L ^ 2 / LL = L * (L / LL) by ring]; nlinarith
    have ht_sq : (t : ℝ) ≤ 61 * L ^ 2 / LL ^ 2 := (ht_le.trans
      (le_mul_of_one_le_right (by positivity) hL1)).trans_eq (by field_simp [hLL_pos.ne'])
    have ht_4 : (t : ℝ) ≤ 61 * L ^ 4 / LL ^ 3 := (ht_le.trans (le_mul_of_one_le_right
      (by positivity) (by nlinarith : 1 ≤ L ^ 2 / LL * (L / LL)))).trans_eq
      (by field_simp [hLL_pos.ne'])
    have hSB_le : (S.card : ℝ) * (B : ℝ) ≤ 10252804 * L ^ 4 / LL ^ 3 :=
      (mul_le_mul hS_card_le hB_le (Nat.cast_nonneg _) (by positivity)).trans_eq
        (by field_simp [hLL_pos.ne']; ring)
    calc ((t : ℝ) + (S.card : ℝ)) * ((t : ℝ) + (S.card : ℝ) * (B : ℝ))
        ≤ (6465 * L ^ 2 / LL ^ 2) * (10252865 * L ^ 4 / LL ^ 3) := mul_le_mul
          (by linarith [ht_sq, hS_card_le, show 61 * L ^ 2 / LL ^ 2 +
            6404 * L ^ 2 / LL ^ 2 = 6465 * L ^ 2 / LL ^ 2 by ring])
          (by linarith [ht_4, hSB_le, show 61 * L ^ 4 / LL ^ 3 +
            10252804 * L ^ 4 / LL ^ 3 = 10252865 * L ^ 4 / LL ^ 3 by ring])
          (by positivity) (by positivity)
      _ = (6465 * 10252865) * L ^ 6 / LL ^ 5 := by field_simp [hLL_pos.ne']
      _ ≤ 7 * 10 ^ 10 * L ^ 6 / LL ^ 5 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hM_ge : (39900 / (7 * 10 ^ 10) : ℝ) * (LL / L) ^ 3 ≤
      ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 7 * 10 ^ 10 * L ^ 6 / LL ^ 5)
    calc (39900 / (7 * 10 ^ 10) : ℝ) * (LL / L) ^ 3 * (7 * 10 ^ 10 * L ^ 6 / LL ^ 5)
        = 39900 * L ^ 3 / LL ^ 2 := by field_simp [hLL_pos.ne', (by linarith : L ≠ 0)]
      _ ≤ ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure *
          (7 * 10 ^ 10 * L ^ 6 / LL ^ 5) := by
          linarith [hdob, hLHS_ge, hquad_N, mul_le_mul_of_nonneg_right hcoef_M
            (logMahlerMeasure_minpoly_nonneg hα), show 48000 * L ^ 3 / LL ^ 2 -
            8100 * L ^ 3 / LL ^ 2 = 39900 * L ^ 3 / LL ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 10 ^ 9 : ℝ) ≤ 39900 / (7 * 10 ^ 10))
    (pow_nonneg (div_nonneg hLL_pos.le (by linarith)) 3)).trans hM_ge

/-- **Dobrowolski's theorem (1979)**: there exists an absolute constant `c > 0` (here
`c = 1 / 10^9`) such that every nonzero algebraic integer `α : ℂ` of infinite multiplicative order
and degree `d = (minpoly ℤ α).natDegree ≥ 3` satisfies
`c * (Real.log (Real.log d) / Real.log d) ^ 3 ≤`
`((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure`. -/
theorem dobrowolski_mahlerMeasure_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {α : ℂ}, IsIntegral ℤ α → α ≠ 0 → ¬ IsOfFinOrder α →
        3 ≤ (minpoly ℤ α).natDegree →
        c * (Real.log (Real.log (minpoly ℤ α).natDegree) /
          Real.log (minpoly ℤ α).natDegree) ^ 3 ≤
          ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure := by
  refine ⟨1 / 10 ^ 9, by positivity, fun {α} hα hα0 hord hd3 ↦ ?_⟩
  by_cases hL_le : Real.log ((minpoly ℤ α).natDegree : ℝ) ≤ 55
  · let d := (minpoly ℤ α).natDegree; let L : ℝ := Real.log (d : ℝ); let LL : ℝ := Real.log L
    have hd_pos_R : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hL_gt1 : 1 < L := by
      linarith [Real.log_le_log (by norm_num) (by exact_mod_cast hd3 : (3 : ℝ) ≤ d),
        Real.log_three_gt_d9]
    have hLL_pos : 0 < LL := Real.log_pos hL_gt1
    have hLL_lt_L : LL < L := (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
    let B : ℕ := 400000; let t : ℕ := 500
    have hdob := dobrowolski_run_step hα hα0 hord (B := B) (t := t) (le_refl _) (by norm_num)
    let S := (Nat.primesLE B).filter (fun p ↦ (minpoly ℚ (α ^ p)).natDegree = d)
    change (t : ℝ) * ((11 : ℝ) / 20 * (B : ℝ) - 3 * Real.log (d : ℝ)) ≤
      (((t ^ 2 + S.card : ℕ) : ℝ) / 2) * Real.log ((d * (t + S.card) : ℕ) : ℝ) +
        (((t + S.card : ℕ) : ℝ) * ((t : ℝ) + (S.card : ℝ) * (B : ℝ))) *
          ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure at hdob
    have hS_real : (S.card : ℝ) ≤ (400000 : ℝ) := by
      dsimp [S]; exact_mod_cast (Finset.card_filter_le _ _).trans ((Finset.card_le_card fun p hp ↦
        Finset.mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,
          Nat.le_of_mem_primesLE hp⟩).trans_eq (by rw [Nat.card_Ioc, Nat.sub_zero]))
    have ht_val : (t : ℝ) = 500 := by norm_num [t]
    have hlog_N : Real.log ((d * (t + S.card) : ℕ) : ℝ) ≤ 69 := by
      push_cast; rw [Real.log_mul hd_pos_R.ne' (by positivity)]
      have h1 := (Real.log_le_log (by positivity : (0 : ℝ) < (t : ℝ) + (S.card : ℝ))
        (by linarith : (t : ℝ) + (S.card : ℝ) ≤ (2 : ℝ) ^ 20)).trans_eq
        (by rw [Real.log_pow, Nat.cast_ofNat])
      linarith [hL_le, h1, Real.log_two_lt_d9]
    have h_quad_N : (((t ^ 2 + S.card : ℕ) : ℝ) / 2) * Real.log ((d * (t + S.card) : ℕ) : ℝ) ≤
        22425000 := by
      have ht2 : (t : ℝ) ^ 2 = 250000 := by norm_num [t]
      have h1 : (((t ^ 2 + S.card : ℕ) : ℝ) / 2) ≤ 325000 := by push_cast; linarith
      have h2 : (1 : ℝ) ≤ ((d * (t + S.card) : ℕ) : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by dsimp [t]; omega))
      linarith [mul_le_mul h1 hlog_N (Real.log_nonneg h2) (by norm_num)]
    have hLHS_ge : (109917500 : ℝ) ≤
        (t : ℝ) * ((11 : ℝ) / 20 * (B : ℝ) - 3 * Real.log (d : ℝ)) := by
      rw [ht_val, show (B : ℝ) = 400000 by norm_num [B]]
      change _ ≤ 500 * ((11 : ℝ) / 20 * 400000 - 3 * L); linarith
    have hcoef_M : (((t + S.card : ℕ) : ℝ) * ((t : ℝ) + (S.card : ℝ) * (B : ℝ))) ≤
        65000000000000000 := by
      push_cast; rw [ht_val, show (B : ℝ) = 400000 by norm_num [B]]
      nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ _)]
    have hM_ge : (1 : ℝ) / 10 ^ 9 ≤ ((minpoly ℤ α).map (Int.castRingHom ℂ)).logMahlerMeasure := by
      have h87 := hLHS_ge.trans (hdob.trans (add_le_add h_quad_N
        (mul_le_mul_of_nonneg_right hcoef_M (logMahlerMeasure_minpoly_nonneg hα))))
      linarith [h87, show (1 : ℝ) / 10 ^ 9 = 1 / 1000000000 by norm_num]
    exact ((mul_le_mul_of_nonneg_left (pow_le_one₀ (div_nonneg hLL_pos.le (by linarith))
      ((div_le_one (by linarith)).mpr hLL_lt_L.le))
        (by positivity)).trans_eq (mul_one _)).trans hM_ge
  · exact dobrowolski_large_d_bound hα hα0 hord (lt_of_not_ge hL_le)

/-! ### Section 5: Smyth's Nonreciprocal Lower Bound and Lehmer's Decic Witness -/

private noncomputable def unitCircleMapOfHolo {r₁ : ℝ} (hr₁ : 1 < r₁)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r₁)) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun θ ↦ f (AddCircle.toCircle θ : ℂ),
    hf.continuousOn.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
      fun θ ↦ mem_ball_zero_iff.mpr (by rw [Circle.norm_coe]; exact hr₁)⟩

private lemma holo_unitAddCircle_fourierCoeff {r₁ : ℝ} (hr₁ : 1 < r₁)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r₁)) (a : ℕ → ℝ)
    (ha : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = (a n : ℂ)) (i : ℤ) :
    fourierCoeff (ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ
      (unitCircleMapOfHolo hr₁ hf) : AddCircle (1 : ℝ) → ℂ) i =
      match i with | Int.ofNat n => (a n : ℂ) | Int.negSucc _ => 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeff_toLp (unitCircleMapOfHolo hr₁ hf) i]
  let c : ℤ → ℂ := fun j ↦ match j with | Int.ofNat n => (a n : ℂ) | Int.negSucc _ => 0
  have hpow : ∀ (θ : AddCircle 1) (n : ℕ),
      (AddCircle.toCircle θ : ℂ) ^ n = fourier (T := 1) (n : ℤ) θ := fun θ n ↦ by
    induction n with
    | zero => simp | succ n ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add, fourier_one]
  have hhas : ∀ θ : AddCircle (1 : ℝ),
      HasSum (fun j : ℤ ↦ fourier (T := 1) j θ • c j) (unitCircleMapOfHolo hr₁ hf θ) := fun θ ↦ by
    have hz : (AddCircle.toCircle θ : ℂ) ∈ ball (0 : ℂ) r₁ :=
      mem_ball_zero_iff.mpr (by rw [Circle.norm_coe]; exact hr₁)
    have hnat : HasSum (fun n : ℕ ↦ fourier (T := 1) (n : ℤ) θ • c (Int.ofNat n))
        (unitCircleMapOfHolo hr₁ hf θ) :=
      (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ by
        rw [sub_zero]; change (fourier (T := 1) (n : ℤ) θ : ℂ) * (a n : ℂ) =
          (n.factorial : ℂ)⁻¹ * ((AddCircle.toCircle θ : ℂ) ^ n * iteratedDeriv n f 0)
        rw [hpow θ n, ← ha n]; ring
    exact (Int.ofNat_injective.hasSum_iff (f := fun j : ℤ ↦ fourier (T := 1) j θ • c j)
      fun j hj ↦ by cases j with
        | ofNat n => exact absurd ⟨n, rfl⟩ hj | negSucc _ => simp [c]).mp hnat
  exact congrFun (fourierCoeff_eq_of_hasSum hhas) i

private lemma tsum_sq_split_one_le_compl {a : ℕ → ℝ} {S : Finset ℕ}
    (hs : Summable fun n : ℕ ↦ a n ^ 2) {f : ℕ → ℕ} (r₀ : ℕ)
    (hsf : Summable fun r : ℕ ↦ a (f r) ^ 2)
    (hf_inj : ∀ r₁ r₂, r₁ ≠ r₀ → r₂ ≠ r₀ → f r₁ = f r₂ → r₁ = r₂)
    (hf_mem : ∀ r, r ≠ r₀ → f r ∉ S) :
    (∑' r : ℕ, a (f r) ^ 2) ≤ a (f r₀) ^ 2 + ∑' n : ↥(S : Set ℕ)ᶜ, a n ^ 2 := by
  have hsp := hsf.sum_add_tsum_compl (s := ({r₀} : Finset ℕ)); rw [Finset.sum_singleton] at hsp
  let inj : ↥((({r₀} : Finset ℕ) : Set ℕ)ᶜ) → ↥((S : Set ℕ)ᶜ) :=
    fun r ↦ ⟨f r.1, hf_mem r.1 (fun h ↦ r.2 (by simp [h]))⟩
  have hinj : Function.Injective inj := fun r₁ r₂ h ↦ Subtype.ext
    (hf_inj r₁.1 r₂.1 (fun h1 ↦ r₁.2 (by simp [h1])) (fun h2 ↦ r₂.2 (by simp [h2]))
      (congrArg Subtype.val h))
  have hcomp : (∑' r : ↥((({r₀} : Finset ℕ) : Set ℕ)ᶜ), a (f r.1) ^ 2) ≤
      ∑' n : ↥((S : Set ℕ)ᶜ), a n.1 ^ 2 :=
    ((hs.subtype _).comp_injective hinj).tsum_le_tsum_of_inj inj hinj
      (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) (hs.subtype _)
  exact hsp.symm.trans_le (add_le_add_right hcomp _)

private lemma smyth_caseTwo_contradiction {c r₁ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc_cube : 1 < c ^ 3 + c ^ 2) (hr₁ : 1 < r₁)
    {φ₁ φ₂ : ℂ → ℂ} {k l : ℕ} {e : ℕ → ℤ} (hk : 1 ≤ k) (hkl : k < l) (hl2k : l < 2 * k)
    (hφ₁_d : DifferentiableOn ℂ φ₁ (ball 0 r₁)) (hφ₂_d : DifferentiableOn ℂ φ₂ (ball 0 r₁))
    (hφ₁_0 : φ₁ 0 = 0) (hφ₂_0 : φ₂ 0 = 0)
    (hφ_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖φ₁ z‖ = 1 ∧ ‖φ₂ z‖ = 1)
    (hφ_im : ∀ i : ℕ, (iteratedDeriv i φ₁ 0).im = 0 ∧ (iteratedDeriv i φ₂ 0).im = 0)
    (he0 : e 0 = 1) (he_lt : ∀ j, 1 ≤ j → j < k → e j = 0) (hek : e k = -1)
    (he_mid : ∀ j, k < j → j < l → e j = 0) (hel : e l ≠ 0)
    (hps_id : ((1 - c ^ 2 : ℂ) •
        ((PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₁ 0) -
          (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₂ 0))) =
      ((PowerSeries.mk e).map (Int.castRingHom ℂ) - 1) *
        (1 + (c : ℂ) • (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₁ 0)) *
        (PowerSeries.C (c : ℂ) +
          (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₂ 0))) :
    False := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let Φ_holo : ℂ → ℂ := fun z ↦ (φ₁ z + φ₂ z) / 2; let H_holo : ℂ → ℂ := fun z ↦ (φ₁ z - φ₂ z) / 2
  have hΦ_d : DifferentiableOn ℂ Φ_holo (ball 0 r₁) := (hφ₁_d.add hφ₂_d).div_const 2
  have hH_d : DifferentiableOn ℂ H_holo (ball 0 r₁) := (hφ₁_d.sub hφ₂_d).div_const 2
  let d₁ : ℕ → ℝ := fun n ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ₁ 0).re
  let d₂ : ℕ → ℝ := fun n ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ₂ 0).re
  let φ_seq : ℕ → ℝ := fun n ↦ (d₁ n + d₂ n) / 2; let η_seq : ℕ → ℝ := fun n ↦ (d₁ n - d₂ n) / 2
  have hcd : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball 0 r₁) → ∀ n : ℕ, ContDiffAt ℂ n f 0 :=
    fun hf n ↦ (hf.contDiffOn isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith)))
  have hre_coeff : ∀ (s : ℝ) (f : ℂ → ℂ), (∀ z, f z = (φ₁ z + (s : ℂ) * φ₂ z) / 2) →
      ∀ n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = (((d₁ n + s * d₂ n) / 2 : ℝ) : ℂ) :=
    fun s f hf_eq n ↦ by
      have hiter : iteratedDeriv n f 0 =
          (iteratedDeriv n φ₁ 0 + (s : ℂ) * iteratedDeriv n φ₂ 0) / 2 := by
        rw [show f = fun z ↦ (φ₁ z + (s : ℂ) * φ₂ z) / 2 from funext hf_eq,
          iteratedDeriv_div_const, iteratedDeriv_fun_add (hcd hφ₁_d n)
            (contDiffAt_const.mul (hcd hφ₂_d n)), iteratedDeriv_const_mul_field]
      refine Complex.ext ?_ ?_
      · rw [hiter, show (n.factorial : ℂ)⁻¹ * ((iteratedDeriv n φ₁ 0 + (s : ℂ) *
          iteratedDeriv n φ₂ 0) / 2) = ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ₁ 0 + (s : ℂ) *
          ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ₂ 0)) / 2 from by ring]; simp [d₁, d₂]
      · rw [hiter, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
        simp [(hφ_im n).1, (hφ_im n).2]
  have hd10 : d₁ 0 = 0 := (by simp [d₁, hφ₁_0]); have hd20 : d₂ 0 = 0 := (by simp [d₂, hφ₂_0])
  have hφ0_seq : φ_seq 0 = 0 := by simp [φ_seq, hd10, hd20]
  have hd_ps_re : ∀ n : ℕ,
      PowerSeries.coeff n (PowerSeries.mk fun m ↦ ((m.factorial : ℂ)⁻¹) * iteratedDeriv m φ₁ 0) =
        (d₁ n : ℂ) ∧
      PowerSeries.coeff n (PowerSeries.mk fun m ↦ ((m.factorial : ℂ)⁻¹) * iteratedDeriv m φ₂ 0) =
        (d₂ n : ℂ) := fun n ↦ ⟨by
    rw [PowerSeries.coeff_mk]; exact Complex.ext rfl
      (by simp [d₁, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, (hφ_im n).1]), by
    rw [PowerSeries.coeff_mk]; exact Complex.ext rfl
      (by simp [d₂, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, (hφ_im n).2])⟩
  let E_ps : PowerSeries ℂ := (PowerSeries.mk e).map (Int.castRingHom ℂ) - 1
  let A_ps : PowerSeries ℂ :=
    1 + (c : ℂ) • (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₁ 0)
  let B_ps : PowerSeries ℂ :=
    PowerSeries.C (c : ℂ) + (PowerSeries.mk fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n φ₂ 0)
  have hE_coeff : ∀ j : ℕ, E_ps.coeff j = if j = 0 then 0 else (e j : ℂ) := fun j ↦ by
    dsimp [E_ps]; rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      eq_intCast]; rcases eq_or_ne j 0 with rfl | hj0 <;> simp [*]
  have hE_lt : ∀ j : ℕ, j < k → E_ps.coeff j = 0 := fun j hj ↦ by
    rw [hE_coeff]; rcases eq_or_ne j 0 with rfl | h0; · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, he_lt j (Nat.pos_of_ne_zero h0) hj]; simp
  have hE_k : E_ps.coeff k = -1 := by
    rw [hE_coeff, ite_eq_right_iff.mpr fun _ ↦ by omega, hek]; simp
  have hE_mid : ∀ j : ℕ, k < j → j < l → E_ps.coeff j = 0 := fun j h1 h2 ↦ by
    rw [hE_coeff, ite_eq_right_iff.mpr fun _ ↦ by omega, he_mid j h1 h2]; simp
  have hE_l : E_ps.coeff l = (e l : ℂ) := by rw [hE_coeff, ite_eq_right_iff.mpr fun _ ↦ by omega]
  have hA_coeff : ∀ j : ℕ, A_ps.coeff j = (if j = 0 then 1 else 0) + (c : ℂ) * (d₁ j : ℂ) :=
    fun j ↦ by dsimp only [A_ps]; rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_smul,
      smul_eq_mul, (hd_ps_re j).1]
  have hB_coeff : ∀ j : ℕ, B_ps.coeff j = (if j = 0 then (c : ℂ) else 0) + (d₂ j : ℂ) :=
    fun j ↦ by dsimp [B_ps]; rw [map_add, PowerSeries.coeff_C, (hd_ps_re j).2]
  have hAB_0 : (A_ps * B_ps).coeff 0 = (c : ℂ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hA_coeff 0, hB_coeff 0]; simp [hd10, hd20]
  have h_coeff_rel : ∀ n : ℕ, (2 * (1 - c ^ 2) * η_seq n : ℂ) =
      ∑ j ∈ Finset.range (n + 1), E_ps.coeff j * (A_ps * B_ps).coeff (n - j) := fun n ↦ by
    have hn_C := congrArg (PowerSeries.coeff n) hps_id
    rw [PowerSeries.coeff_smul, map_sub, smul_eq_mul, (hd_ps_re n).1, (hd_ps_re n).2,
      mul_assoc] at hn_C
    change _ = (E_ps * (A_ps * B_ps)).coeff n at hn_C
    rw [show (2 * (1 - c ^ 2) * η_seq n : ℂ) = (1 - (c : ℂ) ^ 2) * ((d₁ n : ℂ) - (d₂ n : ℂ)) by
      push_cast [η_seq]; ring, hn_C, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ E_ps.coeff x * (A_ps * B_ps).coeff y)]
  have h1c2 : 1 - c ^ 2 ≠ 0 := by nlinarith
  have hη_lt : ∀ n : ℕ, n < k → η_seq n = 0 ∧ d₁ n = φ_seq n ∧ d₂ n = φ_seq n := fun n hn ↦ by
    have hC := h_coeff_rel n; rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [hE_lt j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hn), zero_mul]] at hC
    have hR : 2 * (1 - c ^ 2) * η_seq n = 0 :=
      Complex.ofReal_injective (by push_cast; exact hC)
    have hη0 : η_seq n = 0 := (mul_eq_zero.mp hR).resolve_left (by nlinarith)
    refine ⟨hη0, ?_, ?_⟩ <;> dsimp [φ_seq, η_seq] at * <;> linarith
  have hη_k : η_seq k = -(c / (1 - c ^ 2)) / 2 := by
    have hC := h_coeff_rel k; rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
      rw [hE_lt j (Finset.mem_range.mp hj), zero_mul], zero_add, Nat.sub_self, hE_k, hAB_0] at hC
    have hR : 2 * (1 - c ^ 2) * η_seq k = -c := Complex.ofReal_injective (by simpa using hC)
    field_simp [h1c2]; linarith
  have hη_l : 2 * (1 - c ^ 2) * η_seq l = (e l : ℝ) * c - (1 + c ^ 2) * φ_seq (l - k) -
      c * ∑ i ∈ Finset.Ico 1 (l - k), φ_seq i * φ_seq (l - k - i) := by
    have hC := h_coeff_rel l; rw [Finset.sum_range_succ, Nat.sub_self, hE_l, hAB_0] at hC
    have hsum_l : (∑ j ∈ Finset.range l, E_ps.coeff j * (A_ps * B_ps).coeff (l - j)) =
        -(A_ps * B_ps).coeff (l - k) := by
      rw [Finset.sum_eq_single k (fun j hj hjk ↦ by
        have hjl := Finset.mem_range.mp hj; rcases lt_or_gt_of_ne hjk with hlt | hgt
        · rw [hE_lt j hlt, zero_mul]
        · rw [hE_mid j hgt hjl, zero_mul]) (fun hm ↦ (hm (Finset.mem_range.mpr hkl)).elim),
        hE_k, neg_one_mul]
    let m₀ := l - k; have hm₀_pos : 0 < m₀ := (by omega); have hm₀_lt : m₀ < k := by omega
    have hAB_m₀ : (A_ps * B_ps).coeff m₀ = ((1 + c ^ 2) * φ_seq m₀ +
        c * ∑ i ∈ Finset.Ico 1 m₀, φ_seq i * φ_seq (m₀ - i) : ℝ) := by
      have hmid_eq : (∑ i ∈ Finset.Ico 1 m₀, A_ps.coeff i * B_ps.coeff (m₀ - i)) =
          ((c * ∑ i ∈ Finset.Ico 1 m₀, φ_seq i * φ_seq (m₀ - i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi_mem := Finset.mem_Ico.mp hi
        rw [hA_coeff i, hB_coeff (m₀ - i), ite_eq_right_iff.mpr fun _ ↦ by omega,
          ite_eq_right_iff.mpr fun _ ↦ by omega, zero_add, zero_add,
          (hη_lt i (by omega)).2.1, (hη_lt (m₀ - i) (by omega)).2.2]; push_cast; ring
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y ↦ A_ps.coeff x * B_ps.coeff y), Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot hm₀_pos, Nat.sub_self, Nat.sub_zero,
        show A_ps.coeff 0 = 1 by rw [hA_coeff 0, hd10]; simp,
        show B_ps.coeff 0 = (c : ℂ) by rw [hB_coeff 0, hd20]; simp,
        show A_ps.coeff m₀ = (c : ℂ) * (φ_seq m₀ : ℂ) by rw [hA_coeff m₀,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm₀_pos.ne', (hη_lt m₀ hm₀_lt).2.1, zero_add],
        show B_ps.coeff m₀ = (φ_seq m₀ : ℂ) by rw [hB_coeff m₀,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm₀_pos.ne', (hη_lt m₀ hm₀_lt).2.2, zero_add],
        hmid_eq]; push_cast; ring
    rw [hsum_l, hAB_m₀] at hC
    have hR : 2 * (1 - c ^ 2) * η_seq l = -((1 + c ^ 2) * φ_seq (l - k) +
        c * ∑ i ∈ Finset.Ico 1 (l - k), φ_seq i * φ_seq (l - k - i)) + (e l : ℝ) * c :=
      Complex.ofReal_injective (by dsimp only [m₀] at hC; push_cast at hC ⊢; exact hC)
    linarith [hR]
  let x : ℝ := |φ_seq (l - k)|; let y : ℝ := |φ_seq (3 * k - l)|
  let z : ℝ := |η_seq l|; let s : ℝ := ∑ i ∈ Finset.Ico 1 (l - k), φ_seq i ^ 2
  have hL_ineq : c - (1 + c ^ 2) * x - c * s ≤ 2 * (1 - c ^ 2) * z := by
    have hsum_le : |∑ i ∈ Finset.Ico 1 (l - k), φ_seq i * φ_seq (l - k - i)| ≤ s := by
      have hrev : ∑ i ∈ Finset.Ico 1 (l - k), φ_seq (l - k - i) ^ 2 = s := Finset.sum_bij
        (fun i _ ↦ l - k - i) (fun i hi ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega))
        (fun _ h₁ _ h₂ h ↦ by rw [Finset.mem_Ico] at h₁ h₂; omega) (fun j hj ↦ ⟨l - k - j,
          Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega),
          by rw [Finset.mem_Ico] at hj; omega⟩) (fun _ _ ↦ rfl)
      calc |∑ i ∈ Finset.Ico 1 (l - k), φ_seq i * φ_seq (l - k - i)|
          ≤ ∑ i ∈ Finset.Ico 1 (l - k), |φ_seq i * φ_seq (l - k - i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Ico 1 (l - k), (φ_seq i ^ 2 + φ_seq (l - k - i) ^ 2) / 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]; linarith [two_mul_le_add_sq |φ_seq i| |φ_seq (l - k - i)|,
                sq_abs (φ_seq i), sq_abs (φ_seq (l - k - i))]
        _ = s := by rw [← Finset.sum_div, Finset.sum_add_distrib, hrev]; ring
    have htri : c ≤ |(e l : ℝ)| * c :=
      le_mul_of_one_le_left hc0.le (by exact_mod_cast Int.one_le_abs hel)
    have htri2 : |(e l : ℝ)| * c ≤ 2 * (1 - c ^ 2) * z + (1 + c ^ 2) * x +
        c * |∑ i ∈ Finset.Ico 1 (l - k), φ_seq i * φ_seq (l - k - i)| := by
      have h1 : |(e l : ℝ) * c| ≤ |2 * (1 - c ^ 2) * η_seq l| + |(1 + c ^ 2) * φ_seq (l - k)| +
          |c * ∑ i ∈ Finset.Ico 1 (l - k), φ_seq i * φ_seq (l - k - i)| := by
        rw [show (e l : ℝ) * c = 2 * (1 - c ^ 2) * η_seq l + (1 + c ^ 2) * φ_seq (l - k) +
            c * ∑ i ∈ Finset.Ico 1 (l - k), φ_seq i * φ_seq (l - k - i) by linarith [hη_l]]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 2 * (1 - c ^ 2)),
        abs_of_nonneg (by positivity : 0 ≤ 1 + c ^ 2), abs_of_pos hc0] at h1; exact h1
    linarith [htri, htri2, mul_le_mul_of_nonneg_left hsum_le hc0.le]
  let Φ_bdry := unitCircleMapOfHolo hr₁ hΦ_d; let H_bdry := unitCircleMapOfHolo hr₁ hH_d
  let Φ_Lp := ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ Φ_bdry
  let H_Lp := ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ H_bdry
  have hΦ_fc : ∀ i : ℤ, fourierCoeff (Φ_Lp : AddCircle (1 : ℝ) → ℂ) i =
      match i with | Int.ofNat n => (φ_seq n : ℂ) | Int.negSucc _ => 0 :=
    holo_unitAddCircle_fourierCoeff hr₁ hΦ_d φ_seq
      fun n ↦ by simpa [φ_seq] using hre_coeff 1 Φ_holo (fun _ ↦ by simp [Φ_holo]) n
  have hH_fc : ∀ i : ℤ, fourierCoeff (H_Lp : AddCircle (1 : ℝ) → ℂ) i =
      match i with | Int.ofNat n => (η_seq n : ℂ) | Int.negSucc _ => 0 :=
    holo_unitAddCircle_fourierCoeff hr₁ hH_d η_seq fun n ↦ by
      simpa [η_seq, sub_eq_add_neg] using
        hre_coeff (-1) H_holo (fun _ ↦ by simp [H_holo, sub_eq_add_neg]) n
  have hΦ_ae : (Φ_Lp : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] Φ_bdry :=
    ContinuousMap.coeFn_toLp (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) Φ_bdry
  have hH_ae : (H_Lp : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] H_bdry :=
    ContinuousMap.coeFn_toLp (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) H_bdry
  have hbdry_pt : ∀ θ : AddCircle (1 : ℝ),
      ‖Φ_bdry θ‖ ^ 2 + ‖H_bdry θ‖ ^ 2 = 1 ∧ (Φ_bdry θ * star (H_bdry θ)).re = 0 := fun θ ↦ by
    obtain ⟨h1, h2⟩ := hφ_sph _ (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
    have hsq : ∀ w : ℂ, ‖w‖ = 1 → w.re * w.re + w.im * w.im = 1 := fun w hw ↦ by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
    have hsq1 := hsq _ h1; have hsq2 := hsq _ h2; refine ⟨?_, ?_⟩ <;>
      dsimp [Φ_bdry, H_bdry, unitCircleMapOfHolo, Φ_holo, H_holo]
    · simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      linear_combination (hsq1 + hsq2) / 2
    · simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
        Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      linear_combination (hsq1 - hsq2) / 4
  have hpars_sum : HasSum (fun n : ℕ ↦ φ_seq n ^ 2 + η_seq n ^ 2) 1 := by
    have hsum_int := (hasSum_sq_fourierCoeff Φ_Lp).add (hasSum_sq_fourierCoeff H_Lp)
    have hint_eq : (∫ t : AddCircle (1 : ℝ), ‖(Φ_Lp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2
          ∂AddCircle.haarAddCircle) + (∫ t : AddCircle (1 : ℝ),
          ‖(H_Lp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 ∂AddCircle.haarAddCircle) = 1 := by
      have hi : ∀ F : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩), Integrable
          (fun t ↦ ‖(F : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2) AddCircle.haarAddCircle := fun F ↦
        (memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp (Lp.memLp F)
      have hae : (fun t ↦ ‖(Φ_Lp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2 +
          ‖(H_Lp : AddCircle (1 : ℝ) → ℂ) t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hΦ_ae, hH_ae] with t ht1 ht2; rw [ht1, ht2, (hbdry_pt t).1]
      rw [← integral_add (hi Φ_Lp) (hi H_Lp), integral_congr_ae hae, integral_const, smul_eq_mul,
        mul_one, Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hint_eq] at hsum_int; exact ((Int.ofNat_injective.hasSum_iff (f := fun i : ℤ ↦
        ‖fourierCoeff (Φ_Lp : AddCircle (1 : ℝ) → ℂ) i‖ ^ 2 +
          ‖fourierCoeff (H_Lp : AddCircle (1 : ℝ) → ℂ) i‖ ^ 2) fun i hi ↦ by
      cases i with
      | ofNat n => exact absurd ⟨n, rfl⟩ hi | negSucc _ => rw [hΦ_fc, hH_fc]; simp).mpr
      hsum_int).congr_fun fun n ↦ by dsimp only [Function.comp_apply]; rw [hΦ_fc, hH_fc]; simp
  have hsumm_both : Summable (fun n : ℕ ↦ φ_seq n ^ 2) ∧ Summable (fun n : ℕ ↦ η_seq n ^ 2) :=
    ⟨hpars_sum.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ by linarith [sq_nonneg (η_seq n)]),
     hpars_sum.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
       (fun n ↦ by linarith [sq_nonneg (φ_seq n)])⟩
  let S_φ : Finset ℕ := Finset.Icc 0 (l - k) ∪ {3 * k - l}; let S_η := Finset.Icc 0 k ∪ {l}
  let w₁ : ℝ := ∑' n : ↥(S_φ : Set ℕ)ᶜ, φ_seq n ^ 2; let w₂ : ℝ :=
    ∑' n : ↥(S_η : Set ℕ)ᶜ, η_seq n ^ 2
  have hw₁_nn : 0 ≤ w₁ := (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hw₂_nn : 0 ≤ w₂ := (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hφ_tsum_eq : (∑' n : ℕ, φ_seq n ^ 2) = x ^ 2 + s + y ^ 2 + w₁ := by
    have hsp := hsumm_both.1.sum_add_tsum_compl (s := S_φ)
    have hSφ_sum : ∑ n ∈ S_φ, φ_seq n ^ 2 = x ^ 2 + s + y ^ 2 := by
      have hIcc : Finset.Icc 0 (l - k) = insert 0 (Finset.Ico 1 (l - k) ∪ {l - k}) := by
        ext n; simp; omega
      dsimp [S_φ]; rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp; omega)),
        Finset.sum_singleton, hIcc, Finset.sum_insert (by simp; omega), hφ0_seq, sq, zero_mul,
        zero_add, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
        Finset.sum_singleton]
      dsimp [x, s, y]; rw [sq_abs, sq_abs]; ring
    change (∑ n ∈ S_φ, φ_seq n ^ 2) + w₁ = _ at hsp; linarith
  have hη_tsum_eq : (∑' n : ℕ, η_seq n ^ 2) = (c / (1 - c ^ 2)) ^ 2 / 4 + z ^ 2 + w₂ := by
    have hsp := hsumm_both.2.sum_add_tsum_compl (s := S_η)
    have hSη_sum : ∑ n ∈ S_η, η_seq n ^ 2 = (c / (1 - c ^ 2)) ^ 2 / 4 + z ^ 2 := by
      dsimp [S_η]; rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp; omega)),
        Finset.sum_singleton, Finset.sum_eq_single k
        (fun n hn _ ↦ by rw [Finset.mem_Icc] at hn; rw [(hη_lt n (by omega)).1]; ring)
        (fun hm ↦ (hm (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim), hη_k]
      dsimp [z]; rw [sq_abs]; ring
    change (∑ n ∈ S_η, η_seq n ^ 2) + w₂ = _ at hsp; linarith
  have hR_ineq : x ^ 2 + s + y ^ 2 + w₁ + z ^ 2 + w₂ ≤ 1 - (c / (1 - c ^ 2)) ^ 2 / 4 := by
    linarith [hpars_sum.tsum_eq, hsumm_both.1.tsum_add hsumm_both.2, hφ_tsum_eq, hη_tsum_eq]
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ_ineq : y ≤ x →
      ((c / (1 - c ^ 2)) / 2) ^ 2 * (x - y) ^ 2 ≤ 2 * (s + y ^ 2 + 2 * w₁) * (z ^ 2 + w₂) := by
    intro hyx; let m : ℕ := 2 * k - l; have hm1 : 1 ≤ m := by omega
    have horth_ae : ∀ᵐ θ ∂AddCircle.haarAddCircle,
        ((Φ_Lp : AddCircle (1 : ℝ) → ℂ) θ * star ((H_Lp : AddCircle (1 : ℝ) → ℂ) θ)).re = 0 := by
      filter_upwards [hΦ_ae, hH_ae] with θ ht1 ht2; rw [ht1, ht2, (hbdry_pt θ).2]
    have horth := PaperLib.NumberTheory.MahlerMeasure.l2_orth_fourierMode_eq Φ_Lp H_Lp
      (fun i hi ↦ by cases i with
        | ofNat n => exact False.elim (by change (n : ℤ) < 0 at hi; omega)
        | negSucc _ => exact hΦ_fc _)
      (fun i hi ↦ by cases i with
        | ofNat n => exact False.elim (by change (n : ℤ) < 0 at hi; omega)
        | negSucc _ => exact hH_fc _)
      (fun n ↦ by rw [hΦ_fc]; rfl) (fun n ↦ by rw [hH_fc]; rfl) horth_ae hm1
    have horth_seq : HasSum (fun n : ℕ ↦
        (φ_seq (n + m) + if m ≤ n then φ_seq (n - m) else 0) * η_seq n) 0 :=
      horth.congr_fun fun n ↦ by
        rw [show ((n : ℤ) + (m : ℤ)) = Int.ofNat (n + m) by change _ = ((n + m : ℕ) : ℤ); omega,
          hΦ_fc, hH_fc]; split_ifs
        · rw [show ((n : ℤ) - (m : ℤ)) = Int.ofNat (n - m) by
            change _ = ((n - m : ℕ) : ℤ); omega, hΦ_fc]; rfl
        · rfl
    let A : ℕ → ℝ := fun n ↦ φ_seq (n + m) + if m ≤ n then φ_seq (n - m) else 0
    have hA_k : A k = φ_seq (3 * k - l) + φ_seq (l - k) := by dsimp [A]; rw [ite_eq_left_iff.mpr
      fun _ ↦ by omega, show k + m = 3 * k - l by omega, show k - m = l - k by omega]
    have htend : Filter.Tendsto (fun N : ℕ ↦
        (∑ r ∈ Finset.range N, A (k + 1 + r) * η_seq (k + 1 + r)) ^ 2) Filter.atTop
        (𝓝 ((A k * η_seq k) ^ 2)) := by
      have h0 := ((Filter.tendsto_add_atTop_iff_nat (k + 1)).mpr horth_seq.tendsto_sum_nat).congr
        fun N ↦ by rw [add_comm N (k + 1), Finset.sum_range_add, Finset.sum_range_succ,
          Finset.sum_eq_zero fun n hn ↦ by rw [(hη_lt n (Finset.mem_range.mp hn)).1, mul_zero],
          zero_add]
      simpa [A] using (h0.sub_const (A k * η_seq k)).pow 2
    have hs1 : Summable fun r : ℕ ↦ φ_seq (k + 1 + r + m) ^ 2 :=
      hsumm_both.1.comp_injective fun _ _ h ↦ by omega
    have hs2 : Summable fun r : ℕ ↦ φ_seq (k + 1 + r - m) ^ 2 :=
      hsumm_both.1.comp_injective fun _ _ h ↦ by omega
    have hle_pt : ∀ r : ℕ, A (k + 1 + r) ^ 2 ≤
        2 * φ_seq (k + 1 + r + m) ^ 2 + 2 * φ_seq (k + 1 + r - m) ^ 2 := fun r ↦ by
      dsimp [A]; rw [ite_eq_left_iff.mpr fun _ ↦ by omega]
      nlinarith [sq_nonneg (φ_seq (k + 1 + r + m) - φ_seq (k + 1 + r - m))]
    have hsum_A : Summable fun r : ℕ ↦ A (k + 1 + r) ^ 2 :=
      ((hs1.mul_left 2).add (hs2.mul_left 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_pt
    have hsum_A_bd : (∑' r : ℕ, A (k + 1 + r) ^ 2) ≤ 2 * (s + y ^ 2 + 2 * w₁) := by
      have hts1 : (∑' r : ℕ, φ_seq (k + 1 + r + m) ^ 2) ≤ w₁ := by
        let inj : ℕ → ↥((S_φ : Set ℕ)ᶜ) := fun r ↦ ⟨k + 1 + r + m, by simp [S_φ]; omega⟩
        have hinj : Function.Injective inj := fun _ _ h ↦ by
          simp only [inj, Subtype.mk.injEq] at h; omega
        exact ((hsumm_both.1.subtype _).comp_injective hinj).tsum_le_tsum_of_inj inj hinj
          (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) (hsumm_both.1.subtype _)
      have hts2 : (∑' r : ℕ, φ_seq (k + 1 + r - m) ^ 2) ≤ y ^ 2 + w₁ := by
        have h := tsum_sq_split_one_le_compl (S := S_φ) hsumm_both.1 (4 * k - 2 * l - 1) hs2
          (fun _ _ _ _ h ↦ by omega) (fun r _ ↦ by simp [S_φ]; omega)
        rw [show k + 1 + (4 * k - 2 * l - 1) - m = 3 * k - l by omega] at h
        dsimp [y]; rw [sq_abs]; exact h
      have hts_le := hsum_A.tsum_le_tsum hle_pt ((hs1.mul_left 2).add (hs2.mul_left 2))
      rw [(hs1.mul_left 2).tsum_add (hs2.mul_left 2), tsum_mul_left, tsum_mul_left] at hts_le
      linarith
    have hsη : Summable fun r : ℕ ↦ η_seq (k + 1 + r) ^ 2 :=
      hsumm_both.2.comp_injective fun _ _ h ↦ by omega
    have hsum_η_bd : (∑' r : ℕ, η_seq (k + 1 + r) ^ 2) ≤ z ^ 2 + w₂ := by
      have h := tsum_sq_split_one_le_compl (S := S_η) hsumm_both.2 (l - (k + 1)) hsη
        (fun _ _ _ _ h ↦ by omega) (fun r _ ↦ by simp [S_η]; omega)
      rw [show k + 1 + (l - (k + 1)) = l by omega] at h; dsimp [z]; rw [sq_abs]; exact h
    have hlim_bd := le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun r ↦ A (k + 1 + r))
        (fun r ↦ η_seq (k + 1 + r))).trans (mul_le_mul
          ((hsum_A.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans hsum_A_bd)
          ((hsη.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans hsum_η_bd)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)))
    have hxy_sq : (x - y) ^ 2 ≤ A k ^ 2 := by
      have h1 : x - y ≤ |A k| := by
        rw [hA_k, add_comm (φ_seq (3 * k - l)) (φ_seq (l - k))]; dsimp [x, y]
        linarith [abs_sub_abs_le_abs_add (φ_seq (l - k)) (φ_seq (3 * k - l))]
      rw [← sq_abs (A k)]; exact pow_le_pow_left₀ (sub_nonneg.mpr hyx) h1 2
    calc ((c / (1 - c ^ 2)) / 2) ^ 2 * (x - y) ^ 2 ≤ η_seq k ^ 2 * A k ^ 2 := by
          rw [show η_seq k ^ 2 = ((c / (1 - c ^ 2)) / 2) ^ 2 by rw [hη_k]; ring]
          exact mul_le_mul_of_nonneg_left hxy_sq (sq_nonneg _)
      _ ≤ 2 * (s + y ^ 2 + 2 * w₁) * (z ^ 2 + w₂) := by rw [← mul_pow, mul_comm]; exact hlim_bd
  exact PaperLib.NumberTheory.MahlerMeasure.smythCaseTwo_parseval_contradiction
    hc0 hc1 hc_cube (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) hs_nn hw₁_nn hw₂_nn hR_ineq hL_ineq hQ_ineq

/-- **Smyth's theorem (1971)**: every nonzero integer polynomial `P : ℤ[X]` with `P.coeff 0 ≠ 0`
and `¬ IsReciprocalPoly P` has Mahler measure at least the plastic constant:
`plasticConstant ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure`. -/
theorem smythLowerBound_nonreciprocal_plasticRoot {P : ℤ[X]}
    (hP : P ≠ 0) (hP0 : P.coeff 0 ≠ 0) (hnonrec : ¬ IsReciprocalPoly P) :
    plasticConstant ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  by_contra hlt; push Not at hlt
  have hM_lt2 := hlt.trans (plasticConstant_lt_13248.trans (by norm_num : (13248 : ℝ) / 10000 < 2))
  have hθ_pos : 0 < plasticConstant := by linarith [plasticConstant_gt_13247]
  have hc_gt := (inv_lt_inv₀ hθ_pos (by
    linarith [Polynomial.one_le_mahlerMeasure_of_ne_zero hP])).mpr hlt
  have hθ_inv_cube : plasticConstant⁻¹ ^ 3 + plasticConstant⁻¹ ^ 2 = 1 := by
    have := plasticConstant_cube; field_simp [hθ_pos.ne']; linarith
  have hc_cube : 1 < ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ^ 3 +
      ((P.map (Int.castRingHom ℂ)).mahlerMeasure)⁻¹ ^ 2 := by
    linarith [pow_lt_pow_left₀ hc_gt (inv_nonneg.mpr hθ_pos.le) (by norm_num : 3 ≠ 0),
      pow_lt_pow_left₀ hc_gt (inv_nonneg.mpr hθ_pos.le) (by norm_num : 2 ≠ 0)]
  obtain ⟨hc0, hc1, hc32, r₁, φ₁, φ₂, k, l, e, hr₁, hk, hkl, hl2k, hφ₁_d, hφ₂_d, hφ₁_0, hφ₂_0,
      _, hφ_sph, _, hφ_im, he0, he_lt, hek, he_mid, hel, hps_id⟩ :=
    smyth_blaschke_caseTwo_reduction hP hP0 hnonrec hM_lt2 hc_cube
  exact smyth_caseTwo_contradiction hc0 hc1 hc32 hr₁ hk hkl hl2k hφ₁_d hφ₂_d hφ₁_0 hφ₂_0
    hφ_sph hφ_im he0 he_lt hek he_mid hel hps_id

/-- Sharpness of Smyth's lower bound: `plasticCubic = X ^ 3 - X - 1` is nonzero with nonzero
constant term, nonreciprocal, and achieves `mahlerMeasure = plasticConstant`. -/
theorem plasticCubic_smyth_sharpness :
    plasticCubic ≠ 0 ∧ plasticCubic.coeff 0 ≠ 0 ∧ ¬ IsReciprocalPoly plasticCubic ∧
      (plasticCubic.map (Int.castRingHom ℂ)).mahlerMeasure = plasticConstant :=
  ⟨fun h0 ↦ by have := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0; simp [plasticCubic_def] at this,
    by simp [plasticCubic_def], plasticCubic_not_reciprocal, plasticCubic_mahlerMeasure_eq⟩

/-- **Lehmer's decic Salem polynomial**:
$L(X) = X^{10} + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1 \in \mathbb{Z}[X]$. -/
@[expose] noncomputable def lehmerPoly : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- Definitional expansion of `lehmerPoly`. -/
theorem lehmerPoly_def :
    lehmerPoly = X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := rfl

/-- Evaluation of `lehmerPoly` at an integer. -/
@[simp] theorem lehmerPoly_eval (x : ℤ) :
    lehmerPoly.eval x = x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 := by
  simp [lehmerPoly_def]

/-- `lehmerPoly` is monic of degree `10` and reciprocal. -/
theorem lehmerPoly_monic_natDegree_reciprocal :
    lehmerPoly.Monic ∧ lehmerPoly.natDegree = 10 ∧ IsReciprocalPoly lehmerPoly := by
  have hrew : lehmerPoly = X ^ 10 + (X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1) := by
    rw [lehmerPoly_def]; ring
  have hdeg : lehmerPoly.natDegree = 10 := by
    have h1 : (X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℤ[X]).natDegree ≤ 9 := by
      compute_degree!
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; omega), Polynomial.natDegree_X_pow]
  refine ⟨?_, hdeg, ?_⟩
  · have h1 : (X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℤ[X]).degree ≤ 9 := by
      compute_degree!
    rw [hrew]; exact (Polynomial.monic_X_pow 10).add_of_left
      (h1.trans_lt (by rw [Polynomial.degree_X_pow]; norm_cast))
  · rw [isReciprocalPoly_def]; left; ext n; rw [Polynomial.coeff_reverse, hdeg]
    by_cases hn : n ≤ 10
    · rw [Polynomial.revAt_le hn]; interval_cases n <;>
        simp [lehmerPoly_def, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega : 10 < n)]

private lemma lehmerPoly_trace_eq {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    (lehmerPoly.map (Int.castRingHom K)).eval z =
      z ^ 5 * ((X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3 : ℤ[X]).map
        (Int.castRingHom K)).eval (z + z⁻¹) := by
  simp only [lehmerPoly_def, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
    Polynomial.eval₂_ofNat]; field_simp [hz]; ring

private lemma lehmerPoly_complex_factorization {t₁ t₂ t₃ t₄ x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hQ : (X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3 : ℝ[X]) =
      (X - C t₁) * (X - C t₂) * (X - C t₃) * (X - C t₄) * (X - C (x₀ + x₀⁻¹))) :
    lehmerPoly.map (Int.castRingHom ℂ) =
      (X - C (x₀ : ℂ)) * (X - C ((x₀⁻¹ : ℝ) : ℂ)) * (X ^ 2 + C (-t₁ : ℂ) * X + 1) *
        (X ^ 2 + C (-t₂ : ℂ) * X + 1) * (X ^ 2 + C (-t₃ : ℂ) * X + 1) *
        (X ^ 2 + C (-t₄ : ℂ) * X + 1) := by
  refine Polynomial.funext fun z ↦ ?_
  by_cases hz : z = 0
  · subst hz; simp [lehmerPoly_def, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx₀)]
  · have htr := lehmerPoly_trace_eq z hz
    have halg : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun _ ↦ rfl
    rw [show ((X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3 : ℤ[X]).map
        (Int.castRingHom ℂ)) =
        (X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3 : ℝ[X]).map (algebraMap ℝ ℂ) by simp,
      congrArg (fun p : ℝ[X] ↦ (p.map (algebraMap ℝ ℂ)).eval (z + z⁻¹)) hQ] at htr
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, halg] at htr ⊢
    have hq : ∀ t : ℝ, z * (z + z⁻¹ - (t : ℂ)) = z ^ 2 + (-t : ℂ) * z + 1 := fun t ↦ by
      field_simp [hz]; ring
    rw [htr, show z ^ 5 * ((z + z⁻¹ - t₁) * (z + z⁻¹ - t₂) * (z + z⁻¹ - t₃) * (z + z⁻¹ - t₄) *
        (z + z⁻¹ - ((x₀ + x₀⁻¹ : ℝ) : ℂ))) = (z * (z + z⁻¹ - t₁)) * (z * (z + z⁻¹ - t₂)) *
      (z * (z + z⁻¹ - t₃)) * (z * (z + z⁻¹ - t₄)) *
      ((z - (x₀ : ℂ)) * (z - ((x₀⁻¹ : ℝ) : ℂ))) by push_cast; field_simp [hz, hx₀]; ring,
      hq t₁, hq t₂, hq t₃, hq t₄]; ac_rfl

private lemma lehmer_trace_real_roots :
    ∃ (t₁ t₂ t₃ t₄ x₀ : ℝ),
      t₁ ∈ Ioo (-2 : ℝ) (-3 / 2) ∧ t₂ ∈ Ioo (-3 / 2 : ℝ) (-1) ∧
      t₃ ∈ Ioo (-1 : ℝ) 0 ∧ t₄ ∈ Ioo (0 : ℝ) 1 ∧
      x₀ ∈ Ioo (117628 / 100000 : ℝ) (117629 / 100000) ∧
      (X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3 : ℝ[X]) =
        (X - C t₁) * (X - C t₂) * (X - C t₃) * (X - C t₄) * (X - C (x₀ + x₀⁻¹)) := by
  let Q : ℝ[X] := X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3
  have hQ_eval : ∀ x : ℝ, Q.eval x = x ^ 5 + x ^ 4 - 5 * x ^ 3 - 5 * x ^ 2 + 4 * x + 3 :=
    fun x ↦ by dsimp [Q]; simp
  have hQ_rew : Q = X ^ 5 + (X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3) := by dsimp [Q]; ring
  have hQ_mon : Q.Monic := by
    have h1 : (X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3 : ℝ[X]).degree ≤ 4 := by compute_degree!
    rw [hQ_rew]; exact (Polynomial.monic_X_pow 5).add_of_left
      (h1.trans_lt (by rw [Polynomial.degree_X_pow]; norm_cast))
  have hQ_deg : Q.natDegree = 5 := by
    have h1 : (X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3 : ℝ[X]).natDegree ≤ 4 := by compute_degree!
    rw [hQ_rew, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; omega), Polynomial.natDegree_X_pow]
  have hiv₁ : ∀ {a b : ℝ}, a ≤ b → (0 : ℝ) ∈ Ioo (Q.eval a) (Q.eval b) →
      ∃ x ∈ Ioo a b, Q.eval x = 0 :=
    fun h hy ↦ intermediate_value_Ioo h Q.continuous.continuousOn hy
  have hiv₂ : ∀ {a b : ℝ}, a ≤ b → (0 : ℝ) ∈ Ioo (Q.eval b) (Q.eval a) →
      ∃ x ∈ Ioo a b, Q.eval x = 0 :=
    fun h hy ↦ intermediate_value_Ioo' h Q.continuous.continuousOn hy
  obtain ⟨t₁, ht₁, hQt₁⟩ := hiv₁ (by norm_num : (-2 : ℝ) ≤ -3 / 2)
    ⟨by rw [hQ_eval]; norm_num, by rw [hQ_eval]; norm_num⟩
  obtain ⟨t₂, ht₂, hQt₂⟩ := hiv₂ (by norm_num : (-3 / 2 : ℝ) ≤ -1)
    ⟨by rw [hQ_eval]; norm_num, by rw [hQ_eval]; norm_num⟩
  obtain ⟨t₃, ht₃, hQt₃⟩ := hiv₁ (by norm_num : (-1 : ℝ) ≤ 0)
    ⟨by rw [hQ_eval]; norm_num, by rw [hQ_eval]; norm_num⟩
  obtain ⟨t₄, ht₄, hQt₄⟩ := hiv₂ (by norm_num : (0 : ℝ) ≤ 1)
    ⟨by rw [hQ_eval]; norm_num, by rw [hQ_eval]; norm_num⟩
  let LR : ℝ[X] := lehmerPoly.map (Int.castRingHom ℝ)
  have hLR_eval : ∀ x : ℝ,
      LR.eval x = x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 := fun x ↦ by
    dsimp [LR, lehmerPoly]; simp only [Polynomial.eval_map, Polynomial.eval₂_add,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
  obtain ⟨x₀, hx₀, hLx₀⟩ := intermediate_value_Ioo (by norm_num : (117628 : ℝ) / 100000 ≤
    117629 / 100000) LR.continuous.continuousOn (⟨by rw [hLR_eval]; norm_num, by
      rw [hLR_eval]; norm_num⟩ : (0 : ℝ) ∈ Ioo _ _)
  have hx₀_pos : 0 < x₀ := by linarith [hx₀.1]
  let t₅ : ℝ := x₀ + x₀⁻¹
  have ht₅_gt2 : 2 < t₅ := by
    have : 0 < (x₀ - 1) ^ 2 / x₀ := div_pos (sq_pos_of_pos (by linarith [hx₀.1])) hx₀_pos
    dsimp [t₅]; linarith [show x₀ + x₀⁻¹ - 2 = (x₀ - 1) ^ 2 / x₀ by field_simp [hx₀_pos.ne']; ring]
  have hQt₅ : Q.eval t₅ = 0 := by
    have hL0 := lehmerPoly_trace_eq x₀ hx₀_pos.ne'; dsimp only [LR] at hLx₀
    rw [hLx₀, show ((X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3 : ℤ[X]).map
      (Int.castRingHom ℝ)) = Q by dsimp [Q]; simp] at hL0
    exact (mul_eq_zero.mp hL0.symm).resolve_left (pow_ne_zero 5 hx₀_pos.ne')
  have hnot : t₁ ∉ ({t₂, t₃, t₄, t₅} : Finset ℝ) ∧ t₂ ∉ ({t₃, t₄, t₅} : Finset ℝ) ∧
      t₃ ∉ ({t₄, t₅} : Finset ℝ) ∧ t₄ ∉ ({t₅} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact ne_of_lt (by linarith [ht₁.2, ht₂.1, ht₂.2, ht₃.1, ht₃.2, ht₄.1, ht₄.2, ht₅_gt2])
  let ts : Finset ℝ := {t₁, t₂, t₃, t₄, t₅}
  have hts_card : ts.card = 5 := by dsimp [ts]; simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
  have hQ_roots : Q.roots = ts.val := by
    refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero (fun w hw ↦ ?_)
      (by rw [hts_card, hQ_deg]) hQ_mon.ne_zero
    simp only [ts, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hQ_fac : Q = (X - C t₁) * (X - C t₂) * (X - C t₃) * (X - C t₄) * (X - C t₅) := by
    have hfac1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ_mon
      (by rw [hQ_roots, Finset.card_val, hts_card, hQ_deg])
    rw [hQ_roots] at hfac1; change (∏ a ∈ ts, (X - C a)) = Q at hfac1; dsimp [ts] at hfac1
    rw [Finset.prod_insert hnot.1, Finset.prod_insert hnot.2.1, Finset.prod_insert hnot.2.2.1,
      Finset.prod_insert hnot.2.2.2, Finset.prod_singleton] at hfac1; rw [← hfac1]; ac_rfl
  exact ⟨t₁, t₂, t₃, t₄, x₀, ht₁, ht₂, ht₃, ht₄, hx₀, hQ_fac⟩

/-- **Lehmer's degree-10 Salem polynomial witness**: `lehmerPoly` is monic of degree `10`,
reciprocal, and has Mahler measure strictly between `117628 / 100000` and `117629 / 100000`
(strictly between `1` and `plasticConstant`), showing Smyth's bound fails for reciprocal
polynomials. -/
theorem lehmerDegreeTen_salemMahler1176_witness :
    lehmerPoly.Monic ∧ lehmerPoly.natDegree = 10 ∧ IsReciprocalPoly lehmerPoly ∧
      (117628 : ℝ) / 100000 < (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure < (117629 : ℝ) / 100000 ∧
      1 < (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure < plasticConstant := by
  obtain ⟨hL_mon, hL_deg, hL_rec⟩ := lehmerPoly_monic_natDegree_reciprocal
  obtain ⟨t₁, t₂, t₃, t₄, x₀, ht₁, ht₂, ht₃, ht₄, hx₀, hQ_fac⟩ := lehmer_trace_real_roots
  have hx₀_gt1 : 1 < x₀ := (by linarith [hx₀.1]); have hx₀_pos : 0 < x₀ := by linarith
  have hQ_m : ∀ (t : ℝ), -2 < t → t < 2 →
      (X ^ 2 + C (-t : ℂ) * X + 1 : ℂ[X]).mahlerMeasure = 1 := fun t _ _ ↦ by
    rw [show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl]
    exact quadratic_unit_roots_mahlerMeasure_eq_one (b := -t) (by nlinarith)
  have hM_eq : (lehmerPoly.map (Int.castRingHom ℂ)).mahlerMeasure = x₀ := by
    rw [lehmerPoly_complex_factorization hx₀_pos.ne' hQ_fac]
    repeat rw [Polynomial.mahlerMeasure_mul]
    rw [Polynomial.mahlerMeasure_X_sub_C, Complex.norm_of_nonneg hx₀_pos.le,
      max_eq_right hx₀_gt1.le, Polynomial.mahlerMeasure_X_sub_C, Complex.norm_of_nonneg
        (inv_nonneg.mpr hx₀_pos.le), max_eq_left (inv_lt_one_of_one_lt₀ hx₀_gt1).le,
      hQ_m t₁ ht₁.1 (by linarith [ht₁.2]), hQ_m t₂ (by linarith [ht₂.1]) (by linarith [ht₂.2]),
      hQ_m t₃ (by linarith [ht₃.1]) (by linarith [ht₃.2]),
      hQ_m t₄ (by linarith [ht₄.1]) (by linarith [ht₄.2])]; ring
  exact ⟨hL_mon, hL_deg, hL_rec, hM_eq.symm ▸ hx₀.1, hM_eq.symm ▸ hx₀.2, hM_eq.symm ▸ hx₀_gt1,
    hM_eq.symm ▸ hx₀.2.trans ((by norm_num : (117629 : ℝ) / 100000 < 13247 / 10000).trans
      plasticConstant_gt_13247)⟩

end NumberTheory.GaussKuzminPellSmyth
