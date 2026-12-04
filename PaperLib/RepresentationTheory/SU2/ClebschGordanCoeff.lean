module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.RepresentationTheory.SU2.ClebschGordan
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# SU(2) Clebsch–Gordan Coefficients: Racah Sum, Symmetries, and Hypergeometric Bridges

This module defines the real Racah finite-sum formula `RepresentationTheory.SU2.su2ClebschGordan`
for the $\mathrm{SU}(2)$ Clebsch–Gordan coefficients in the Condon–Shortley / Varshalovich phase
convention (using doubled half-integer spins $2a, 2b, 2c \in \mathbb{N}$ and magnetic weights
$2\alpha, 2\beta, 2\gamma \in \mathbb{Z}$) together with the complex analytic continuation
`RepresentationTheory.SU2.racahAnalyticCG` via $\Gamma$-functions and unit-argument ${}_3F_2(1)$
hypergeometric series:

1. **Admissible magnetic states and Racah finite sum**:
   `RepresentationTheory.SU2.IsClebschGordanState` and
   `RepresentationTheory.SU2.su2ClebschGordan`, with full unfolding and vanishing APIs.
2. **Analytic continuation**:
   `RepresentationTheory.SU2.racahDelta` and `RepresentationTheory.SU2.racahAnalyticCG`.
3. **Discrete symmetries**:
   Magnetic reflection `RepresentationTheory.SU2.su2ClebschGordan_neg` and angular-momentum
   transposition `RepresentationTheory.SU2.su2ClebschGordan_swap`.
4. **Hypergeometric bridges and concrete witnesses**:
   Agreement with `RepresentationTheory.SU2.racahAnalyticCG`
   (`RepresentationTheory.SU2.su2ClebschGordan_eq_racahAnalyticCG`), Sheppard's reversed
   terminating ${}_3F_2(1)$ representation
   (`RepresentationTheory.SU2.su2ClebschGordan_eq_terminating3F2_rev`), spin-$1/2$ and spin-$1$
   concrete witnesses, parity and triangle vanishing witnesses, and a nonvanishing quarter-integer
   analytic evaluation.
-/

public section

open Finset
open scoped Nat

namespace RepresentationTheory.SU2

/-! ### 1. Admissible Magnetic States and Real Racah Finite Sum -/

/-- A magnetic weight $m = \mathrm{twoM}/2$ is admissible for spin $j = \mathrm{twoJ}/2$ when
$|\mathrm{twoM}| \le \mathrm{twoJ}$ and $\mathrm{twoJ} - \mathrm{twoM}$ is even. -/
@[expose] def IsClebschGordanState (twoJ : ℕ) (twoM : ℤ) : Prop :=
  |twoM| ≤ (twoJ : ℤ) ∧ Even ((twoJ : ℤ) - twoM)

/-- Definitional unfolding of `RepresentationTheory.SU2.IsClebschGordanState`. -/
theorem isClebschGordanState_def (twoJ : ℕ) (twoM : ℤ) :
    IsClebschGordanState twoJ twoM =
      (|twoM| ≤ (twoJ : ℤ) ∧ Even ((twoJ : ℤ) - twoM)) :=
  rfl

/-- Logical characterization of `RepresentationTheory.SU2.IsClebschGordanState`. -/
@[simp, grind =]
theorem isClebschGordanState_iff (twoJ : ℕ) (twoM : ℤ) :
    IsClebschGordanState twoJ twoM ↔
      |twoM| ≤ (twoJ : ℤ) ∧ Even ((twoJ : ℤ) - twoM) :=
  Iff.rfl

/-- Admissibility of a magnetic weight is decidable. -/
instance instDecidableIsClebschGordanState (twoJ : ℕ) (twoM : ℤ) :
    Decidable (IsClebschGordanState twoJ twoM) :=
  decidable_of_iff' _ (isClebschGordanState_iff twoJ twoM)

/-- Negating the magnetic weight preserves state admissibility. -/
theorem IsClebschGordanState.neg {twoJ : ℕ} {twoM : ℤ}
    (h : IsClebschGordanState twoJ twoM) :
    IsClebschGordanState twoJ (-twoM) := by
  rw [isClebschGordanState_iff] at h ⊢
  rcases h with ⟨habs, k, hk⟩
  exact ⟨by simpa [abs_neg] using habs, k + twoM, by omega⟩

private lemma isClebschGordanState_neg_iff (twoJ : ℕ) (twoM : ℤ) :
    IsClebschGordanState twoJ (-twoM) ↔ IsClebschGordanState twoJ twoM :=
  ⟨fun h ↦ neg_neg twoM ▸ h.neg, IsClebschGordanState.neg⟩

/-- The real $\mathrm{SU}(2)$ Clebsch–Gordan coefficient
$\langle a, \alpha; b, \beta \mid c, \gamma \rangle$ in the Condon–Shortley / Varshalovich
convention, parameterized by doubled spins `twoA twoB twoC : ℕ` and doubled magnetic weights
`twoAlpha twoBeta twoGamma : ℤ`, computed via Racah's finite sum. -/
@[expose] noncomputable def su2ClebschGordan (twoA twoB twoC : ℕ)
    (twoAlpha twoBeta twoGamma : ℤ) : ℝ :=
  if ¬ (TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC ∧
      IsClebschGordanState twoA twoAlpha ∧ IsClebschGordanState twoB twoBeta ∧
      IsClebschGordanState twoC twoGamma ∧ twoAlpha + twoBeta = twoGamma) then
    0
  else
    let ab_c := (twoA + twoB - twoC) / 2
    let ac_b := (twoA + twoC - twoB) / 2
    let bc_a := (twoB + twoC - twoA) / 2
    let abc1 := (twoA + twoB + twoC) / 2 + 1
    let ap := ((twoA : ℤ) + twoAlpha).toNat / 2
    let am := ((twoA : ℤ) - twoAlpha).toNat / 2
    let bp := ((twoB : ℤ) + twoBeta).toNat / 2
    let bm := ((twoB : ℤ) - twoBeta).toNat / 2
    let cp := ((twoC : ℤ) + twoGamma).toNat / 2
    let cm := ((twoC : ℤ) - twoGamma).toNat / 2
    let d1 : ℤ := ((twoC : ℤ) - twoB + twoAlpha) / 2
    let d2 : ℤ := ((twoC : ℤ) - twoA - twoBeta) / 2
    Real.sqrt ((((twoC + 1) * ab_c ! * ac_b ! * bc_a ! *
        ap ! * am ! * bp ! * bm ! * cp ! * cm ! : ℕ) : ℝ) / (abc1 ! : ℝ)) *
      ∑ z ∈ Finset.range (ab_c + 1),
        if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℝ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℝ))
        else
          0

/-- Definitional unfolding of `RepresentationTheory.SU2.su2ClebschGordan`. -/
theorem su2ClebschGordan_def (twoA twoB twoC : ℕ)
    (twoAlpha twoBeta twoGamma : ℤ) :
    su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma =
      if ¬ (TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC ∧
          IsClebschGordanState twoA twoAlpha ∧ IsClebschGordanState twoB twoBeta ∧
          IsClebschGordanState twoC twoGamma ∧ twoAlpha + twoBeta = twoGamma) then
        0
      else
        let ab_c := (twoA + twoB - twoC) / 2
        let ac_b := (twoA + twoC - twoB) / 2
        let bc_a := (twoB + twoC - twoA) / 2
        let abc1 := (twoA + twoB + twoC) / 2 + 1
        let ap := ((twoA : ℤ) + twoAlpha).toNat / 2
        let am := ((twoA : ℤ) - twoAlpha).toNat / 2
        let bp := ((twoB : ℤ) + twoBeta).toNat / 2
        let bm := ((twoB : ℤ) - twoBeta).toNat / 2
        let cp := ((twoC : ℤ) + twoGamma).toNat / 2
        let cm := ((twoC : ℤ) - twoGamma).toNat / 2
        let d1 : ℤ := ((twoC : ℤ) - twoB + twoAlpha) / 2
        let d2 : ℤ := ((twoC : ℤ) - twoA - twoBeta) / 2
        Real.sqrt ((((twoC + 1) * ab_c ! * ac_b ! * bc_a ! *
            ap ! * am ! * bp ! * bm ! * cp ! * cm ! : ℕ) : ℝ) / (abc1 ! : ℝ)) *
          ∑ z ∈ Finset.range (ab_c + 1),
            if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
              (-1 : ℝ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
                ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℝ))
            else
              0 :=
  rfl

/-- Magnetic selection rule: `su2ClebschGordan` vanishes unless `twoAlpha + twoBeta = twoGamma`. -/
theorem su2ClebschGordan_eq_zero_of_ne {twoA twoB twoC : ℕ}
    {twoAlpha twoBeta twoGamma : ℤ} (hm : twoAlpha + twoBeta ≠ twoGamma) :
    su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma = 0 := by
  rw [su2ClebschGordan_def, ite_eq_left]
  exact fun h ↦ hm h.2.2.2.2

/-- Triangle selection rule: `su2ClebschGordan` vanishes unless `(twoA, twoB, twoC)` is an
admissible Clebsch–Gordan triple. -/
theorem su2ClebschGordan_eq_zero_of_not_triple {twoA twoB twoC : ℕ}
    (htri : ¬ TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC)
    (twoAlpha twoBeta twoGamma : ℤ) :
    su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma = 0 := by
  rw [su2ClebschGordan_def, ite_eq_left]
  exact fun h ↦ htri h.1

/-- State selection rule: `su2ClebschGordan` vanishes if any magnetic weight is inadmissible. -/
theorem su2ClebschGordan_eq_zero_of_not_state {twoA twoB twoC : ℕ}
    {twoAlpha twoBeta twoGamma : ℤ}
    (hs : ¬ IsClebschGordanState twoA twoAlpha ∨
      ¬ IsClebschGordanState twoB twoBeta ∨ ¬ IsClebschGordanState twoC twoGamma) :
    su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma = 0 := by
  rw [su2ClebschGordan_def, ite_eq_left]
  rintro ⟨_, ha, hb, hc, _⟩
  rcases hs with h | h | h
  · exact h ha
  · exact h hb
  · exact h hc

/-- Unfolding `su2ClebschGordan` on valid Clebsch–Gordan triples and magnetic states. -/
theorem su2ClebschGordan_of_valid {twoA twoB twoC : ℕ}
    {twoAlpha twoBeta twoGamma : ℤ}
    (htri : TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC)
    (ha : IsClebschGordanState twoA twoAlpha)
    (hb : IsClebschGordanState twoB twoBeta)
    (hc : IsClebschGordanState twoC twoGamma)
    (hm : twoAlpha + twoBeta = twoGamma) :
    su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma =
      let ab_c := (twoA + twoB - twoC) / 2
      let ac_b := (twoA + twoC - twoB) / 2
      let bc_a := (twoB + twoC - twoA) / 2
      let abc1 := (twoA + twoB + twoC) / 2 + 1
      let ap := ((twoA : ℤ) + twoAlpha).toNat / 2
      let am := ((twoA : ℤ) - twoAlpha).toNat / 2
      let bp := ((twoB : ℤ) + twoBeta).toNat / 2
      let bm := ((twoB : ℤ) - twoBeta).toNat / 2
      let cp := ((twoC : ℤ) + twoGamma).toNat / 2
      let cm := ((twoC : ℤ) - twoGamma).toNat / 2
      let d1 : ℤ := ((twoC : ℤ) - twoB + twoAlpha) / 2
      let d2 : ℤ := ((twoC : ℤ) - twoA - twoBeta) / 2
      Real.sqrt ((((twoC + 1) * ab_c ! * ac_b ! * bc_a ! *
          ap ! * am ! * bp ! * bm ! * cp ! * cm ! : ℕ) : ℝ) / (abc1 ! : ℝ)) *
        ∑ z ∈ Finset.range (ab_c + 1),
          if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
            (-1 : ℝ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
              ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℝ))
          else
            0 := by
  rw [su2ClebschGordan_def, ite_eq_right]
  exact not_not.mpr ⟨htri, ha, hb, hc, hm⟩

/-! ### 2. Complex Analytic Continuation via Gamma Functions and `₃F₂(1)` -/

/-- Racah's triangle coefficient $\Delta(a, b, c) =
\sqrt{\frac{\Gamma(a+b-c+1)\Gamma(a-b+c+1)\Gamma(b-a+c+1)}{\Gamma(a+b+c+2)}}$ over $\mathbb{C}$. -/
@[expose] noncomputable def racahDelta (a b c : ℂ) : ℂ :=
  Complex.sqrt (Complex.Gamma (a + b - c + 1) * Complex.Gamma (a - b + c + 1) *
    Complex.Gamma (b - a + c + 1) / Complex.Gamma (a + b + c + 2))

/-- Definitional unfolding of `RepresentationTheory.SU2.racahDelta`. -/
theorem racahDelta_def (a b c : ℂ) :
    racahDelta a b c =
      Complex.sqrt (Complex.Gamma (a + b - c + 1) * Complex.Gamma (a - b + c + 1) *
        Complex.Gamma (b - a + c + 1) / Complex.Gamma (a + b + c + 2)) :=
  rfl

/-- Complex analytic continuation of the $\mathrm{SU}(2)$ Clebsch–Gordan coefficient
$\langle a, \alpha; b, \beta \mid c, \gamma \rangle$ via Racah's ${}_3F_2(1)$ representation. -/
@[expose] noncomputable def racahAnalyticCG (a α b β c γ : ℂ) : ℂ :=
  if γ = α + β then
    (racahDelta a b c / (Complex.Gamma (a + b - c + 1) *
      Complex.Gamma (c - b + α + 1) * Complex.Gamma (c - a - β + 1))) *
    Complex.sqrt ((2 * c + 1) * Complex.Gamma (a + α + 1) * Complex.Gamma (b - β + 1) *
      Complex.Gamma (c + γ + 1) * Complex.Gamma (c - γ + 1) /
      (Complex.Gamma (a - α + 1) * Complex.Gamma (b + β + 1))) *
    Hypergeometric.generalized ![c - a - b, -a + α, -b - β]
      ![c - a - β + 1, c - b + α + 1] 1
  else
    0

/-- Definitional unfolding of `RepresentationTheory.SU2.racahAnalyticCG`. -/
theorem racahAnalyticCG_def (a α b β c γ : ℂ) :
    racahAnalyticCG a α b β c γ =
      if γ = α + β then
        (racahDelta a b c / (Complex.Gamma (a + b - c + 1) *
          Complex.Gamma (c - b + α + 1) * Complex.Gamma (c - a - β + 1))) *
        Complex.sqrt ((2 * c + 1) * Complex.Gamma (a + α + 1) * Complex.Gamma (b - β + 1) *
          Complex.Gamma (c + γ + 1) * Complex.Gamma (c - γ + 1) /
          (Complex.Gamma (a - α + 1) * Complex.Gamma (b + β + 1))) *
        Hypergeometric.generalized ![c - a - b, -a + α, -b - β]
          ![c - a - β + 1, c - b + α + 1] 1
      else
        0 :=
  rfl

/-- Magnetic selection rule for `racahAnalyticCG`: vanishes whenever `γ ≠ α + β`. -/
theorem racahAnalyticCG_eq_zero_of_ne {a α b β c γ : ℂ} (h : γ ≠ α + β) :
    racahAnalyticCG a α b β c γ = 0 := by
  rw [racahAnalyticCG_def, ite_eq_right h]

/-! ### 3. Discrete Symmetries of the SU(2) Clebsch–Gordan Coefficients -/

private lemma two_mul_state_plus {twoJ : ℕ} {twoM : ℤ}
    (h : IsClebschGordanState twoJ twoM) :
    2 * (((twoJ : ℤ) + twoM).toNat / 2 : ℤ) = (twoJ : ℤ) + twoM := by
  rw [isClebschGordanState_iff, abs_le] at h
  rcases h with ⟨habs, k, hk⟩
  omega

private lemma two_mul_state_minus {twoJ : ℕ} {twoM : ℤ}
    (h : IsClebschGordanState twoJ twoM) :
    2 * (((twoJ : ℤ) - twoM).toNat / 2 : ℤ) = (twoJ : ℤ) - twoM := by
  rw [isClebschGordanState_iff, abs_le] at h
  rcases h with ⟨habs, k, hk⟩
  omega

private lemma two_mul_triple_sub {twoA twoB twoC : ℕ}
    (htri : TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC) :
    2 * (((twoA + twoB - twoC) / 2 : ℕ) : ℤ) = (twoA : ℤ) + twoB - twoC := by
  rw [TauCeti.SU2.isClebschGordanTriple_iff] at htri
  rcases htri with ⟨h1, h2, h3, m, hm⟩
  omega

private lemma two_mul_triple_add {twoA twoB twoC : ℕ}
    (htri : TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC) :
    2 * (((twoA + twoB + twoC) / 2 : ℕ) : ℤ) = (twoA : ℤ) + twoB + twoC := by
  rw [TauCeti.SU2.isClebschGordanTriple_iff] at htri
  rcases htri with ⟨h1, h2, h3, m, hm⟩
  omega

private lemma neg_one_pow_sub_eq_mul {R : Type*} [CommRing R] {n z : ℕ} (hzn : z ≤ n) :
    (-1 : R) ^ (n - z) = (-1 : R) ^ n * (-1 : R) ^ z := by
  calc (-1 : R) ^ (n - z)
      = (-1 : R) ^ (n - z) * ((-1 : R) ^ z * (-1 : R) ^ z) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = ((-1 : R) ^ (n - z) * (-1 : R) ^ z) * (-1 : R) ^ z := by ring
    _ = (-1 : R) ^ n * (-1 : R) ^ z := by rw [← pow_add, Nat.sub_add_cancel hzn]

private lemma racah_sum_reflect {n am bp am' bp' : ℕ} {d1 d2 d1' d2' : ℤ}
    (hd1' : (n : ℤ) + d1' = am) (hd2' : (n : ℤ) + d2' = bp)
    (ham' : (am' : ℤ) - n = d1) (hbp' : (bp' : ℤ) - n = d2) :
    ∑ z ∈ Finset.range (n + 1),
        (if 0 ≤ (z : ℤ) + d1' ∧ 0 ≤ (z : ℤ) + d2' ∧ z ≤ am' ∧ z ≤ bp' then
          (-1 : ℝ) ^ z / (((z ! * (n - z)! * (am' - z)! * (bp' - z)! *
            ((z : ℤ) + d1').toNat ! * ((z : ℤ) + d2').toNat ! : ℕ) : ℝ))
        else 0) =
      (-1 : ℝ) ^ n * ∑ z ∈ Finset.range (n + 1),
        (if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℝ) ^ z / (((z ! * (n - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℝ))
        else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzn : z ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
  have hsub : n + 1 - 1 - z = n - z := by omega
  rw [hsub]
  have hcond : (0 ≤ ((n - z : ℕ) : ℤ) + d1' ∧ 0 ≤ ((n - z : ℕ) : ℤ) + d2' ∧
      n - z ≤ am' ∧ n - z ≤ bp') ↔
      (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp) := by omega
  by_cases hL : 0 ≤ ((n - z : ℕ) : ℤ) + d1' ∧ 0 ≤ ((n - z : ℕ) : ℤ) + d2' ∧
      n - z ≤ am' ∧ n - z ≤ bp'
  · have hR := hcond.mp hL
    rw [ite_eq_left hL, ite_eq_left hR, neg_one_pow_sub_eq_mul hzn, mul_div_assoc']
    congr 2
    have e1 : n - (n - z) = z := by omega
    have e2 : am' - (n - z) = ((z : ℤ) + d1).toNat := by omega
    have e3 : bp' - (n - z) = ((z : ℤ) + d2).toNat := by omega
    have e4 : (((n - z : ℕ) : ℤ) + d1').toNat = am - z := by omega
    have e5 : (((n - z : ℕ) : ℤ) + d2').toNat = bp - z := by omega
    rw [e1, e2, e3, e4, e5]
    ring
  · have hR : ¬ (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp) :=
      fun h ↦ hL (hcond.mpr h)
    rw [ite_eq_right hL, ite_eq_right hR, mul_zero]

/-- **Magnetic reflection symmetry**: negating all three magnetic weights multiplies
`su2ClebschGordan` by `(-1) ^ ((twoA + twoB - twoC) / 2)`. -/
theorem su2ClebschGordan_neg (twoA twoB twoC : ℕ)
    (twoAlpha twoBeta twoGamma : ℤ) :
    su2ClebschGordan twoA twoB twoC (-twoAlpha) (-twoBeta) (-twoGamma) =
      (-1 : ℝ) ^ ((twoA + twoB - twoC) / 2) *
        su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma := by
  by_cases hvalid : TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC ∧
      IsClebschGordanState twoA twoAlpha ∧ IsClebschGordanState twoB twoBeta ∧
      IsClebschGordanState twoC twoGamma ∧ twoAlpha + twoBeta = twoGamma
  · rcases hvalid with ⟨htri, ha, hb, hc, hm⟩
    have hm' : -twoAlpha + -twoBeta = -twoGamma := by omega
    rw [su2ClebschGordan_of_valid htri ha.neg hb.neg hc.neg hm',
      su2ClebschGordan_of_valid htri ha hb hc hm]
    dsimp only
    have hab_c := two_mul_triple_sub htri
    have hap := two_mul_state_plus ha
    have ham := two_mul_state_minus ha
    have hbp := two_mul_state_plus hb
    have hbm := two_mul_state_minus hb
    have hd1 : 2 * (((twoC : ℤ) - twoB + twoAlpha) / 2) = (twoC : ℤ) - twoB + twoAlpha := by
      omega
    have hd2 : 2 * (((twoC : ℤ) - twoA - twoBeta) / 2) = (twoC : ℤ) - twoA - twoBeta := by
      omega
    have hd1' : 2 * (((twoC : ℤ) - twoB + -twoAlpha) / 2) =
        (twoC : ℤ) - twoB + -twoAlpha := by omega
    have hd2' : 2 * (((twoC : ℤ) - twoA - -twoBeta) / 2) =
        (twoC : ℤ) - twoA - -twoBeta := by omega
    have hap' : 2 * (((twoA : ℤ) - -twoAlpha).toNat / 2 : ℤ) = (twoA : ℤ) + twoAlpha := by
      simpa [sub_neg_eq_add] using hap
    have hbm' : 2 * (((twoB : ℤ) + -twoBeta).toNat / 2 : ℤ) = (twoB : ℤ) - twoBeta := by
      simpa [← sub_eq_add_neg] using hbm
    have hsqrt : Real.sqrt ((((twoC + 1) * ((twoA + twoB - twoC) / 2)! *
        ((twoA + twoC - twoB) / 2)! * ((twoB + twoC - twoA) / 2)! *
        (((twoA : ℤ) + -twoAlpha).toNat / 2)! *
        (((twoA : ℤ) - -twoAlpha).toNat / 2)! *
        (((twoB : ℤ) + -twoBeta).toNat / 2)! *
        (((twoB : ℤ) - -twoBeta).toNat / 2)! *
        (((twoC : ℤ) + -twoGamma).toNat / 2)! *
        (((twoC : ℤ) - -twoGamma).toNat / 2)! : ℕ) : ℝ) /
        (((twoA + twoB + twoC) / 2 + 1)! : ℝ)) =
        Real.sqrt ((((twoC + 1) * ((twoA + twoB - twoC) / 2)! *
        ((twoA + twoC - twoB) / 2)! * ((twoB + twoC - twoA) / 2)! *
        (((twoA : ℤ) + twoAlpha).toNat / 2)! *
        (((twoA : ℤ) - twoAlpha).toNat / 2)! *
        (((twoB : ℤ) + twoBeta).toNat / 2)! *
        (((twoB : ℤ) - twoBeta).toNat / 2)! *
        (((twoC : ℤ) + twoGamma).toNat / 2)! *
        (((twoC : ℤ) - twoGamma).toNat / 2)! : ℕ) : ℝ) /
        (((twoA + twoB + twoC) / 2 + 1)! : ℝ)) := by
      have e1 : ((twoA : ℤ) + -twoAlpha).toNat = ((twoA : ℤ) - twoAlpha).toNat := by
        rw [← sub_eq_add_neg]
      have e2 : ((twoA : ℤ) - -twoAlpha).toNat = ((twoA : ℤ) + twoAlpha).toNat := by
        rw [sub_neg_eq_add]
      have e3 : ((twoB : ℤ) + -twoBeta).toNat = ((twoB : ℤ) - twoBeta).toNat := by
        rw [← sub_eq_add_neg]
      have e4 : ((twoB : ℤ) - -twoBeta).toNat = ((twoB : ℤ) + twoBeta).toNat := by
        rw [sub_neg_eq_add]
      have e5 : ((twoC : ℤ) + -twoGamma).toNat = ((twoC : ℤ) - twoGamma).toNat := by
        rw [← sub_eq_add_neg]
      have e6 : ((twoC : ℤ) - -twoGamma).toNat = ((twoC : ℤ) + twoGamma).toNat := by
        rw [sub_neg_eq_add]
      rw [e1, e2, e3, e4, e5, e6]
      congr 2; push_cast; ring
    have hsum := racah_sum_reflect
      (n := (twoA + twoB - twoC) / 2)
      (am := ((twoA : ℤ) - twoAlpha).toNat / 2)
      (bp := ((twoB : ℤ) + twoBeta).toNat / 2)
      (am' := ((twoA : ℤ) - -twoAlpha).toNat / 2)
      (bp' := ((twoB : ℤ) + -twoBeta).toNat / 2)
      (d1 := ((twoC : ℤ) - twoB + twoAlpha) / 2)
      (d2 := ((twoC : ℤ) - twoA - twoBeta) / 2)
      (d1' := ((twoC : ℤ) - twoB + -twoAlpha) / 2)
      (d2' := ((twoC : ℤ) - twoA - -twoBeta) / 2)
      (by omega)
      (by omega)
      (by omega)
      (by omega)
    rw [hsqrt, hsum]
    ring
  · have hvalid' : ¬ (TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC ∧
        IsClebschGordanState twoA (-twoAlpha) ∧ IsClebschGordanState twoB (-twoBeta) ∧
        IsClebschGordanState twoC (-twoGamma) ∧ -twoAlpha + -twoBeta = -twoGamma) := by
      rintro ⟨htri, ha, hb, hc, hm⟩
      exact hvalid ⟨htri, (isClebschGordanState_neg_iff _ _).mp ha,
        (isClebschGordanState_neg_iff _ _).mp hb, (isClebschGordanState_neg_iff _ _).mp hc,
        by omega⟩
    rw [su2ClebschGordan_def, ite_eq_left hvalid', su2ClebschGordan_def, ite_eq_left hvalid,
      mul_zero]

/-- **Angular-momentum exchange symmetry**: swapping `(twoA, twoAlpha)` and `(twoB, twoBeta)`
multiplies `su2ClebschGordan` by `(-1) ^ ((twoA + twoB - twoC) / 2)`. -/
theorem su2ClebschGordan_swap (twoA twoB twoC : ℕ)
    (twoAlpha twoBeta twoGamma : ℤ) :
    su2ClebschGordan twoB twoA twoC twoBeta twoAlpha twoGamma =
      (-1 : ℝ) ^ ((twoA + twoB - twoC) / 2) *
        su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma := by
  by_cases hvalid : TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC ∧
      IsClebschGordanState twoA twoAlpha ∧ IsClebschGordanState twoB twoBeta ∧
      IsClebschGordanState twoC twoGamma ∧ twoAlpha + twoBeta = twoGamma
  · rcases hvalid with ⟨htri, ha, hb, hc, hm⟩
    have hm' : twoBeta + twoAlpha = twoGamma := by omega
    rw [su2ClebschGordan_of_valid htri.symm_ab hb ha hc hm',
      su2ClebschGordan_of_valid htri ha hb hc hm]
    dsimp only
    have hab_c := two_mul_triple_sub htri
    have hap := two_mul_state_plus ha
    have ham := two_mul_state_minus ha
    have hbp := two_mul_state_plus hb
    have hbm := two_mul_state_minus hb
    have hd1 : 2 * (((twoC : ℤ) - twoB + twoAlpha) / 2) = (twoC : ℤ) - twoB + twoAlpha := by
      omega
    have hd2 : 2 * (((twoC : ℤ) - twoA - twoBeta) / 2) = (twoC : ℤ) - twoA - twoBeta := by
      omega
    have hd1' : 2 * (((twoC : ℤ) - twoA + twoBeta) / 2) = (twoC : ℤ) - twoA + twoBeta := by
      omega
    have hd2' : 2 * (((twoC : ℤ) - twoB - twoAlpha) / 2) =
        (twoC : ℤ) - twoB - twoAlpha := by omega
    have en : (twoB + twoA - twoC) / 2 = (twoA + twoB - twoC) / 2 := by rw [Nat.add_comm twoB twoA]
    have eabc : (twoB + twoA + twoC) / 2 = (twoA + twoB + twoC) / 2 := by
      rw [Nat.add_comm twoB twoA]
    have hsqrt : Real.sqrt ((((twoC + 1) * ((twoB + twoA - twoC) / 2)! *
        ((twoB + twoC - twoA) / 2)! * ((twoA + twoC - twoB) / 2)! *
        (((twoB : ℤ) + twoBeta).toNat / 2)! *
        (((twoB : ℤ) - twoBeta).toNat / 2)! *
        (((twoA : ℤ) + twoAlpha).toNat / 2)! *
        (((twoA : ℤ) - twoAlpha).toNat / 2)! *
        (((twoC : ℤ) + twoGamma).toNat / 2)! *
        (((twoC : ℤ) - twoGamma).toNat / 2)! : ℕ) : ℝ) /
        (((twoB + twoA + twoC) / 2 + 1)! : ℝ)) =
        Real.sqrt ((((twoC + 1) * ((twoA + twoB - twoC) / 2)! *
        ((twoA + twoC - twoB) / 2)! * ((twoB + twoC - twoA) / 2)! *
        (((twoA : ℤ) + twoAlpha).toNat / 2)! *
        (((twoA : ℤ) - twoAlpha).toNat / 2)! *
        (((twoB : ℤ) + twoBeta).toNat / 2)! *
        (((twoB : ℤ) - twoBeta).toNat / 2)! *
        (((twoC : ℤ) + twoGamma).toNat / 2)! *
        (((twoC : ℤ) - twoGamma).toNat / 2)! : ℕ) : ℝ) /
        (((twoA + twoB + twoC) / 2 + 1)! : ℝ)) := by
      rw [en, eabc]
      congr 2; push_cast; ring
    have hsum := racah_sum_reflect
      (n := (twoA + twoB - twoC) / 2)
      (am := ((twoB : ℤ) + twoBeta).toNat / 2)
      (bp := ((twoA : ℤ) - twoAlpha).toNat / 2)
      (am' := ((twoA : ℤ) + twoAlpha).toNat / 2)
      (bp' := ((twoB : ℤ) - twoBeta).toNat / 2)
      (d1 := ((twoC : ℤ) - twoB + twoAlpha) / 2)
      (d2 := ((twoC : ℤ) - twoA - twoBeta) / 2)
      (d1' := ((twoC : ℤ) - twoA + twoBeta) / 2)
      (d2' := ((twoC : ℤ) - twoB - twoAlpha) / 2)
      (by omega)
      (by omega)
      (by omega)
      (by omega)
    have hsum_lhs :
        ∑ z ∈ Finset.range ((twoA + twoB - twoC) / 2 + 1),
          (if 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA + twoBeta) / 2 ∧
              0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB - twoAlpha) / 2 ∧
              z ≤ ((twoB : ℤ) - twoBeta).toNat / 2 ∧
              z ≤ ((twoA : ℤ) + twoAlpha).toNat / 2 then
            (-1 : ℝ) ^ z / (((z ! * ((twoA + twoB - twoC) / 2 - z)! *
              (((twoB : ℤ) - twoBeta).toNat / 2 - z)! *
              (((twoA : ℤ) + twoAlpha).toNat / 2 - z)! *
              ((z : ℤ) + ((twoC : ℤ) - twoA + twoBeta) / 2).toNat ! *
              ((z : ℤ) + ((twoC : ℤ) - twoB - twoAlpha) / 2).toNat ! : ℕ) : ℝ))
          else 0) =
        ∑ z ∈ Finset.range ((twoA + twoB - twoC) / 2 + 1),
          (if 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA + twoBeta) / 2 ∧
              0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB - twoAlpha) / 2 ∧
              z ≤ ((twoA : ℤ) + twoAlpha).toNat / 2 ∧
              z ≤ ((twoB : ℤ) - twoBeta).toNat / 2 then
            (-1 : ℝ) ^ z / (((z ! * ((twoA + twoB - twoC) / 2 - z)! *
              (((twoA : ℤ) + twoAlpha).toNat / 2 - z)! *
              (((twoB : ℤ) - twoBeta).toNat / 2 - z)! *
              ((z : ℤ) + ((twoC : ℤ) - twoA + twoBeta) / 2).toNat ! *
              ((z : ℤ) + ((twoC : ℤ) - twoB - twoAlpha) / 2).toNat ! : ℕ) : ℝ))
          else 0) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h1 : 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA + twoBeta) / 2 ∧
          0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB - twoAlpha) / 2 ∧
          z ≤ ((twoB : ℤ) - twoBeta).toNat / 2 ∧
          z ≤ ((twoA : ℤ) + twoAlpha).toNat / 2
      · have h2 : 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA + twoBeta) / 2 ∧
            0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB - twoAlpha) / 2 ∧
            z ≤ ((twoA : ℤ) + twoAlpha).toNat / 2 ∧
            z ≤ ((twoB : ℤ) - twoBeta).toNat / 2 := ⟨h1.1, h1.2.1, h1.2.2.2, h1.2.2.1⟩
        rw [ite_eq_left h1, ite_eq_left h2,
          Nat.mul_right_comm (z ! * ((twoA + twoB - twoC) / 2 - z)!)
            (((twoB : ℤ) - twoBeta).toNat / 2 - z)!
            (((twoA : ℤ) + twoAlpha).toNat / 2 - z)!]
      · have h2 : ¬ (0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA + twoBeta) / 2 ∧
            0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB - twoAlpha) / 2 ∧
            z ≤ ((twoA : ℤ) + twoAlpha).toNat / 2 ∧
            z ≤ ((twoB : ℤ) - twoBeta).toNat / 2) :=
          fun h ↦ h1 ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
        rw [ite_eq_right h1, ite_eq_right h2]
    have hsum_rhs :
        ∑ z ∈ Finset.range ((twoA + twoB - twoC) / 2 + 1),
          (if 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2 ∧
              0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2 ∧
              z ≤ ((twoB : ℤ) + twoBeta).toNat / 2 ∧
              z ≤ ((twoA : ℤ) - twoAlpha).toNat / 2 then
            (-1 : ℝ) ^ z / (((z ! * ((twoA + twoB - twoC) / 2 - z)! *
              (((twoB : ℤ) + twoBeta).toNat / 2 - z)! *
              (((twoA : ℤ) - twoAlpha).toNat / 2 - z)! *
              ((z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2).toNat ! *
              ((z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2).toNat ! : ℕ) : ℝ))
          else 0) =
        ∑ z ∈ Finset.range ((twoA + twoB - twoC) / 2 + 1),
          (if 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2 ∧
              0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2 ∧
              z ≤ ((twoA : ℤ) - twoAlpha).toNat / 2 ∧
              z ≤ ((twoB : ℤ) + twoBeta).toNat / 2 then
            (-1 : ℝ) ^ z / (((z ! * ((twoA + twoB - twoC) / 2 - z)! *
              (((twoA : ℤ) - twoAlpha).toNat / 2 - z)! *
              (((twoB : ℤ) + twoBeta).toNat / 2 - z)! *
              ((z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2).toNat ! *
              ((z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2).toNat ! : ℕ) : ℝ))
          else 0) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h1 : 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2 ∧
          0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2 ∧
          z ≤ ((twoB : ℤ) + twoBeta).toNat / 2 ∧
          z ≤ ((twoA : ℤ) - twoAlpha).toNat / 2
      · have h2 : 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2 ∧
            0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2 ∧
            z ≤ ((twoA : ℤ) - twoAlpha).toNat / 2 ∧
            z ≤ ((twoB : ℤ) + twoBeta).toNat / 2 := ⟨h1.1, h1.2.1, h1.2.2.2, h1.2.2.1⟩
        rw [ite_eq_left h1, ite_eq_left h2,
          Nat.mul_right_comm (z ! * ((twoA + twoB - twoC) / 2 - z)!)
            (((twoB : ℤ) + twoBeta).toNat / 2 - z)!
            (((twoA : ℤ) - twoAlpha).toNat / 2 - z)!]
      · have h2 : ¬ (0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2 ∧
            0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2 ∧
            z ≤ ((twoA : ℤ) - twoAlpha).toNat / 2 ∧
            z ≤ ((twoB : ℤ) + twoBeta).toNat / 2) :=
          fun h ↦ h1 ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hsqrt, en, hsum_lhs, hsum, hsum_rhs]
    ring
  · have hvalid' : ¬ (TauCeti.SU2.IsClebschGordanTriple twoB twoA twoC ∧
        IsClebschGordanState twoB twoBeta ∧ IsClebschGordanState twoA twoAlpha ∧
        IsClebschGordanState twoC twoGamma ∧ twoBeta + twoAlpha = twoGamma) := by
      rintro ⟨htri, hb, ha, hc, hm⟩
      exact hvalid ⟨htri.symm_ab, ha, hb, hc, by omega⟩
    rw [su2ClebschGordan_def, ite_eq_left hvalid', su2ClebschGordan_def, ite_eq_left hvalid,
      mul_zero]

/-! ### 4. Hypergeometric Bridges (`racahAnalyticCG` and Reversed `₃F₂(1)`) -/

private lemma complex_sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [← Complex.re_add_im (x : ℂ).sqrt, Complex.re_sqrt_ofReal]
  simp [Complex.sqrt, Complex.cpow_inv_two_im_eq_sqrt, abs_of_nonneg hx]

private lemma complex_gamma_eq_factorial_of_eq {k : ℕ} {z : ℂ} (hz : z = (k : ℂ)) :
    Complex.Gamma (z + 1) = (k ! : ℂ) := by
  rw [hz, Complex.Gamma_nat_eq_factorial]

private lemma ascPochhammer_eval_neg_natCast_eq_div {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hkn : k ≤ n) :
    (ascPochhammer K k).eval (-(n : K)) =
      (-1 : K) ^ k * (n ! : K) / ((n - k)! : K) := by
  have h := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := K) n k
  have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hch : (n.choose k : K) * (k ! : K) * ((n - k)! : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [div_eq_iff hfk] at h
  rw [eq_div_iff hfnk, h]
  linear_combination (-1 : K) ^ k * hch

private lemma ascPochhammer_eval_natCast_add_one_eq_div {K : Type*} [Field K] [CharZero K]
    (d k : ℕ) :
    (ascPochhammer K k).eval ((d : K) + 1) =
      ((d + k)! : K) / (d ! : K) := by
  induction k with
  | zero =>
    have hfd : (d ! : K) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    simp [hfd]
  | succ k ih =>
    have hfd : (d ! : K) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    rw [ascPochhammer_succ_eval, ih, ← Nat.add_assoc, Nat.factorial_succ (d + k)]
    push_cast
    field_simp [hfd]
    ring

private lemma racahAnalyticCG_generalizedCoeff_term
    {ab_c am bp d1N d2N z : ℕ} (hzab : z ≤ ab_c) :
    Hypergeometric.generalizedCoeff
        ![-(ab_c : ℂ), -(am : ℂ), -(bp : ℂ)]
        ![(d2N : ℂ) + 1, (d1N : ℂ) + 1] 1 z =
      (ab_c ! * am ! * bp ! * d1N ! * d2N ! : ℂ) *
        if z ≤ am ∧ z ≤ bp then
          (-1 : ℂ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            (z + d1N)! * (z + d2N)! : ℕ) : ℂ))
        else 0 := by
  by_cases hz : z ≤ am ∧ z ≤ bp
  · rw [ite_eq_left hz]
    have hfk : ∀ m : ℕ, (m ! : ℂ) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    rw [ascPochhammer_eval_neg_natCast_eq_div hzab,
      ascPochhammer_eval_neg_natCast_eq_div hz.1,
      ascPochhammer_eval_neg_natCast_eq_div hz.2,
      ascPochhammer_eval_natCast_add_one_eq_div d2N z,
      ascPochhammer_eval_natCast_add_one_eq_div d1N z]
    have hz2 : ((-1 : ℂ) ^ z) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hadd1 : d1N + z = z + d1N := Nat.add_comm d1N z
    have hadd2 : d2N + z = z + d2N := Nat.add_comm d2N z
    rw [hadd1, hadd2]
    push_cast
    field_simp [hfk z, hfk (ab_c - z), hfk (am - z), hfk (bp - z),
      hfk (z + d1N), hfk (z + d2N), hfk d1N, hfk d2N]
    rw [hz2]
    ring
  · rw [ite_eq_right hz, mul_zero]
    rw [not_and_or, not_le, not_le] at hz
    rcases hz with hlt | hlt
    · exact Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt _ 1 (i₀ := 1) rfl hlt
    · exact Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt _ 1 (i₀ := 2) rfl hlt

private lemma racah_sqrt_prefactor_mul
    (twoC ab_c ac_b bc_a abc1 ap am bp bm cp cm : ℕ) :
    Real.sqrt ((((ab_c ! * ac_b ! * bc_a ! : ℕ) : ℝ) / (abc1 ! : ℝ))) *
        Real.sqrt ((((twoC + 1) * ap ! * bm ! * cp ! * cm ! : ℕ) : ℝ) /
          ((am ! * bp ! : ℕ) : ℝ)) * (am ! * bp ! : ℝ) =
      Real.sqrt ((((twoC + 1) * ab_c ! * ac_b ! * bc_a ! *
        ap ! * am ! * bp ! * bm ! * cp ! * cm ! : ℕ) : ℝ) / (abc1 ! : ℝ)) := by
  have hamp : (am ! * bp ! : ℝ) = Real.sqrt ((am ! * bp ! : ℝ) ^ 2) :=
    (Real.sqrt_sq (by positivity)).symm
  conv_lhs => rw [hamp]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  have hnz : (am ! : ℝ) * (bp ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hnz]

private lemma racah_cg_field_cancel {s1 s2 a b c d e S : ℂ}
    (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    (s1 * s2 * (b * c)) * S = (s1 / (a * d * e) * s2) * ((a * b * c * d * e) * S) := by
  field_simp [ha, hd, he]

/-- **Agreement of the real Racah sum and complex analytic continuation**: when
`(twoA, twoB, twoC)` is an admissible triple, all three magnetic weights are admissible with
`twoAlpha + twoBeta = twoGamma`, and `0 ≤ twoC - twoB + twoAlpha` and
`0 ≤ twoC - twoA - twoBeta`, `su2ClebschGordan` agrees with `racahAnalyticCG` at half-integer
complex parameters. -/
theorem su2ClebschGordan_eq_racahAnalyticCG
    {twoA twoB twoC : ℕ} {twoAlpha twoBeta twoGamma : ℤ}
    (htri : TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC)
    (ha : IsClebschGordanState twoA twoAlpha)
    (hb : IsClebschGordanState twoB twoBeta)
    (hc : IsClebschGordanState twoC twoGamma)
    (hm : twoAlpha + twoBeta = twoGamma)
    (hd1 : 0 ≤ (twoC : ℤ) - twoB + twoAlpha)
    (hd2 : 0 ≤ (twoC : ℤ) - twoA - twoBeta) :
    (su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma : ℂ) =
      racahAnalyticCG ((twoA : ℂ) / 2) ((twoAlpha : ℂ) / 2)
        ((twoB : ℂ) / 2) ((twoBeta : ℂ) / 2)
        ((twoC : ℂ) / 2) ((twoGamma : ℂ) / 2) := by
  rw [su2ClebschGordan_of_valid htri ha hb hc hm, racahAnalyticCG_def]
  have hmC : (twoGamma : ℂ) / 2 = (twoAlpha : ℂ) / 2 + (twoBeta : ℂ) / 2 := by
    have h : (twoGamma : ℂ) = (twoAlpha : ℂ) + (twoBeta : ℂ) := by exact_mod_cast hm.symm
    rw [h]; ring
  rw [ite_eq_left hmC, racahDelta_def]
  dsimp only
  have hab_c2 : (twoA : ℤ) + twoB - twoC = 2 * (((twoA + twoB - twoC) / 2 : ℕ) : ℤ) :=
    (two_mul_triple_sub htri).symm
  have hac_b2 : (twoA : ℤ) + twoC - twoB = 2 * (((twoA + twoC - twoB) / 2 : ℕ) : ℤ) :=
    (two_mul_triple_sub htri.symm_bc).symm
  have hbc_a2 : (twoB : ℤ) + twoC - twoA = 2 * (((twoB + twoC - twoA) / 2 : ℕ) : ℤ) := by
    have h := two_mul_triple_sub htri.symm_ac
    omega
  have habc2 : (twoA : ℤ) + twoB + twoC = 2 * (((twoA + twoB + twoC) / 2 : ℕ) : ℤ) :=
    (two_mul_triple_add htri).symm
  have hap2 : (twoA : ℤ) + twoAlpha = 2 * (((twoA : ℤ) + twoAlpha).toNat / 2 : ℤ) :=
    (two_mul_state_plus ha).symm
  have ham2 : (twoA : ℤ) - twoAlpha = 2 * (((twoA : ℤ) - twoAlpha).toNat / 2 : ℤ) :=
    (two_mul_state_minus ha).symm
  have hbp2 : (twoB : ℤ) + twoBeta = 2 * (((twoB : ℤ) + twoBeta).toNat / 2 : ℤ) :=
    (two_mul_state_plus hb).symm
  have hbm2 : (twoB : ℤ) - twoBeta = 2 * (((twoB : ℤ) - twoBeta).toNat / 2 : ℤ) :=
    (two_mul_state_minus hb).symm
  have hcp2 : (twoC : ℤ) + twoGamma = 2 * (((twoC : ℤ) + twoGamma).toNat / 2 : ℤ) :=
    (two_mul_state_plus hc).symm
  have hcm2 : (twoC : ℤ) - twoGamma = 2 * (((twoC : ℤ) - twoGamma).toNat / 2 : ℤ) :=
    (two_mul_state_minus hc).symm
  set ab_c := (twoA + twoB - twoC) / 2
  set ac_b := (twoA + twoC - twoB) / 2
  set bc_a := (twoB + twoC - twoA) / 2
  set abc1 := (twoA + twoB + twoC) / 2 + 1
  set ap := ((twoA : ℤ) + twoAlpha).toNat / 2
  set am := ((twoA : ℤ) - twoAlpha).toNat / 2
  set bp := ((twoB : ℤ) + twoBeta).toNat / 2
  set bm := ((twoB : ℤ) - twoBeta).toNat / 2
  set cp := ((twoC : ℤ) + twoGamma).toNat / 2
  set cm := ((twoC : ℤ) - twoGamma).toNat / 2
  set d1N := ((twoC : ℤ) - twoB + twoAlpha).toNat / 2
  set d2N := ((twoC : ℤ) - twoA - twoBeta).toNat / 2
  have hd1_2 : 2 * (d1N : ℤ) = (twoC : ℤ) - twoB + twoAlpha := by omega
  have hd2_2 : 2 * (d2N : ℤ) = (twoC : ℤ) - twoA - twoBeta := by omega
  have hd1_eq : ((twoC : ℤ) - twoB + twoAlpha) / 2 = (d1N : ℤ) := by omega
  have hd2_eq : ((twoC : ℤ) - twoA - twoBeta) / 2 = (d2N : ℤ) := by omega
  have e_abc : (twoA : ℂ) / 2 + (twoB : ℂ) / 2 - (twoC : ℂ) / 2 = (ab_c : ℂ) := by
    have h : (twoA : ℂ) + (twoB : ℂ) - (twoC : ℂ) = 2 * (ab_c : ℂ) := by exact_mod_cast hab_c2
    linear_combination h / 2
  have e_acb : (twoA : ℂ) / 2 - (twoB : ℂ) / 2 + (twoC : ℂ) / 2 = (ac_b : ℂ) := by
    have h : (twoA : ℂ) + (twoC : ℂ) - (twoB : ℂ) = 2 * (ac_b : ℂ) := by exact_mod_cast hac_b2
    linear_combination h / 2
  have e_bca : (twoB : ℂ) / 2 - (twoA : ℂ) / 2 + (twoC : ℂ) / 2 = (bc_a : ℂ) := by
    have h : (twoB : ℂ) + (twoC : ℂ) - (twoA : ℂ) = 2 * (bc_a : ℂ) := by exact_mod_cast hbc_a2
    linear_combination h / 2
  have e_abc1 : (twoA : ℂ) / 2 + (twoB : ℂ) / 2 + (twoC : ℂ) / 2 + 2 = (abc1 : ℂ) + 1 := by
    have habc1 : (twoA : ℤ) + twoB + twoC = 2 * ((abc1 : ℤ) - 1) := by omega
    have h : (twoA : ℂ) + (twoB : ℂ) + (twoC : ℂ) = 2 * ((abc1 : ℂ) - 1) := by
      exact_mod_cast habc1
    linear_combination h / 2
  have e_d1 : (twoC : ℂ) / 2 - (twoB : ℂ) / 2 + (twoAlpha : ℂ) / 2 = (d1N : ℂ) := by
    have h : (twoC : ℂ) - (twoB : ℂ) + (twoAlpha : ℂ) = 2 * (d1N : ℂ) := by
      exact_mod_cast hd1_2.symm
    linear_combination h / 2
  have e_d2 : (twoC : ℂ) / 2 - (twoA : ℂ) / 2 - (twoBeta : ℂ) / 2 = (d2N : ℂ) := by
    have h : (twoC : ℂ) - (twoA : ℂ) - (twoBeta : ℂ) = 2 * (d2N : ℂ) := by
      exact_mod_cast hd2_2.symm
    linear_combination h / 2
  have e_ap : (twoA : ℂ) / 2 + (twoAlpha : ℂ) / 2 = (ap : ℂ) := by
    have h : (twoA : ℂ) + (twoAlpha : ℂ) = 2 * (ap : ℂ) := by exact_mod_cast hap2
    linear_combination h / 2
  have e_am : (twoA : ℂ) / 2 - (twoAlpha : ℂ) / 2 = (am : ℂ) := by
    have h : (twoA : ℂ) - (twoAlpha : ℂ) = 2 * (am : ℂ) := by exact_mod_cast ham2
    linear_combination h / 2
  have e_bp : (twoB : ℂ) / 2 + (twoBeta : ℂ) / 2 = (bp : ℂ) := by
    have h : (twoB : ℂ) + (twoBeta : ℂ) = 2 * (bp : ℂ) := by exact_mod_cast hbp2
    linear_combination h / 2
  have e_bm : (twoB : ℂ) / 2 - (twoBeta : ℂ) / 2 = (bm : ℂ) := by
    have h : (twoB : ℂ) - (twoBeta : ℂ) = 2 * (bm : ℂ) := by exact_mod_cast hbm2
    linear_combination h / 2
  have e_cp : (twoC : ℂ) / 2 + (twoGamma : ℂ) / 2 = (cp : ℂ) := by
    have h : (twoC : ℂ) + (twoGamma : ℂ) = 2 * (cp : ℂ) := by exact_mod_cast hcp2
    linear_combination h / 2
  have e_cm : (twoC : ℂ) / 2 - (twoGamma : ℂ) / 2 = (cm : ℂ) := by
    have h : (twoC : ℂ) - (twoGamma : ℂ) = 2 * (cm : ℂ) := by exact_mod_cast hcm2
    linear_combination h / 2
  rw [complex_gamma_eq_factorial_of_eq e_abc, complex_gamma_eq_factorial_of_eq e_acb,
    complex_gamma_eq_factorial_of_eq e_bca, e_abc1, Complex.Gamma_nat_eq_factorial,
    complex_gamma_eq_factorial_of_eq e_d1, complex_gamma_eq_factorial_of_eq e_d2,
    complex_gamma_eq_factorial_of_eq e_ap, complex_gamma_eq_factorial_of_eq e_bm,
    complex_gamma_eq_factorial_of_eq e_cp, complex_gamma_eq_factorial_of_eq e_cm,
    complex_gamma_eq_factorial_of_eq e_am, complex_gamma_eq_factorial_of_eq e_bp]
  have h2c : 2 * ((twoC : ℂ) / 2) + 1 = ((twoC + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h2c]
  have hsq1_arg : ((ab_c ! : ℂ) * (ac_b ! : ℂ) * (bc_a ! : ℂ) / (abc1 ! : ℂ)) =
      (((((ab_c ! * ac_b ! * bc_a ! : ℕ) : ℝ) / (abc1 ! : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  have hsq2_arg : (((twoC + 1 : ℕ) : ℂ) * (ap ! : ℂ) * (bm ! : ℂ) * (cp ! : ℂ) * (cm ! : ℂ) /
      ((am ! : ℂ) * (bp ! : ℂ))) =
      (((((twoC + 1) * ap ! * bm ! * cp ! * cm ! : ℕ) : ℝ) /
        ((am ! * bp ! : ℕ) : ℝ)) : ℝ) := by
    push_cast; ring
  rw [hsq1_arg, complex_sqrt_ofReal_of_nonneg (by positivity),
    hsq2_arg, complex_sqrt_ofReal_of_nonneg (by positivity)]
  have hu : ![((twoC : ℂ) / 2 - (twoA : ℂ) / 2 - (twoB : ℂ) / 2),
      -((twoA : ℂ) / 2) + (twoAlpha : ℂ) / 2,
      -((twoB : ℂ) / 2) - (twoBeta : ℂ) / 2] =
      ![-(ab_c : ℂ), -(am : ℂ), -(bp : ℂ)] := by
    funext i; fin_cases i <;> simp
    · linear_combination -e_abc
    · linear_combination -e_am
    · linear_combination -e_bp
  have hl : ![((twoC : ℂ) / 2 - (twoA : ℂ) / 2 - (twoBeta : ℂ) / 2 + 1),
      ((twoC : ℂ) / 2 - (twoB : ℂ) / 2 + (twoAlpha : ℂ) / 2 + 1)] =
      ![(d2N : ℂ) + 1, (d1N : ℂ) + 1] := by
    funext j; fin_cases j <;> simp
    · linear_combination e_d2
    · linear_combination e_d1
  rw [hu, hl, ← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (m := ab_c) (i₀ := 0) rfl,
    Hypergeometric.terminatingGeneralized_def]
  have hsum_eq : ∑ k ∈ Finset.range (ab_c + 1),
      Hypergeometric.generalizedCoeff ![-(ab_c : ℂ), -(am : ℂ), -(bp : ℂ)]
        ![(d2N : ℂ) + 1, (d1N : ℂ) + 1] 1 k =
      (ab_c ! * am ! * bp ! * d1N ! * d2N ! : ℂ) *
        ∑ z ∈ Finset.range (ab_c + 1),
          if 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2 ∧
              0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2 ∧ z ≤ am ∧ z ≤ bp then
            (-1 : ℂ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
              ((z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2).toNat ! *
              ((z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2).toNat ! : ℕ) : ℂ))
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [racahAnalyticCG_generalizedCoeff_term (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)),
      hd1_eq, hd2_eq]
    congr 1
    have hcond : (z ≤ am ∧ z ≤ bp) ↔
        (0 ≤ (z : ℤ) + (d1N : ℤ) ∧ 0 ≤ (z : ℤ) + (d2N : ℤ) ∧ z ≤ am ∧ z ≤ bp) := by omega
    by_cases h1 : z ≤ am ∧ z ≤ bp <;>
      by_cases h2 : 0 ≤ (z : ℤ) + (d1N : ℤ) ∧ 0 ≤ (z : ℤ) + (d2N : ℤ) ∧ z ≤ am ∧ z ≤ bp
    · rw [ite_eq_left h1, ite_eq_left h2]
      have ed1 : ((z : ℤ) + (d1N : ℤ)).toNat = z + d1N := by omega
      have ed2 : ((z : ℤ) + (d2N : ℤ)).toNat = z + d2N := by omega
      rw [ed1, ed2]
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · rw [ite_eq_right h1, ite_eq_right h2]
  rw [hsum_eq]
  have hfk : ∀ m : ℕ, (m ! : ℂ) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hsqrt_prodC :
      (Real.sqrt ((((ab_c ! * ac_b ! * bc_a ! : ℕ) : ℝ) / (abc1 ! : ℝ))) : ℂ) *
        (Real.sqrt ((((twoC + 1) * ap ! * bm ! * cp ! * cm ! : ℕ) : ℝ) /
          ((am ! * bp ! : ℕ) : ℝ)) : ℂ) * ((am ! : ℂ) * (bp ! : ℂ)) =
      (Real.sqrt ((((twoC + 1) * ab_c ! * ac_b ! * bc_a ! *
        ap ! * am ! * bp ! * bm ! * cp ! * cm ! : ℕ) : ℝ) / (abc1 ! : ℝ)) : ℂ) := by
    exact_mod_cast racah_sqrt_prefactor_mul twoC ab_c ac_b bc_a abc1 ap am bp bm cp cm
  have hcast_sum :
      ((∑ z ∈ Finset.range (ab_c + 1),
        if 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2 ∧
            0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2 ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℝ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2).toNat ! *
            ((z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2).toNat ! : ℕ) : ℝ))
        else 0 : ℝ) : ℂ) =
      ∑ z ∈ Finset.range (ab_c + 1),
        if 0 ≤ (z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2 ∧
            0 ≤ (z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2 ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℂ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + ((twoC : ℤ) - twoB + twoAlpha) / 2).toNat ! *
            ((z : ℤ) + ((twoC : ℤ) - twoA - twoBeta) / 2).toNat ! : ℕ) : ℂ))
        else 0 := by
    push_cast
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp
  rw [Complex.ofReal_mul, hcast_sum, ← hsqrt_prodC]
  push_cast
  exact racah_cg_field_cancel (hfk ab_c) (hfk d1N) (hfk d2N)

private lemma ascPochhammer_eval_shift_int_eq_zero_of_neg
    {K : Type*} [Field K] [CharZero K] {k ac_b : ℕ} {d : ℤ}
    (hac : (ac_b : ℤ) = d + k) (hd : d < 0) :
    (ascPochhammer K k).eval ((d : K) + 1) = 0 := by
  set m := (-d - 1).toNat
  have hm_lt : m < k := by omega
  have hed : (d : K) + 1 = -(m : K) := by
    have h : d + 1 = -(m : ℤ) := by omega
    exact_mod_cast h
  rw [hed, ascPochhammer_eval_neg_natCast_of_lt hm_lt]

private lemma racah_sum_term_eq_sheppard_rat
    (ab_c ac_b am bp cm : ℕ) (d1 d2 : ℤ)
    (hd1_eq : (ac_b : ℤ) = d1 + am) (hd2_eq : (cm : ℤ) = d2 + am) (z : ℕ) :
    (ab_c ! * ac_b ! * am ! * bp ! * cm ! : ℚ) *
        (if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
        else 0) =
      if z ≤ am then
        (am.choose z : ℚ) * (-1 : ℚ) ^ z *
          (ascPochhammer ℚ z).eval (-(ab_c : ℚ)) *
          (ascPochhammer ℚ z).eval (-(bp : ℚ)) *
          (ascPochhammer ℚ (am - z)).eval ((d1 : ℚ) + 1 + z) *
          (ascPochhammer ℚ (am - z)).eval ((d2 : ℚ) + 1 + z)
      else 0 := by
  by_cases hzam : z ≤ am
  · rw [ite_eq_left hzam]
    by_cases hzab : z ≤ ab_c
    · by_cases hzbp : z ≤ bp
      · by_cases hd1z : 0 ≤ (z : ℤ) + d1
        · by_cases hd2z : 0 ≤ (z : ℤ) + d2
          · have hcond : 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧
                z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp := ⟨hd1z, hd2z, hzab, hzam, hzbp⟩
            rw [ite_eq_left hcond]
            set u1 := ((z : ℤ) + d1).toNat
            set u2 := ((z : ℤ) + d2).toNat
            have hu1_add : u1 + (am - z) = ac_b := by omega
            have hu2_add : u2 + (am - z) = cm := by omega
            have ed1 : (d1 : ℚ) + 1 + (z : ℚ) = (u1 : ℚ) + 1 := by
              have h : d1 + 1 + (z : ℤ) = (u1 : ℤ) + 1 := by omega
              exact_mod_cast h
            have ed2 : (d2 : ℚ) + 1 + (z : ℚ) = (u2 : ℚ) + 1 := by
              have h : d2 + 1 + (z : ℤ) = (u2 : ℤ) + 1 := by omega
              exact_mod_cast h
            rw [ed1, ed2, ascPochhammer_eval_neg_natCast_eq_div hzab,
              ascPochhammer_eval_neg_natCast_eq_div hzbp,
              ascPochhammer_eval_natCast_add_one_eq_div u1 (am - z),
              ascPochhammer_eval_natCast_add_one_eq_div u2 (am - z),
              hu1_add, hu2_add]
            have hfk : ∀ m : ℕ, (m ! : ℚ) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr m.factorial_ne_zero
            have hch : (am.choose z : ℚ) = (am ! : ℚ) / ((z ! : ℚ) * ((am - z)! : ℚ)) := by
              have h : (am.choose z : ℚ) * ((z ! : ℚ) * ((am - z)! : ℚ)) = (am ! : ℚ) := by
                have h' : am.choose z * (z ! * (am - z)!) = am ! := by
                  rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hzam
                exact_mod_cast h'
              exact (eq_div_iff (mul_ne_zero (hfk z) (hfk (am - z)))).mpr h
            have hz2 : ((-1 : ℚ) ^ z) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [hch]
            push_cast
            field_simp [hfk z, hfk (ab_c - z), hfk (am - z), hfk (bp - z), hfk u1, hfk u2]
            rw [hz2]
          · have hcond : ¬ (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧
                z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp) := fun h ↦ hd2z h.2.1
            rw [ite_eq_right hcond, mul_zero,
              show (d2 : ℚ) + 1 + (z : ℚ) = ((d2 + z : ℤ) : ℚ) + 1 by push_cast; ring,
              ascPochhammer_eval_shift_int_eq_zero_of_neg
                (k := am - z) (ac_b := cm) (d := d2 + z) (by omega) (by omega),
              mul_zero]
        · have hcond : ¬ (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧
              z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp) := fun h ↦ hd1z h.1
          rw [ite_eq_right hcond, mul_zero,
            show (d1 : ℚ) + 1 + (z : ℚ) = ((d1 + z : ℤ) : ℚ) + 1 by push_cast; ring,
            ascPochhammer_eval_shift_int_eq_zero_of_neg
              (k := am - z) (ac_b := ac_b) (d := d1 + z) (by omega) (by omega)]
          simp only [mul_zero, zero_mul]
      · have hcond : ¬ (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧
            z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp) := fun h ↦ hzbp h.2.2.2.2
        rw [ite_eq_right hcond, mul_zero,
          ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hzbp)]
        simp only [mul_zero, zero_mul]
    · have hcond : ¬ (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧
          z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp) := fun h ↦ hzab h.2.2.1
      rw [ite_eq_right hcond, mul_zero,
        ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_of_not_ge hzab)]
      simp only [mul_zero, zero_mul]
  · have hcond : ¬ (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧
        z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp) := fun h ↦ hzam h.2.2.2.1
    rw [ite_eq_right hcond, ite_eq_right hzam, mul_zero]

private lemma racah_rev_rhs_term_rat
    (am bp bm cp cm abm bag k : ℕ) (habm_eq : abm = bm + am) (hbp_eq : bp = bag + am)
    (hkam : k ≤ am) :
    (am.choose k : ℚ) *
        (ascPochhammer ℚ k).eval ((cp : ℚ) + 1) *
        (ascPochhammer ℚ k).eval (-(cm : ℚ)) *
        (ascPochhammer ℚ (am - k)).eval (-(abm : ℚ) + k) *
        (ascPochhammer ℚ (am - k)).eval (-(bp : ℚ)) =
      ((abm ! * bp ! : ℚ) / (bm ! * bag ! : ℚ)) *
        Hypergeometric.generalizedCoeff
          ![-(am : ℚ), (cp : ℚ) + 1, -(cm : ℚ)] ![-(abm : ℚ), (bag : ℚ) + 1] 1 k := by
  have hfk : ∀ m : ℕ, (m ! : ℚ) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hkabm : k ≤ abm := by omega
  have hamkabm : am ≤ abm := by omega
  have hamkbp : am - k ≤ bp := by omega
  have hbp_sub : bp - (am - k) = bag + k := by omega
  have habm_sub : abm - am = bm := by omega
  have hpk_ne : (ascPochhammer ℚ k).eval (-(abm : ℚ)) ≠ 0 := by
    rw [ascPochhammer_eval_neg_natCast_eq_div hkabm]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (hfk abm)) (hfk (abm - k))
  have hpoch_abm : (ascPochhammer ℚ (am - k)).eval (-(abm : ℚ) + k) =
      (-1 : ℚ) ^ am * (abm ! : ℚ) / (bm ! : ℚ) /
        (ascPochhammer ℚ k).eval (-(abm : ℚ)) := by
    have hadd := Hypergeometric.ascPochhammer_eval_add k (am - k) (-(abm : ℚ))
    rw [Nat.add_sub_of_le hkam, ascPochhammer_eval_neg_natCast_eq_div hamkabm, habm_sub] at hadd
    exact eq_div_of_mul_eq hpk_ne (by linear_combination -hadd)
  have hpoch_bp : (ascPochhammer ℚ (am - k)).eval (-(bp : ℚ)) =
      (-1 : ℚ) ^ (am - k) * (bp ! : ℚ) / ((bag + k)! : ℚ) := by
    rw [ascPochhammer_eval_neg_natCast_eq_div hamkbp, hbp_sub]
  have hch : (am.choose k : ℚ) =
      (-1 : ℚ) ^ k * (ascPochhammer ℚ k).eval (-(am : ℚ)) / (k ! : ℚ) := by
    have h := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℚ) am k
    rw [mul_div_assoc, h, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rw [hpoch_abm, hpoch_bp, hch, ascPochhammer_eval_natCast_add_one_eq_div bag k]
  have hsign3 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ am * (-1 : ℚ) ^ (am - k) = 1 := by
    rw [neg_one_pow_sub_eq_mul hkam]
    have h1 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have h2 : (-1 : ℚ) ^ am * (-1 : ℚ) ^ am = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℚ) ^ am * (-1 : ℚ) ^ am * h1 + h2
  field_simp [hfk k, hfk bm, hfk bag, hfk (bag + k), hpk_ne]
  have hrearr : (-1 : ℚ) ^ k * (ascPochhammer ℚ k).eval (-(am : ℚ)) *
      (ascPochhammer ℚ k).eval ((cp : ℚ) + 1) *
      (ascPochhammer ℚ k).eval (-(cm : ℚ)) * (-1 : ℚ) ^ am * (-1 : ℚ) ^ (am - k) =
      (ascPochhammer ℚ k).eval (-(am : ℚ)) *
        (ascPochhammer ℚ k).eval ((cp : ℚ) + 1) *
        (ascPochhammer ℚ k).eval (-(cm : ℚ)) *
        ((-1 : ℚ) ^ k * (-1 : ℚ) ^ am * (-1 : ℚ) ^ (am - k)) := by
    ring
  rw [hrearr, hsign3, mul_one]

private lemma racah_sum_eq_terminating3F2_rev_rat
    (ab_c ac_b am bp bm cp cm abm bag : ℕ) (d1 d2 : ℤ)
    (hd1_eq : (ac_b : ℤ) = d1 + am) (hd2_eq : (cm : ℤ) = d2 + am)
    (hcp_eq : (cp : ℤ) = d1 + bp) (hbm_eq : (bm : ℤ) = d2 + ab_c)
    (habm_eq : abm = bm + am) (hcm_sub : (cm : ℤ) = (abm : ℤ) - ab_c)
    (hbp_eq : bp = bag + am) :
    (∑ z ∈ Finset.range (ab_c + 1),
      if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
        (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
          ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
      else 0) =
    (-1 : ℚ) ^ am * ((abm ! : ℚ) / (bag ! : ℚ)) /
      ((ab_c ! * ac_b ! * am ! * bm ! * cm ! : ℕ) : ℚ) *
      Hypergeometric.terminatingGeneralized am
        ![-(am : ℚ), (cp : ℚ) + 1, -(cm : ℚ)] ![-(abm : ℚ), (bag : ℚ) + 1] 1 := by
  have hfk : ∀ m : ℕ, (m ! : ℚ) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr m.factorial_ne_zero
  set M := max ab_c am
  have hL : (ab_c ! * ac_b ! * am ! * bp ! * cm ! : ℚ) *
      (∑ z ∈ Finset.range (ab_c + 1),
        if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
        else 0) =
      ∑ z ∈ Finset.range (M + 1),
        (if z ≤ am then
          (am.choose z : ℚ) * (-1 : ℚ) ^ z *
            (ascPochhammer ℚ z).eval (-(ab_c : ℚ)) *
            (ascPochhammer ℚ z).eval (-(bp : ℚ)) *
            (ascPochhammer ℚ (am - z)).eval ((d1 : ℚ) + 1 + z) *
            (ascPochhammer ℚ (am - z)).eval ((d2 : ℚ) + 1 + z)
        else 0) := by
    rw [Finset.mul_sum]
    have hsub1 : ∑ z ∈ Finset.range (ab_c + 1),
        (ab_c ! * ac_b ! * am ! * bp ! * cm ! : ℚ) *
          (if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
            (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
              ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
          else 0) =
        ∑ z ∈ Finset.range (ab_c + 1),
          (ab_c ! * ac_b ! * am ! * bp ! * cm ! : ℚ) *
            (if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp then
              (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
                ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
            else 0) := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzab : z ≤ ab_c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
      congr 1
      by_cases h1 : 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.1, h1.2.2.2⟩]
      · have h2 : ¬ (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp) :=
          fun h ↦ h1 ⟨h.1, h.2.1, hzab, h.2.2⟩
        rw [ite_eq_right h1, ite_eq_right h2]
    have hsub2 : ∑ z ∈ Finset.range (ab_c + 1),
        (ab_c ! * ac_b ! * am ! * bp ! * cm ! : ℚ) *
          (if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp then
            (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
              ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
          else 0) =
        ∑ z ∈ Finset.range (M + 1),
          (ab_c ! * ac_b ! * am ! * bp ! * cm ! : ℚ) *
            (if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp then
              (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
                ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
            else 0) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left ab_c am))) ?_
      intro z _ hnz
      have hzab : ¬ (z ≤ ab_c) := fun h ↦
        hnz (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      have h1 : ¬ (0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ ab_c ∧ z ≤ am ∧ z ≤ bp) :=
        fun h ↦ hzab h.2.2.1
      rw [ite_eq_right h1, mul_zero]
    rw [hsub1, hsub2]
    refine Finset.sum_congr rfl fun z _ ↦
      racah_sum_term_eq_sheppard_rat ab_c ac_b am bp cm d1 d2 hd1_eq hd2_eq z
  have hR : ∑ z ∈ Finset.range (M + 1),
      (if z ≤ am then
        (am.choose z : ℚ) * (-1 : ℚ) ^ z *
          (ascPochhammer ℚ z).eval (-(ab_c : ℚ)) *
          (ascPochhammer ℚ z).eval (-(bp : ℚ)) *
          (ascPochhammer ℚ (am - z)).eval ((d1 : ℚ) + 1 + z) *
          (ascPochhammer ℚ (am - z)).eval ((d2 : ℚ) + 1 + z)
      else 0) =
      ∑ z ∈ Finset.range (am + 1),
        (am.choose z : ℚ) * (-1 : ℚ) ^ z *
          (ascPochhammer ℚ z).eval (-(ab_c : ℚ)) *
          (ascPochhammer ℚ z).eval (-(bp : ℚ)) *
          (ascPochhammer ℚ (am - z)).eval ((d1 : ℚ) + 1 + z) *
          (ascPochhammer ℚ (am - z)).eval ((d2 : ℚ) + 1 + z) := by
    rw [← Finset.sum_filter]
    have hfil : (Finset.range (M + 1)).filter (fun z ↦ z ≤ am) = Finset.range (am + 1) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfil]
  have hshep1 := Hypergeometric.sheppard_terminating_3F2_sum
    am (-(ab_c : ℚ)) (-(bp : ℚ)) ((d1 : ℚ) + 1) ((d2 : ℚ) + 1)
  have ed1_bp : (d1 : ℚ) + 1 - (-(bp : ℚ)) = (cp : ℚ) + 1 := by
    have h : d1 + 1 - (-(bp : ℤ)) = (cp : ℤ) + 1 := by omega
    exact_mod_cast h
  have ed2_ab : (d2 : ℚ) + 1 - (-(ab_c : ℚ)) = (bm : ℚ) + 1 := by
    have h : d2 + 1 - (-(ab_c : ℤ)) = (bm : ℤ) + 1 := by omega
    exact_mod_cast h
  rw [ed1_bp, ed2_ab] at hshep1
  have hshep2 := Hypergeometric.sheppard_terminating_3F2_sum
    am ((cp : ℚ) + 1) (-(ab_c : ℚ)) (-(abm : ℚ)) ((d1 : ℚ) + 1)
  have eabm_ab : -(abm : ℚ) - (-(ab_c : ℚ)) = -(cm : ℚ) := by
    have h : -(abm : ℤ) - (-(ab_c : ℤ)) = -(cm : ℤ) := by rw [hcm_sub]; ring
    exact_mod_cast h
  have ed1_cp : (d1 : ℚ) + 1 - ((cp : ℚ) + 1) = -(bp : ℚ) := by
    have h : d1 + 1 - ((cp : ℤ) + 1) = -(bp : ℤ) := by omega
    exact_mod_cast h
  rw [eabm_ab, ed1_cp] at hshep2
  have hmid : (-1 : ℚ) ^ am * ∑ k ∈ Finset.range (am + 1),
      (am.choose k : ℚ) *
        (ascPochhammer ℚ k).eval (-(ab_c : ℚ)) *
        (ascPochhammer ℚ k).eval ((cp : ℚ) + 1) *
        (ascPochhammer ℚ (am - k)).eval ((d1 : ℚ) + 1 + k) *
        (ascPochhammer ℚ (am - k)).eval ((bm : ℚ) + 1) =
      ∑ k ∈ Finset.range (am + 1),
        (am.choose k : ℚ) * (-1 : ℚ) ^ k *
          (ascPochhammer ℚ k).eval ((cp : ℚ) + 1) *
          (ascPochhammer ℚ k).eval (-(ab_c : ℚ)) *
          (ascPochhammer ℚ (am - k)).eval (-(abm : ℚ) + k) *
          (ascPochhammer ℚ (am - k)).eval ((d1 : ℚ) + 1 + k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkam : k ≤ am := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrefl : (ascPochhammer ℚ (am - k)).eval (-(abm : ℚ) + k) =
        (-1 : ℚ) ^ (am - k) * (ascPochhammer ℚ (am - k)).eval ((bm : ℚ) + 1) := by
      have harg : -(abm : ℚ) + (k : ℚ) = 1 - ((bm : ℚ) + 1) - ((am - k : ℕ) : ℚ) := by
        rw [Nat.cast_sub hkam]; push_cast [habm_eq]; ring
      rw [harg, Hypergeometric.ascPochhammer_eval_one_sub_sub_nat]
    have hk2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hrearr : (am.choose k : ℚ) * (-1 : ℚ) ^ k *
        (ascPochhammer ℚ k).eval ((cp : ℚ) + 1) *
        (ascPochhammer ℚ k).eval (-(ab_c : ℚ)) *
        ((-1 : ℚ) ^ am * (-1 : ℚ) ^ k * (ascPochhammer ℚ (am - k)).eval ((bm : ℚ) + 1)) *
        (ascPochhammer ℚ (am - k)).eval ((d1 : ℚ) + 1 + k) =
        ((-1 : ℚ) ^ am * ((am.choose k : ℚ) *
          (ascPochhammer ℚ k).eval (-(ab_c : ℚ)) *
          (ascPochhammer ℚ k).eval ((cp : ℚ) + 1) *
          (ascPochhammer ℚ (am - k)).eval ((d1 : ℚ) + 1 + k) *
          (ascPochhammer ℚ (am - k)).eval ((bm : ℚ) + 1))) *
          ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by
      ring
    rw [hrefl, neg_one_pow_sub_eq_mul hkam, hrearr, hk2, mul_one]
  have hrhs_term : ∑ k ∈ Finset.range (am + 1),
      (am.choose k : ℚ) *
        (ascPochhammer ℚ k).eval ((cp : ℚ) + 1) *
        (ascPochhammer ℚ k).eval (-(cm : ℚ)) *
        (ascPochhammer ℚ (am - k)).eval (-(abm : ℚ) + k) *
        (ascPochhammer ℚ (am - k)).eval (-(bp : ℚ)) =
      ((abm ! * bp ! : ℚ) / (bm ! * bag ! : ℚ)) *
        Hypergeometric.terminatingGeneralized am
          ![-(am : ℚ), (cp : ℚ) + 1, -(cm : ℚ)] ![-(abm : ℚ), (bag : ℚ) + 1] 1 := by
    rw [Hypergeometric.terminatingGeneralized_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦
      racah_rev_rhs_term_rat am bp bm cp cm abm bag k habm_eq hbp_eq
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hcomb : ((-1 : ℚ) ^ am * (ab_c ! * ac_b ! * am ! * bp ! * cm ! : ℚ)) *
      (∑ z ∈ Finset.range (ab_c + 1),
        if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
        else 0) =
      ((abm ! * bp ! : ℚ) / (bm ! * bag ! : ℚ)) *
        Hypergeometric.terminatingGeneralized am
          ![-(am : ℚ), (cp : ℚ) + 1, -(cm : ℚ)] ![-(abm : ℚ), (bag : ℚ) + 1] 1 := by
    rw [mul_assoc, hL, hR, hshep1, hmid, hshep2, hrhs_term]
  have hdenom_ne : (-1 : ℚ) ^ am * (ab_c ! * ac_b ! * am ! * bp ! * cm ! : ℚ) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero am (by norm_num)) ?_
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      ab_c.factorial_ne_zero ac_b.factorial_ne_zero) am.factorial_ne_zero)
      bp.factorial_ne_zero) cm.factorial_ne_zero
  rw [mul_comm] at hcomb
  rw [← eq_div_iff hdenom_ne] at hcomb
  rw [hcomb]
  push_cast
  field_simp [hfk ab_c, hfk ac_b, hfk am, hfk bp, hfk bm, hfk cm, hfk bag,
    pow_ne_zero am (by norm_num : (-1 : ℚ) ≠ 0)]
  have hsq2 : ((-1 : ℚ) ^ am) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq2, mul_one]

private lemma racah_rev_sqrt_eq
    (twoC ab_c ac_b bc_a abc1 ap am bp bm cp cm : ℕ) :
    Real.sqrt ((((twoC + 1) * ab_c ! * ac_b ! * bc_a ! *
        ap ! * am ! * bp ! * bm ! * cp ! * cm ! : ℕ) : ℝ) / (abc1 ! : ℝ)) /
        ((ab_c ! * ac_b ! * am ! * bm ! * cm ! : ℕ) : ℝ) =
      Real.sqrt ((((twoC + 1) * bc_a ! * ap ! * bp ! * cp ! : ℕ) : ℝ) /
        ((abc1 ! * ab_c ! * ac_b ! * am ! * bm ! * cm ! : ℕ) : ℝ)) := by
  have hden_pos : (0 : ℝ) < ((ab_c ! * ac_b ! * am ! * bm ! * cm ! : ℕ) : ℝ) := by positivity
  rw [div_eq_iff hden_pos.ne']
  have hden_sq : (((ab_c ! * ac_b ! * am ! * bm ! * cm ! : ℕ) : ℝ)) =
      Real.sqrt ((((ab_c ! * ac_b ! * am ! * bm ! * cm ! : ℕ) : ℝ)) ^ 2) :=
    (Real.sqrt_sq hden_pos.le).symm
  conv_rhs => rw [hden_sq, ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast
  field_simp [hden_pos.ne']

/-- **Sheppard reversed terminating `₃F₂(1)` representation**: when `(twoA, twoB, twoC)` is an
admissible triple, all three magnetic weights are admissible with `twoAlpha + twoBeta = twoGamma`,
and `0 ≤ twoB - twoA + twoGamma`, `su2ClebschGordan` equals Sheppard's reversed terminating
${}_3F_2(-a+\alpha, c+\gamma+1, -c+\gamma; \gamma-a-b, b-a+\gamma+1; 1)$ formula. -/
theorem su2ClebschGordan_eq_terminating3F2_rev
    {twoA twoB twoC : ℕ} {twoAlpha twoBeta twoGamma : ℤ}
    (htri : TauCeti.SU2.IsClebschGordanTriple twoA twoB twoC)
    (ha : IsClebschGordanState twoA twoAlpha)
    (hb : IsClebschGordanState twoB twoBeta)
    (hc : IsClebschGordanState twoC twoGamma)
    (hm : twoAlpha + twoBeta = twoGamma)
    (hbag : 0 ≤ (twoB : ℤ) - twoA + twoGamma) :
    su2ClebschGordan twoA twoB twoC twoAlpha twoBeta twoGamma =
      (-1 : ℝ) ^ (((twoA : ℤ) - twoAlpha).toNat / 2) *
        ((((((twoA : ℤ) + twoB - twoGamma).toNat / 2)! : ℝ)) /
          (((((twoB : ℤ) - twoA + twoGamma).toNat / 2)! : ℝ))) *
        Real.sqrt ((((twoC + 1) * ((twoB + twoC - twoA) / 2)! *
            (((twoA : ℤ) + twoAlpha).toNat / 2)! *
            (((twoB : ℤ) + twoBeta).toNat / 2)! *
            (((twoC : ℤ) + twoGamma).toNat / 2)! : ℕ) : ℝ) /
          ((((twoA + twoB + twoC) / 2 + 1)! * ((twoA + twoB - twoC) / 2)! *
            ((twoA + twoC - twoB) / 2)! *
            (((twoA : ℤ) - twoAlpha).toNat / 2)! *
            (((twoB : ℤ) - twoBeta).toNat / 2)! *
            (((twoC : ℤ) - twoGamma).toNat / 2)! : ℕ) : ℝ)) *
        Hypergeometric.generalized
          ![-((twoA : ℝ) / 2) + (twoAlpha : ℝ) / 2,
            (twoC : ℝ) / 2 + (twoGamma : ℝ) / 2 + 1,
            -((twoC : ℝ) / 2) + (twoGamma : ℝ) / 2]
          ![(twoGamma : ℝ) / 2 - (twoA : ℝ) / 2 - (twoB : ℝ) / 2,
            (twoB : ℝ) / 2 - (twoA : ℝ) / 2 + (twoGamma : ℝ) / 2 + 1] 1 := by
  rw [su2ClebschGordan_of_valid htri ha hb hc hm]
  dsimp only
  set ab_c := (twoA + twoB - twoC) / 2
  set ac_b := (twoA + twoC - twoB) / 2
  set bc_a := (twoB + twoC - twoA) / 2
  set abc1 := (twoA + twoB + twoC) / 2 + 1
  set ap := ((twoA : ℤ) + twoAlpha).toNat / 2
  set am := ((twoA : ℤ) - twoAlpha).toNat / 2
  set bp := ((twoB : ℤ) + twoBeta).toNat / 2
  set bm := ((twoB : ℤ) - twoBeta).toNat / 2
  set cp := ((twoC : ℤ) + twoGamma).toNat / 2
  set cm := ((twoC : ℤ) - twoGamma).toNat / 2
  set d1 : ℤ := ((twoC : ℤ) - twoB + twoAlpha) / 2
  set d2 : ℤ := ((twoC : ℤ) - twoA - twoBeta) / 2
  set abm := ((twoA : ℤ) + twoB - twoGamma).toNat / 2
  set bag := ((twoB : ℤ) - twoA + twoGamma).toNat / 2
  have hab_c2 : (twoA : ℤ) + twoB - twoC = 2 * (ab_c : ℤ) := (two_mul_triple_sub htri).symm
  have hac_b2 : (twoA : ℤ) + twoC - twoB = 2 * (ac_b : ℤ) :=
    (two_mul_triple_sub htri.symm_bc).symm
  have ham2 : (twoA : ℤ) - twoAlpha = 2 * (am : ℤ) := (two_mul_state_minus ha).symm
  have hbp2 : (twoB : ℤ) + twoBeta = 2 * (bp : ℤ) := (two_mul_state_plus hb).symm
  have hbm2 : (twoB : ℤ) - twoBeta = 2 * (bm : ℤ) := (two_mul_state_minus hb).symm
  have hcp2 : (twoC : ℤ) + twoGamma = 2 * (cp : ℤ) := (two_mul_state_plus hc).symm
  have hcm2 : (twoC : ℤ) - twoGamma = 2 * (cm : ℤ) := (two_mul_state_minus hc).symm
  have hd1_2 : 2 * d1 = (twoC : ℤ) - twoB + twoAlpha := by omega
  have hd2_2 : 2 * d2 = (twoC : ℤ) - twoA - twoBeta := by omega
  have habm_2 : 2 * (abm : ℤ) = (twoA : ℤ) + twoB - twoGamma := by omega
  have hbag_2 : 2 * (bag : ℤ) = (twoB : ℤ) - twoA + twoGamma := by omega
  have hd1_eq : (ac_b : ℤ) = d1 + am := by omega
  have hd2_eq : (cm : ℤ) = d2 + am := by omega
  have hcp_eq : (cp : ℤ) = d1 + bp := by omega
  have hbm_eq : (bm : ℤ) = d2 + ab_c := by omega
  have habm_eq : abm = bm + am := by omega
  have hcm_sub : (cm : ℤ) = (abm : ℤ) - ab_c := by omega
  have hbp_eq : bp = bag + am := by omega
  have hrat := racah_sum_eq_terminating3F2_rev_rat
    ab_c ac_b am bp bm cp cm abm bag d1 d2
    hd1_eq hd2_eq hcp_eq hbm_eq habm_eq hcm_sub hbp_eq
  have hreal : (∑ z ∈ Finset.range (ab_c + 1),
      if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
        (-1 : ℝ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
          ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℝ))
      else 0) =
      (-1 : ℝ) ^ am * ((abm ! : ℝ) / (bag ! : ℝ)) /
        ((ab_c ! * ac_b ! * am ! * bm ! * cm ! : ℕ) : ℝ) *
        Hypergeometric.terminatingGeneralized am
          ![-(am : ℝ), (cp : ℝ) + 1, -(cm : ℝ)] ![-(abm : ℝ), (bag : ℝ) + 1] 1 := by
    have hcast : ((∑ z ∈ Finset.range (ab_c + 1),
        if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
        else 0 : ℚ) : ℝ) =
        ((-1 : ℚ) ^ am * ((abm ! : ℚ) / (bag ! : ℚ)) /
          ((ab_c ! * ac_b ! * am ! * bm ! * cm ! : ℕ) : ℚ) *
          Hypergeometric.terminatingGeneralized am
            ![-(am : ℚ), (cp : ℚ) + 1, -(cm : ℚ)] ![-(abm : ℚ), (bag : ℚ) + 1] 1 : ℝ) := by
      exact_mod_cast hrat
    have hsum_cast : ((∑ z ∈ Finset.range (ab_c + 1),
        if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
          (-1 : ℚ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
            ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℚ))
        else 0 : ℚ) : ℝ) =
        ∑ z ∈ Finset.range (ab_c + 1),
          if 0 ≤ (z : ℤ) + d1 ∧ 0 ≤ (z : ℤ) + d2 ∧ z ≤ am ∧ z ≤ bp then
            (-1 : ℝ) ^ z / (((z ! * (ab_c - z)! * (am - z)! * (bp - z)! *
              ((z : ℤ) + d1).toNat ! * ((z : ℤ) + d2).toNat ! : ℕ) : ℝ))
          else 0 := by
      push_cast
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp
    rw [hsum_cast] at hcast
    rw [hcast]
    push_cast
    have hmap : ((Hypergeometric.terminatingGeneralized am
        ![-(am : ℚ), (cp : ℚ) + 1, -(cm : ℚ)] ![-(abm : ℚ), (bag : ℚ) + 1] 1 : ℚ) : ℝ) =
        Hypergeometric.terminatingGeneralized am
          (Rat.cast ∘ ![-(am : ℚ), (cp : ℚ) + 1, -(cm : ℚ)])
          (Rat.cast ∘ ![-(abm : ℚ), (bag : ℚ) + 1]) 1 := by
      simpa using Hypergeometric.map_terminatingGeneralized (Rat.castHom ℝ) am
        ![-(am : ℚ), (cp : ℚ) + 1, -(cm : ℚ)] ![-(abm : ℚ), (bag : ℚ) + 1] 1
    rw [hmap]
    congr 2
    · funext i; fin_cases i <;> simp
    · funext j; fin_cases j <;> simp
  have e_am : -((twoA : ℝ) / 2) + (twoAlpha : ℝ) / 2 = -(am : ℝ) := by
    have h : (twoA : ℝ) - (twoAlpha : ℝ) = 2 * (am : ℝ) := by exact_mod_cast ham2
    linear_combination -h / 2
  have e_cp : (twoC : ℝ) / 2 + (twoGamma : ℝ) / 2 + 1 = (cp : ℝ) + 1 := by
    have h : (twoC : ℝ) + (twoGamma : ℝ) = 2 * (cp : ℝ) := by exact_mod_cast hcp2
    linear_combination h / 2
  have e_cm : -((twoC : ℝ) / 2) + (twoGamma : ℝ) / 2 = -(cm : ℝ) := by
    have h : (twoC : ℝ) - (twoGamma : ℝ) = 2 * (cm : ℝ) := by exact_mod_cast hcm2
    linear_combination -h / 2
  have e_abm : (twoGamma : ℝ) / 2 - (twoA : ℝ) / 2 - (twoB : ℝ) / 2 = -(abm : ℝ) := by
    have h : (twoA : ℝ) + (twoB : ℝ) - (twoGamma : ℝ) = 2 * (abm : ℝ) := by
      exact_mod_cast habm_2.symm
    linear_combination -h / 2
  have e_bag : (twoB : ℝ) / 2 - (twoA : ℝ) / 2 + (twoGamma : ℝ) / 2 + 1 = (bag : ℝ) + 1 := by
    have h : (twoB : ℝ) - (twoA : ℝ) + (twoGamma : ℝ) = 2 * (bag : ℝ) := by
      exact_mod_cast hbag_2.symm
    linear_combination h / 2
  have hu : ![-(am : ℝ), (cp : ℝ) + 1, -(cm : ℝ)] =
      ![-((twoA : ℝ) / 2) + (twoAlpha : ℝ) / 2,
        (twoC : ℝ) / 2 + (twoGamma : ℝ) / 2 + 1,
        -((twoC : ℝ) / 2) + (twoGamma : ℝ) / 2] := by
    funext i; fin_cases i <;> simp [e_am, e_cp, e_cm]
  have hl : ![-(abm : ℝ), (bag : ℝ) + 1] =
      ![(twoGamma : ℝ) / 2 - (twoA : ℝ) / 2 - (twoB : ℝ) / 2,
        (twoB : ℝ) / 2 - (twoA : ℝ) / 2 + (twoGamma : ℝ) / 2 + 1] := by
    funext j; fin_cases j <;> simp [e_abm, e_bag]
  rw [hreal, hu, hl, Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (m := am) (i₀ := 0)
    (by simp [e_am]),
    ← racah_rev_sqrt_eq twoC ab_c ac_b bc_a abc1 ap am bp bm cp cm]
  ring

/-! ### 5. Concrete Positive and Negative Witnesses -/

/-- Spin-$1/2$ triplet witness:
$\langle 1/2, 1/2; 1/2, -1/2 \mid 1, 0 \rangle = 1/\sqrt{2}$. -/
theorem su2ClebschGordan_one_one_two_one_neg_one_zero :
    su2ClebschGordan 1 1 2 1 (-1) 0 = 1 / Real.sqrt 2 := by
  have htri : TauCeti.SU2.IsClebschGordanTriple 1 1 2 :=
    TauCeti.SU2.isClebschGordanTriple_one_one_two
  have ha : IsClebschGordanState 1 1 := by decide
  have hb : IsClebschGordanState 1 (-1) := by decide
  have hc : IsClebschGordanState 2 0 := by decide
  rw [su2ClebschGordan_of_valid htri ha hb hc rfl]
  norm_num [Finset.sum_range_one]

/-- Spin-$1/2$ singlet witness:
$\langle 1/2, 1/2; 1/2, -1/2 \mid 0, 0 \rangle = 1/\sqrt{2}$. -/
theorem su2ClebschGordan_one_one_zero_one_neg_one_zero :
    su2ClebschGordan 1 1 0 1 (-1) 0 = 1 / Real.sqrt 2 := by
  have htri : TauCeti.SU2.IsClebschGordanTriple 1 1 0 := by decide
  have ha : IsClebschGordanState 1 1 := by decide
  have hb : IsClebschGordanState 1 (-1) := by decide
  have hc : IsClebschGordanState 0 0 := by decide
  rw [su2ClebschGordan_of_valid htri ha hb hc rfl]
  norm_num [Finset.sum_range_succ, Finset.sum_range_one]

/-- Antisymmetric spin-$1/2$ singlet witness:
$\langle 1/2, -1/2; 1/2, 1/2 \mid 0, 0 \rangle = -1/\sqrt{2}$. -/
theorem su2ClebschGordan_one_one_zero_neg_one_one_zero :
    su2ClebschGordan 1 1 0 (-1) 1 0 = -(1 / Real.sqrt 2) := by
  have h := su2ClebschGordan_neg 1 1 0 1 (-1) 0
  simp only [neg_neg, neg_zero] at h
  rw [h, su2ClebschGordan_one_one_zero_one_neg_one_zero]
  norm_num

/-- Parity vanishing witness:
$\langle 1, 0; 1, 0 \mid 1, 0 \rangle = 0$ since $a + b - c = 1$ is odd. -/
theorem su2ClebschGordan_two_two_two_zero_zero_zero :
    su2ClebschGordan 2 2 2 0 0 0 = 0 := by
  have htri : TauCeti.SU2.IsClebschGordanTriple 2 2 2 := by decide
  have ha : IsClebschGordanState 2 0 := by decide
  rw [su2ClebschGordan_of_valid htri ha ha ha rfl]
  norm_num [Finset.sum_range_succ, Finset.sum_range_one]

/-- Invalid-triple vanishing witness: `su2ClebschGordan 1 1 1 1 0 1 = 0`. -/
theorem su2ClebschGordan_one_one_one_one_zero_one :
    su2ClebschGordan 1 1 1 1 0 1 = 0 :=
  su2ClebschGordan_eq_zero_of_not_triple TauCeti.SU2.not_isClebschGordanTriple_one_one_one 1 0 1

/-- Quarter-integer analytic evaluation witness:
`racahAnalyticCG (1 / 4) (1 / 4) (1 / 4) (1 / 4) (1 / 2) (1 / 2) = 1`. -/
theorem racahAnalyticCG_quarter_integer :
    racahAnalyticCG (1 / 4) (1 / 4) (1 / 4) (1 / 4) (1 / 2) (1 / 2) = 1 := by
  rw [racahAnalyticCG_def, ite_eq_left (by norm_num : (1 / 2 : ℂ) = 1 / 4 + 1 / 4),
    racahDelta_def]
  have hhg : Hypergeometric.generalized
      ![(1 / 2 : ℂ) - 1 / 4 - 1 / 4, -(1 / 4 : ℂ) + 1 / 4, -(1 / 4 : ℂ) - 1 / 4]
      ![(1 / 2 : ℂ) - 1 / 4 - 1 / 4 + 1, (1 / 2 : ℂ) - 1 / 4 + 1 / 4 + 1] 1 = 1 :=
    Hypergeometric.generalized_eq_one_of_upper_zero _ 1 (i₀ := 0) (by norm_num)
  rw [hhg, mul_one]
  have hg32 : Complex.Gamma ((3 : ℂ) / 2) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (3 : ℂ) / 2 = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2) (by norm_num), Complex.Gamma_one_half_eq,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_nonneg]
    simp
  have hg1 : Complex.Gamma (1 : ℂ) = 1 := Complex.Gamma_one
  have hg2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  have hg3 : Complex.Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  have e1 : (1 / 4 : ℂ) + 1 / 4 - 1 / 2 + 1 = 1 := by norm_num
  have e2 : (1 / 4 : ℂ) - 1 / 4 + 1 / 2 + 1 = 3 / 2 := by norm_num
  have e3 : (1 / 2 : ℂ) - 1 / 4 + 1 / 4 + 1 = 3 / 2 := by norm_num
  have e4 : (1 / 4 : ℂ) + 1 / 4 + 1 / 2 + 2 = 3 := by norm_num
  have e5 : (1 / 2 : ℂ) - 1 / 4 - 1 / 4 + 1 = 1 := by norm_num
  have e6 : (1 / 4 : ℂ) + 1 / 4 + 1 = 3 / 2 := by norm_num
  have e7 : (1 / 4 : ℂ) - 1 / 4 + 1 = 1 := by norm_num
  have e8 : (1 / 2 : ℂ) + 1 / 2 + 1 = 2 := by norm_num
  have e9 : (1 / 2 : ℂ) - 1 / 2 + 1 = 1 := by norm_num
  rw [e1, e2, e4, e5, e3, e6, e7, e8, e9, hg1, hg32, hg2, hg3]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2_ne : Real.sqrt 2 ≠ 0 := by norm_num
  have hpi2 : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = Real.pi := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hsq1_arg : 1 * ((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) *
      ((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) / 2 = ((Real.pi / 8 : ℝ) : ℂ) := by
    push_cast
    linear_combination (1 / 8 : ℂ) * hpi2
  have hpiC : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_ne
  have hsq2_arg : (2 * (1 / 2 : ℂ) + 1) * ((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) *
      1 * 1 * 1 / (1 * ((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) = ((2 : ℝ) : ℂ) := by
    have hnum : (2 * (1 / 2 : ℂ) + 1) * ((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) * 1 * 1 * 1 =
        2 * ((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) := by ring
    have hden : 1 * ((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) =
        (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by ring
    have hden_ne : (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) hpiC
    rw [hnum, hden, mul_div_cancel_right₀ _ hden_ne]
    norm_num
  rw [hsq1_arg, complex_sqrt_ofReal_of_nonneg (by positivity),
    hsq2_arg, complex_sqrt_ofReal_of_nonneg (by positivity)]
  have hreal : Real.sqrt (Real.pi / 8) / ((1 / 2 : ℝ) * Real.sqrt Real.pi) * Real.sqrt 2 = 1 := by
    have h8 : Real.pi / 8 = Real.pi * (1 / 2) ^ 2 * (1 / 2) := by ring
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), one_div, Real.sqrt_inv]
    field_simp [hpi_ne, h2_ne]
  have hcast : (Real.sqrt (Real.pi / 8) : ℂ) / (1 * (1 / 2 * (Real.sqrt Real.pi : ℂ)) * 1) *
      (Real.sqrt 2 : ℂ) =
      ((Real.sqrt (Real.pi / 8) / ((1 / 2 : ℝ) * Real.sqrt Real.pi) * Real.sqrt 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, hreal, Complex.ofReal_one]

/-- Nonvanishing quarter-integer witness for `racahAnalyticCG`. -/
theorem racahAnalyticCG_quarter_integer_ne_zero :
    racahAnalyticCG (1 / 4) (1 / 4) (1 / 4) (1 / 4) (1 / 2) (1 / 2) ≠ 0 := by
  rw [racahAnalyticCG_quarter_integer]
  exact one_ne_zero

end RepresentationTheory.SU2
