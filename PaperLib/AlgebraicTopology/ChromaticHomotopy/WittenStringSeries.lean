module

public import PaperLib.NumberTheory.ChiralDeRham.EllipticGenus
public import PaperLib.NumberTheory.ModularForms.EisensteinRecurrence
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence

import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Rational String Pontryagin Ring, Formal Witten Series, and Analytic Eisenstein Bridge

This module defines the rational String Pontryagin cohomology ring
$\mathbb{Q}[p_2, p_3, p_4, \dots]$ (with $p_1 = 0$ corresponding to $\mathrm{BO}\langle 8 \rangle$),
the rational Hurwitz Eisenstein polynomials $\tilde{G}_{2n} \in \mathbb{Q}[c_4, c_6]$, the formal
logarithmic and exponential Witten multiplicative series in $(\mathbb{Q}[c_4, c_6])\llbracket U
\rrbracket$, the degree-$4k$ Witten characteristic class `wittenStringClass`, its evaluation on
rational Pontryagin functionals `stringWittenGenusEval`, and the analytic bridge identifying
$\tilde{G}_{2n}(E_4(\tau), E_6(\tau)) (2\pi i)^{2n} = G_{2n}(\tau)$ and expressing
`ModularForm.wittenGenusProd` on `ModularForm.IsStringChernRoots` as the anomaly-free Eisenstein
exponential.

## Main definitions

- `PaperLib.AlgebraicTopology.ChromaticHomotopy.StringPontryaginRing`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.stringPontryaginWeight`: rational String Pontryagin
  algebra $\mathbb{Q}[p_2, p_3, \dots]$ with cohomological weights $|p_i| = 4i$.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.eisensteinModularScaled`: rational weight-$2n$
  Eisenstein polynomials $\tilde{G}_{2n} \in \mathbb{Q}[c_4, c_6]$ defined by Hurwitz's recurrence.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.wittenStringLogSeries`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.wittenStringSeries`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.wittenStringClass`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.stringWittenGenusEval`: formal Witten characteristic
  series, multiplicative sequence with $p_1 = 0$, and Pontryagin functional evaluation.

## Main results

- `PaperLib.AlgebraicTopology.ChromaticHomotopy.stringPontryagin_four_eq_zero`: vanishing of degree
  $4$ in `StringPontryaginRing`.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.stringPontryagin_dim16_linearIndep`: linear
  independence of $p_4$ and $p_2^2$ in weight $16$.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.eisensteinModularScaled_zero`,
  `eisensteinModularScaled_one`, `eisensteinModularScaled_two`, `eisensteinModularScaled_three`,
  `eisensteinModularScaled_add_four`: base values and Hurwitz recurrence for $\tilde{G}_{2n}$.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.wittenStringLogSeries_coeff`: general coefficient
  formula for the logarithmic Witten series.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.wittenStringClass_zero`,
  `wittenStringClass_one`, `wittenStringClass_two`, `wittenStringClass_three`,
  `wittenStringClass_two_ne_zero`, `wittenStringClass_three_ne_zero`: explicit degree-$0, 4, 8, 12$
  Witten classes ($1$, $0$, $-\frac{1}{1440} c_4 p_2$, and $-\frac{1}{60480} c_6 p_3$) and
  nonvanishing in degrees $8$ and $12$.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.stringWittenGenusEval_zero`,
  `stringWittenGenusEval_one`, `stringWittenGenusEval_two`, `stringWittenGenusEval_three`:
  evaluation formulas for degrees $0, 4, 8, 12$.
- `PaperLib.AlgebraicTopology.ChromaticHomotopy.eisensteinModularScaled_eval_eq_eisensteinG`,
  `wittenBosonicFactor_eq_mul_deriv_div_jacobiOddTheta`,
  `wittenGenusProd_eq_exp_eisenstein_of_isStringChernRoots`: analytic evaluation of $\tilde{G}_{2n}$
  to $G_{2n}(\tau)$ and anomaly-free Eisenstein exponential representation of the Witten genus.

## References

- E. Witten, *The index of the Dirac operator in loop space*, in *Elliptic Curves and Modular Forms
  in Algebraic Topology*, Lecture Notes in Math. 1326, Springer, 1988, pp. 161–181.
- D. Zagier, *Note on the Landweber–Stong elliptic genus*, in *Elliptic Curves and Modular Forms in
  Algebraic Topology*, Lecture Notes in Math. 1326, Springer, 1988, pp. 216–224.
- M. Ando, M. J. Hopkins, and N. P. Strickland, *Elliptic spectra, the Witten genus and the
  theorem of the cube*, Invent. Math. 146 (2001), 595–687.
-/

public section

noncomputable section

open UpperHalfPlane
open scoped Topology

namespace PaperLib.AlgebraicTopology.ChromaticHomotopy

/-- Rational String Pontryagin cohomology ring $\mathbb{Q}[p_2, p_3, p_4, \dots]$
(omitting $p_1$ for $\mathrm{BO}\langle 8 \rangle$). -/
abbrev StringPontryaginRing : Type :=
  MvPolynomial {i : ℕ // 2 ≤ i} ℚ

/-- Cohomological degree $4i$ of $p_i$ in `StringPontryaginRing`. -/
@[expose]
def stringPontryaginWeight (i : {k : ℕ // 2 ≤ k}) : ℕ :=
  4 * i.1

/-- Weight-$4$ homogeneous elements of `StringPontryaginRing` vanish. -/
theorem stringPontryagin_four_eq_zero {P : StringPontryaginRing}
    (hP : MvPolynomial.IsWeightedHomogeneous stringPontryaginWeight P 4) : P = 0 := by
  refine hP.eq_zero_of_no_monomials fun d hd ↦ ?_
  by_cases h0 : d = 0
  · subst h0; simp at hd
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hle : stringPontryaginWeight i ≤ Finsupp.weight stringPontryaginWeight d := by
      have hi1 : 1 ≤ d i := Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hi |>.bot_lt)
      calc
        stringPontryaginWeight i ≤ d i * stringPontryaginWeight i :=
          Nat.le_mul_of_pos_left _ hi1
        _ ≤ ∑ j ∈ d.support, d j * stringPontryaginWeight j :=
          Finset.single_le_sum (f := fun j ↦ d j * stringPontryaginWeight j)
            (fun _ _ ↦ Nat.zero_le _) hi
        _ = Finsupp.weight stringPontryaginWeight d := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          rfl
    have h8 : 8 ≤ stringPontryaginWeight i := by
      have := i.2
      simp [stringPontryaginWeight]
      omega
    have h4 : 8 ≤ 4 := le_trans h8 (hle.trans hd.le)
    omega

/-- Weight-$16$ linear independence of $p_4$ and $p_2^2$ in `StringPontryaginRing`. -/
theorem stringPontryagin_dim16_linearIndep (a b : ℚ)
    (h : a • MvPolynomial.X ⟨4, by decide⟩ + b • MvPolynomial.X ⟨2, by decide⟩ ^ 2 =
      (0 : StringPontryaginRing)) :
    a = 0 ∧ b = 0 := by
  have hneq : Finsupp.single (⟨4, by decide⟩ : {i : ℕ // 2 ≤ i}) 1 ≠
      Finsupp.single (⟨2, by decide⟩ : {i : ℕ // 2 ≤ i}) 2 := by
    intro heq
    have := congrArg (fun f ↦ f ⟨4, by decide⟩) heq
    simp at this
  have ha := congrArg (fun p : StringPontryaginRing ↦
    p.coeff (Finsupp.single (⟨4, by decide⟩ : {i : ℕ // 2 ≤ i}) 1)) h
  have hb := congrArg (fun p : StringPontryaginRing ↦
    p.coeff (Finsupp.single (⟨2, by decide⟩ : {i : ℕ // 2 ≤ i}) 2)) h
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow] at ha hb
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, smul_eq_mul, ↓reduceIte,
    hneq, hneq.symm, mul_one, mul_zero, add_zero, zero_add] at ha hb
  exact ⟨ha, hb⟩

/-- Normalized weight-$2n$ Eisenstein polynomial $\tilde{G}_{2n} \in \mathbb{Q}[c_4, c_6]$ defined
via the rational Hurwitz recurrence, satisfying
$\tilde{G}_{2n}(E_4(\tau), E_6(\tau)) (2\pi i)^{2n} = G_{2n}(\tau)$. -/
def eisensteinModularScaled : ℕ → MvPolynomial (Fin 2) ℚ
  | 0 => 0
  | 1 => 0
  | 2 => (1 / 720 : ℚ) • MvPolynomial.X 0
  | 3 => (-(1 / 30240 : ℚ)) • MvPolynomial.X 1
  | n + 4 =>
    (((((n + 4 : ℕ) : ℚ) - 3) * (2 * ((n + 4 : ℕ) : ℚ) - 1) * (2 * ((n + 4 : ℕ) : ℚ) + 1))⁻¹ *
      (3 : ℚ)) •
      ∑ pq ∈ ((Finset.HasAntidiagonal.antidiagonal (n + 4)).filter
          (fun pq ↦ 2 ≤ pq.1 ∧ 2 ≤ pq.2)).attach,
        ((2 * (pq.1.1 : ℚ) - 1) * (2 * (pq.1.2 : ℚ) - 1)) •
          (eisensteinModularScaled pq.1.1 * eisensteinModularScaled pq.1.2)
decreasing_by
  all_goals
    have hmem := Finset.mem_filter.mp pq.2
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem.1
    omega

/-- Weight-$0$ Eisenstein polynomial $\tilde{G}_0 = 0$. -/
@[simp]
theorem eisensteinModularScaled_zero : eisensteinModularScaled 0 = 0 := by
  simp [eisensteinModularScaled]

/-- Weight-$2$ Eisenstein polynomial $\tilde{G}_2 = 0$ in the modular convention. -/
@[simp]
theorem eisensteinModularScaled_one : eisensteinModularScaled 1 = 0 := by
  simp [eisensteinModularScaled]

/-- Weight-$4$ Eisenstein polynomial $\tilde{G}_4 = \frac{1}{720} c_4$. -/
@[simp]
theorem eisensteinModularScaled_two :
    eisensteinModularScaled 2 = (1 / 720 : ℚ) • MvPolynomial.X 0 := by
  simp [eisensteinModularScaled]

/-- Weight-$6$ Eisenstein polynomial $\tilde{G}_6 = -\frac{1}{30240} c_6$. -/
@[simp]
theorem eisensteinModularScaled_three :
    eisensteinModularScaled 3 = (-(1 / 30240 : ℚ)) • MvPolynomial.X 1 := by
  simp [eisensteinModularScaled]

/-- Hurwitz recurrence for $\tilde{G}_{2(n + 4)}$. -/
theorem eisensteinModularScaled_add_four (n : ℕ) :
    eisensteinModularScaled (n + 4) =
      (((((n + 4 : ℕ) : ℚ) - 3) * (2 * ((n + 4 : ℕ) : ℚ) - 1) *
        (2 * ((n + 4 : ℕ) : ℚ) + 1))⁻¹ * (3 : ℚ)) •
        ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (n + 4)).filter
            (fun pq ↦ 2 ≤ pq.1 ∧ 2 ≤ pq.2),
          ((2 * (pq.1 : ℚ) - 1) * (2 * (pq.2 : ℚ) - 1)) •
            (eisensteinModularScaled pq.1 * eisensteinModularScaled pq.2) := by
  conv_lhs => unfold eisensteinModularScaled
  congr 1
  exact Finset.sum_attach _ (fun pq : ℕ × ℕ ↦
    ((2 * (pq.1 : ℚ) - 1) * (2 * (pq.2 : ℚ) - 1)) •
      (eisensteinModularScaled pq.1 * eisensteinModularScaled pq.2))

/-- Formal logarithmic power series $\sum_{n \ge 2} \frac{\tilde{G}_{2n}}{2n} U^n$. -/
def wittenStringLogSeries : PowerSeries (MvPolynomial (Fin 2) ℚ) :=
  PowerSeries.mk fun n ↦
    if n < 2 then 0 else (2 * (n : ℚ))⁻¹ • eisensteinModularScaled n

/-- Coefficient formula for `wittenStringLogSeries`. -/
theorem wittenStringLogSeries_coeff (n : ℕ) :
    PowerSeries.coeff n wittenStringLogSeries =
      if n < 2 then 0 else (2 * (n : ℚ))⁻¹ • eisensteinModularScaled n := by
  simp [wittenStringLogSeries]

@[simp]
theorem wittenStringLogSeries_constantCoeff :
    PowerSeries.constantCoeff wittenStringLogSeries = 0 := by
  simp [wittenStringLogSeries]

@[simp]
theorem wittenStringLogSeries_coeff_one :
    PowerSeries.coeff 1 wittenStringLogSeries = 0 := by
  simp [wittenStringLogSeries]

@[simp]
theorem wittenStringLogSeries_coeff_two :
    PowerSeries.coeff 2 wittenStringLogSeries = (1 / 2880 : ℚ) • MvPolynomial.X 0 := by
  simp only [wittenStringLogSeries_coeff, show ¬ (2 < 2) by decide, ↓reduceIte,
    eisensteinModularScaled_two, smul_smul]
  norm_num

@[simp]
theorem wittenStringLogSeries_coeff_three :
    PowerSeries.coeff 3 wittenStringLogSeries = (-(1 / 181440 : ℚ)) • MvPolynomial.X 1 := by
  simp only [wittenStringLogSeries_coeff, show ¬ (3 < 2) by decide, ↓reduceIte,
    eisensteinModularScaled_three, smul_smul]
  norm_num

/-- Multiplicative characteristic series of the String Witten genus in
$(\mathbb{Q}[c_4, c_6])\llbracket U \rrbracket$. -/
def wittenStringSeries : PowerSeries (MvPolynomial (Fin 2) ℚ) :=
  PowerSeries.subst wittenStringLogSeries (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))

private theorem hasSubst_wittenStringLogSeries :
    PowerSeries.HasSubst wittenStringLogSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero wittenStringLogSeries_constantCoeff

private theorem wittenStringLogSeries_pow_coeff_eq_zero {d n : ℕ} (h : n < 2 * d) :
    PowerSeries.coeff n (wittenStringLogSeries ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hsum : pq.1 + pq.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    by_cases h2 : pq.2 < 2
    · interval_cases pq.2
      · simp [PowerSeries.coeff_zero_eq_constantCoeff]
      · simp
    · have h1 : pq.1 < 2 * d := by omega
      simp [ih h1]

@[simp]
theorem wittenStringSeries_constantCoeff :
    PowerSeries.constantCoeff wittenStringSeries = 1 := by
  change MvPowerSeries.constantCoeff
    (PowerSeries.subst wittenStringLogSeries (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) = 1
  rw [PowerSeries.constantCoeff_subst hasSubst_wittenStringLogSeries]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h0 : MvPowerSeries.constantCoeff (wittenStringLogSeries ^ d) = 0 := by
      have hpos : 0 < 2 * d := by omega
      have hc := wittenStringLogSeries_pow_coeff_eq_zero hpos
      rwa [PowerSeries.coeff_zero_eq_constantCoeff] at hc
    simp [h0]

private theorem wittenStringSeries_coeff_eq_sum (n : ℕ) :
    PowerSeries.coeff n wittenStringSeries =
      ∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d (PowerSeries.exp (MvPolynomial (Fin 2) ℚ)) •
          PowerSeries.coeff n (wittenStringLogSeries ^ d) := by
  change MvPowerSeries.coeff (Finsupp.single () n)
    (PowerSeries.subst wittenStringLogSeries (PowerSeries.exp (MvPolynomial (Fin 2) ℚ))) = _
  rw [PowerSeries.coeff_subst hasSubst_wittenStringLogSeries]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rfl
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hlt : n < 2 * d := by omega
    have h0 : MvPowerSeries.coeff (Finsupp.single () n) (wittenStringLogSeries ^ d) = 0 :=
      wittenStringLogSeries_pow_coeff_eq_zero hlt
    exact hd (by simp [h0])

@[simp]
theorem wittenStringSeries_coeff_one :
    PowerSeries.coeff 1 wittenStringSeries = 0 := by
  rw [wittenStringSeries_coeff_eq_sum 1]
  simp [Finset.sum_range_succ]

@[simp]
theorem wittenStringSeries_coeff_two :
    PowerSeries.coeff 2 wittenStringSeries = (1 / 2880 : ℚ) • MvPolynomial.X 0 := by
  rw [wittenStringSeries_coeff_eq_sum 2]
  have h2 : PowerSeries.coeff 2 (wittenStringLogSeries ^ 2) = 0 :=
    wittenStringLogSeries_pow_coeff_eq_zero (by decide)
  simp [Finset.sum_range_succ, PowerSeries.coeff_exp, h2]

@[simp]
theorem wittenStringSeries_coeff_three :
    PowerSeries.coeff 3 wittenStringSeries = (-(1 / 181440 : ℚ)) • MvPolynomial.X 1 := by
  rw [wittenStringSeries_coeff_eq_sum 3]
  have h2 : PowerSeries.coeff 3 (wittenStringLogSeries ^ 2) = 0 :=
    wittenStringLogSeries_pow_coeff_eq_zero (by decide)
  have h3 : PowerSeries.coeff 3 (wittenStringLogSeries ^ 3) = 0 :=
    wittenStringLogSeries_pow_coeff_eq_zero (by decide)
  simp [Finset.sum_range_succ, PowerSeries.coeff_exp, h2, h3]

/-- Degree-$4k$ Witten genus polynomial in `StringPontryaginRing` with coefficients in
$\mathbb{Q}[c_4, c_6]$ ($p_1 = 0$). -/
def wittenStringClass (k : ℕ) : MvPolynomial {i : ℕ // 2 ≤ i} (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun j : Fin k ↦
      if hj : 1 ≤ j.1 then MvPolynomial.X ⟨j.1 + 1, by omega⟩ else 0)
    (wittenStringSeries.multiplicativeSequence k k)

@[simp]
theorem wittenStringClass_zero : wittenStringClass 0 = 1 := by
  unfold wittenStringClass
  rw [PowerSeries.multiplicativeSequence_zero_right]
  simp

@[simp]
theorem wittenStringClass_one : wittenStringClass 1 = 0 := by
  unfold wittenStringClass
  rw [PowerSeries.multiplicativeSequence_one_right 0 wittenStringSeries_constantCoeff]
  simp

/-- Weight-$8$ String Witten class: $-\frac{1}{1440} c_4 p_2$ (whose $q \to 0$ limit matches
$\hat{A}_2(0, p_2) = -\frac{1}{1440} p_2$). -/
theorem wittenStringClass_two :
    wittenStringClass 2 =
      MvPolynomial.C ((-(1 / 1440 : ℚ)) • MvPolynomial.X 0) * MvPolynomial.X ⟨2, by decide⟩ := by
  unfold wittenStringClass
  rw [PowerSeries.multiplicativeSequence_two_right 0 wittenStringSeries_constantCoeff]
  rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_X]
  simp only [wittenStringSeries_coeff_one, wittenStringSeries_coeff_two]
  have h0 : (0 : Fin 2).1 = 0 := rfl
  have h1 : (1 : Fin 2).1 = 1 := rfl
  simp only [h0, h1, show ¬ (1 ≤ 0) by decide, show (1 ≤ 1) by decide, ↓reduceDIte,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, zero_sub]
  congr 1
  congr 1
  have h2 : (2 : MvPolynomial (Fin 2) ℚ) * ((1 / 2880 : ℚ) • MvPolynomial.X 0) =
      (1 / 1440 : ℚ) • MvPolynomial.X 0 := by
    rw [two_mul, ← add_smul]
    norm_num
  rw [h2]
  exact (neg_smul (1 / 1440 : ℚ) (MvPolynomial.X 0)).symm

/-- Weight-$12$ String Witten class: $-\frac{1}{60480} c_6 p_3$ (whose $q \to 0$ limit matches
$\hat{A}_3(0, p_2, p_3) = -\frac{1}{60480} p_3$). -/
theorem wittenStringClass_three :
    wittenStringClass 3 =
      MvPolynomial.C ((-(1 / 60480 : ℚ)) • MvPolynomial.X 1) * MvPolynomial.X ⟨3, by decide⟩ := by
  unfold wittenStringClass
  rw [PowerSeries.multiplicativeSequence_three_right 0 wittenStringSeries_constantCoeff]
  rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
  simp only [wittenStringSeries_coeff_one, wittenStringSeries_coeff_two,
    wittenStringSeries_coeff_three]
  have h0 : (0 : Fin 3).1 = 0 := rfl
  have h2 : (2 : Fin 3).1 = 2 := rfl
  simp only [h0, h2, show ¬ (1 ≤ 0) by decide, show (1 ≤ 2) by decide, ↓reduceDIte,
    zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul, zero_add, sub_zero]
  congr 1
  congr 1
  rw [show (3 : MvPolynomial (Fin 2) ℚ) * ((-(1 / 181440 : ℚ)) • MvPolynomial.X 1) =
      ((-(1 / 181440 : ℚ)) • MvPolynomial.X 1) +
        ((-(1 / 181440 : ℚ)) • MvPolynomial.X 1) +
        ((-(1 / 181440 : ℚ)) • MvPolynomial.X 1) by ring,
    ← add_smul, ← add_smul]
  norm_num

/-- Nonvanishing of the weight-$8$ String Witten class. -/
theorem wittenStringClass_two_ne_zero : wittenStringClass 2 ≠ 0 := by
  rw [wittenStringClass_two]
  intro h
  have hc := congrArg (fun P ↦
    (P.coeff (Finsupp.single (⟨2, by decide⟩ : {i : ℕ // 2 ≤ i}) 1)).coeff (Finsupp.single 0 1)) h
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
  simp [MvPolynomial.coeff_X] at hc

/-- Nonvanishing of the weight-$12$ String Witten class. -/
theorem wittenStringClass_three_ne_zero : wittenStringClass 3 ≠ 0 := by
  rw [wittenStringClass_three]
  intro h
  have hc := congrArg (fun P ↦
    (P.coeff (Finsupp.single (⟨3, by decide⟩ : {i : ℕ // 2 ≤ i}) 1)).coeff (Finsupp.single 1 1)) h
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
  simp [MvPolynomial.coeff_X] at hc

/-- Evaluation of `wittenStringClass k` along a rational Pontryagin functional
$\varphi : \mathrm{StringPontryaginRing} \to_{\mathbb{Q}} \mathbb{Q}$. -/
def stringWittenGenusEval (k : ℕ) (φ : StringPontryaginRing →ₗ[ℚ] ℚ) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ m ∈ (wittenStringClass k).support,
    φ (MvPolynomial.monomial m 1) • (wittenStringClass k).coeff m

@[simp]
theorem stringWittenGenusEval_zero (φ : StringPontryaginRing →ₗ[ℚ] ℚ) :
    stringWittenGenusEval 0 φ = φ 1 • (1 : MvPolynomial (Fin 2) ℚ) := by
  unfold stringWittenGenusEval
  rw [wittenStringClass_zero]
  have hsupp : (1 : MvPolynomial {i : ℕ // 2 ≤ i} (MvPolynomial (Fin 2) ℚ)).support = {0} := by
    rw [show (1 : MvPolynomial {i : ℕ // 2 ≤ i} (MvPolynomial (Fin 2) ℚ)) =
        MvPolynomial.monomial 0 1 from rfl, MvPolynomial.support_monomial]
    simp
  rw [hsupp, Finset.sum_singleton]
  simp [MvPolynomial.monomial_zero']

@[simp]
theorem stringWittenGenusEval_one (φ : StringPontryaginRing →ₗ[ℚ] ℚ) :
    stringWittenGenusEval 1 φ = 0 := by
  unfold stringWittenGenusEval
  rw [wittenStringClass_one]
  simp

/-- Weight-$8$ Witten genus evaluation: $-\frac{1}{1440} \varphi(p_2) c_4$. -/
theorem stringWittenGenusEval_two (φ : StringPontryaginRing →ₗ[ℚ] ℚ) :
    stringWittenGenusEval 2 φ =
      (-(1 / 1440 : ℚ) * φ (MvPolynomial.X ⟨2, by decide⟩)) • MvPolynomial.X 0 := by
  unfold stringWittenGenusEval
  rw [wittenStringClass_two]
  have hterm :
      MvPolynomial.C ((-(1 / 1440 : ℚ)) • MvPolynomial.X 0) *
          (MvPolynomial.X ⟨2, by decide⟩ :
            MvPolynomial {i : ℕ // 2 ≤ i} (MvPolynomial (Fin 2) ℚ)) =
        MvPolynomial.monomial (Finsupp.single ⟨2, by decide⟩ 1)
          ((-(1 / 1440 : ℚ)) • MvPolynomial.X 0) := by
    rw [show (MvPolynomial.X ⟨2, by decide⟩ :
        MvPolynomial {i : ℕ // 2 ≤ i} (MvPolynomial (Fin 2) ℚ)) =
      MvPolynomial.monomial (Finsupp.single ⟨2, by decide⟩ 1) 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  have hne : ((-(1 / 1440 : ℚ)) • MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) h
    simp [MvPolynomial.coeff_X] at hc
  rw [hterm, MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun hc ↦ (hne hc).elim),
    Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    show MvPolynomial.monomial (Finsupp.single (⟨2, by decide⟩ : {i : ℕ // 2 ≤ i}) 1) (1 : ℚ) =
      MvPolynomial.X ⟨2, by decide⟩ from rfl, smul_smul, mul_comm]

/-- Weight-$12$ Witten genus evaluation: $-\frac{1}{60480} \varphi(p_3) c_6$. -/
theorem stringWittenGenusEval_three (φ : StringPontryaginRing →ₗ[ℚ] ℚ) :
    stringWittenGenusEval 3 φ =
      (-(1 / 60480 : ℚ) * φ (MvPolynomial.X ⟨3, by decide⟩)) • MvPolynomial.X 1 := by
  unfold stringWittenGenusEval
  rw [wittenStringClass_three]
  have hterm :
      MvPolynomial.C ((-(1 / 60480 : ℚ)) • MvPolynomial.X 1) *
          (MvPolynomial.X ⟨3, by decide⟩ :
            MvPolynomial {i : ℕ // 2 ≤ i} (MvPolynomial (Fin 2) ℚ)) =
        MvPolynomial.monomial (Finsupp.single ⟨3, by decide⟩ 1)
          ((-(1 / 60480 : ℚ)) • MvPolynomial.X 1) := by
    rw [show (MvPolynomial.X ⟨3, by decide⟩ :
        MvPolynomial {i : ℕ // 2 ≤ i} (MvPolynomial (Fin 2) ℚ)) =
      MvPolynomial.monomial (Finsupp.single ⟨3, by decide⟩ 1) 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  have hne : ((-(1 / 60480 : ℚ)) • MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 1 1)) h
    simp [MvPolynomial.coeff_X] at hc
  rw [hterm, MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun hc ↦ (hne hc).elim),
    Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    show MvPolynomial.monomial (Finsupp.single (⟨3, by decide⟩ : {i : ℕ // 2 ≤ i}) 1) (1 : ℚ) =
      MvPolynomial.X ⟨3, by decide⟩ from rfl, smul_smul, mul_comm]

/-! ### Analytic Bridge for Rational Hurwitz Polynomials and Witten Genus -/

/-- Evaluation of the rational Hurwitz Eisenstein polynomials `eisensteinModularScaled n` at
$(E_4(\tau), E_6(\tau))$ multiplied by $(2\pi i)^{2n}$ recovers the holomorphic Eisenstein series
$G_{2n}(\tau)$ for all $n \ge 2$. -/
theorem eisensteinModularScaled_eval_eq_eisensteinG :
    ∀ (n : ℕ) (hn : 2 ≤ n) (τ : ℍ),
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]
          (eisensteinModularScaled n) *
        (2 * Real.pi * Complex.I) ^ (2 * n) =
        ModularForm.eisensteinG (by omega : 3 ≤ 2 * n) τ
  | 0, hn, _ => by omega
  | 1, hn, _ => by omega
  | 2, _, τ => by
    rw [eisensteinModularScaled_two, ModularForm.eisensteinG_four_apply]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero]
    have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ 4 = 16 * (Real.pi : ℂ) ^ 4 := by
      have hi4 : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
        norm_num
      ring_nf
      rw [hi4]
      ring
    rw [hpow, map_div₀, map_one, map_ofNat]
    ring
  | 3, _, τ => by
    rw [eisensteinModularScaled_three, ModularForm.eisensteinG_six_apply]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ 6 = -64 * (Real.pi : ℂ) ^ 6 := by
      have hi6 : Complex.I ^ 6 = -1 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]
        norm_num
      ring_nf
      rw [hi6]
      ring
    rw [hpow, map_neg, map_div₀, map_one, map_ofNat]
    ring
  | n + 4, _, τ => by
    let φ : MvPolynomial (Fin 2) ℚ →+* ℂ :=
      MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]
    have hrec := ModularForm.hurwitz_eisensteinG_recurrence_antidiagonal (n := n + 4) (by omega) τ
    have hden : (((n + 4 : ℕ) : ℂ) - 3) * (2 * ((n + 4 : ℕ) : ℂ) - 1) *
        (2 * ((n + 4 : ℕ) : ℂ) + 1) ≠ 0 := by
      have h1 : (((n + 4 : ℕ) : ℂ) - 3) ≠ 0 := by
        exact_mod_cast (by omega : (n + 4 : ℤ) - 3 ≠ 0)
      have h2 : (2 * ((n + 4 : ℕ) : ℂ) - 1) ≠ 0 := by
        exact_mod_cast (by omega : 2 * (n + 4 : ℤ) - 1 ≠ 0)
      have h3 : (2 * ((n + 4 : ℕ) : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (by omega : 2 * (n + 4 : ℤ) + 1 ≠ 0)
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    apply mul_left_cancel₀ hden
    rw [hrec]
    change (((n + 4 : ℕ) : ℂ) - 3) * (2 * ((n + 4 : ℕ) : ℂ) - 1) *
        (2 * ((n + 4 : ℕ) : ℂ) + 1) *
        (φ (eisensteinModularScaled (n + 4)) * (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * (n + 4))) = _
    rw [eisensteinModularScaled_add_four]
    have hφC : ∀ q : ℚ, φ (algebraMap ℚ (MvPolynomial (Fin 2) ℚ) q) = (q : ℂ) := by
      intro q
      simp [φ, MvPolynomial.algebraMap_eq]
    simp only [Algebra.smul_def, map_mul, map_sum, hφC]
    push_cast
    have hden' : (((n : ℂ) + 4 - 3) * (2 * ((n : ℂ) + 4) - 1) * (2 * ((n : ℂ) + 4) + 1)) ≠ 0 := by
      simpa using hden
    have hcancel :
        (((n : ℂ) + 4 - 3) * (2 * ((n : ℂ) + 4) - 1) * (2 * ((n : ℂ) + 4) + 1)) *
            ((((n : ℂ) + 4 - 3) * (2 * ((n : ℂ) + 4) - 1) * (2 * ((n : ℂ) + 4) + 1))⁻¹ *
              (3 : ℂ)) = 3 := by
      rw [← mul_assoc, mul_inv_cancel₀ hden', one_mul]
    rw [← mul_assoc, ← mul_assoc, hcancel, mul_assoc, Finset.sum_mul]
    congr 1
    rw [← Finset.sum_attach
      ((Finset.HasAntidiagonal.antidiagonal (n + 4)).filter (fun pq ↦ 2 ≤ pq.1 ∧ 2 ≤ pq.2))]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    have hpq := Finset.mem_filter.mp pq.2
    have hsum : pq.1.1 + pq.1.2 = n + 4 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq.1
    have hp2 : 2 ≤ pq.1.1 := hpq.2.1
    have hq2 : 2 ≤ pq.1.2 := hpq.2.2
    have ih1 := eisensteinModularScaled_eval_eq_eisensteinG pq.1.1 hp2 τ
    have ih2 := eisensteinModularScaled_eval_eq_eisensteinG pq.1.2 hq2 τ
    have hpow :
        (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * (n + 4)) =
          (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * pq.1.1) *
            (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * pq.1.2) := by
      rw [← pow_add, ← mul_add, hsum]
    rw [hpow]
    change (2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1) *
        (MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]
            (eisensteinModularScaled pq.1.1) *
          MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]
            (eisensteinModularScaled pq.1.2)) *
        ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * pq.1.1) *
          (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * pq.1.2)) = _
    calc
      (2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1) *
          (MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]
              (eisensteinModularScaled pq.1.1) *
            MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]
              (eisensteinModularScaled pq.1.2)) *
          ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * pq.1.1) *
            (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * pq.1.2)) =
        (2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1) *
          (MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]
              (eisensteinModularScaled pq.1.1) *
            (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * pq.1.1)) *
          (MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]
              (eisensteinModularScaled pq.1.2) *
            (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * pq.1.2)) := by ring
      _ = (2 * (pq.1.1 : ℂ) - 1) * (2 * (pq.1.2 : ℂ) - 1) *
          ModularForm.eisensteinG (by omega : 3 ≤ 2 * pq.1.1) τ *
          ModularForm.eisensteinG (by omega : 3 ≤ 2 * pq.1.2) τ := by rw [ih1, ih2]
termination_by n => n

/-- Exact identity expressing `ModularForm.wittenBosonicFactor τ x` as the normalized odd Jacobi
theta ratio $\theta_1'(0, \tau) x / \theta_1(x, \tau)$. -/
theorem wittenBosonicFactor_eq_mul_deriv_div_jacobiOddTheta (τ : ℍ) (x : ℂ) :
    ModularForm.wittenBosonicFactor τ x =
      deriv (τ.jacobiOddTheta) 0 * x / τ.jacobiOddTheta x := by
  obtain ⟨c, hc, hθ⟩ := exists_jacobiTheta₂_eq_mul_qTheta τ.im_pos
  let a : ℂ := c * Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4 + Real.pi * Complex.I / 2)
  have ha : a ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
  have hjac : ∀ z : ℂ,
      τ.jacobiOddTheta z =
        a * (Complex.exp (Real.pi * Complex.I * z) * ModularForm.thetaExpProd (τ : ℂ) (-z)) := by
    intro z
    rw [UpperHalfPlane.jacobiOddTheta_def]
    have hshift : z + (1 + (τ : ℂ)) / 2 = (z + 1 + (τ : ℂ)) - (1 + (τ : ℂ)) / 2 := by ring
    rw [hshift, hθ (z + 1 + (τ : ℂ))]
    have hq : TauCeti.qTheta (Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)))
        (Complex.exp (2 * Real.pi * Complex.I * (z + 1 + (τ : ℂ)))) =
        ModularForm.thetaExpProd (τ : ℂ) (-z) := by
      rw [← ModularForm.thetaExpProd_def, show z + 1 + (τ : ℂ) = (z + (τ : ℂ)) + 1 by ring,
        ModularForm.thetaExpProd_add_one_right, ModularForm.thetaExpProd_add_tau τ.im_pos,
        ModularForm.thetaExpProd_neg]
    rw [hq]
    have hexp :
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4 + Real.pi * Complex.I * (z + 1 / 2)) =
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4 + Real.pi * Complex.I / 2) *
          Complex.exp (Real.pi * Complex.I * z) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    simp only [a]
    ring
  let K : ℂ := 2 * Real.pi * Complex.I * ModularForm.eta (τ : ℂ) ^ 2 * a /
    Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 6)
  have hfactor : ∀ z : ℂ,
      ModularForm.wittenBosonicFactor (τ : ℂ) z = K * (z / τ.jacobiOddTheta z) := by
    intro z
    rw [ModularForm.wittenBosonicFactor_def, hjac z]
    have hexp :
        Complex.exp (Real.pi * Complex.I * ((τ : ℂ) / 6 + z)) =
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 6) *
          Complex.exp (Real.pi * Complex.I * z) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    have h1 : Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 6) ≠ 0 := Complex.exp_ne_zero _
    simp only [K]
    field_simp [ha, h1]
  have hlim_ratio :
      Filter.Tendsto (fun z : ℂ ↦ z / τ.jacobiOddTheta z) (𝓝[≠] 0)
        (𝓝 ((deriv (τ.jacobiOddTheta) 0)⁻¹)) := by
    have hd : HasDerivAt (τ.jacobiOddTheta) (deriv (τ.jacobiOddTheta) 0) 0 :=
      (τ.differentiable_jacobiOddTheta 0).hasDerivAt
    have hslope : Filter.Tendsto (fun z : ℂ ↦ τ.jacobiOddTheta z / z) (𝓝[≠] 0)
        (𝓝 (deriv (τ.jacobiOddTheta) 0)) := by
      have hd' := hasDerivAt_iff_tendsto_slope.mp hd
      refine hd'.congr fun w ↦ ?_
      simp [slope_def_field, UpperHalfPlane.jacobiOddTheta_zero]
    simpa [inv_div] using hslope.inv₀ (τ.deriv_jacobiOddTheta_zero_ne_zero)
  have hlim_rhs :
      Filter.Tendsto (fun z : ℂ ↦ ModularForm.wittenBosonicFactor (τ : ℂ) z) (𝓝[≠] 0)
        (𝓝 (K * (deriv (τ.jacobiOddTheta) 0)⁻¹)) := by
    simpa [hfactor] using hlim_ratio.const_mul K
  have hKinv : K * (deriv (τ.jacobiOddTheta) 0)⁻¹ = 1 :=
    tendsto_nhds_unique hlim_rhs (ModularForm.tendsto_wittenBosonicFactor_zero τ.im_pos)
  have hK : K = deriv (τ.jacobiOddTheta) 0 := by
    calc
      K = K * (deriv (τ.jacobiOddTheta) 0)⁻¹ * deriv (τ.jacobiOddTheta) 0 := by
        rw [mul_assoc, inv_mul_cancel₀ (τ.deriv_jacobiOddTheta_zero_ne_zero), mul_one]
      _ = deriv (τ.jacobiOddTheta) 0 := by rw [hKinv, one_mul]
  rw [hfactor x, hK, mul_div_assoc]

private theorem hasDerivAt_wittenExpSeries (τ : ℍ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖)
    {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt
      (fun w : ℂ ↦ ∑' m : ℕ,
        (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ)) * w ^ (2 * m + 4))
      (-(τ.periodPair.weierstrassZeta z - 1 / z)) z := by
  let r₁ : ℝ := (‖z‖ + r) / 2
  have hr₁_pos : 0 < r₁ := by
    have : 0 ≤ ‖z‖ := norm_nonneg z
    dsimp only [r₁]
    linarith
  have hz_lt_r₁ : ‖z‖ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt_r : r₁ < r := by dsimp only [r₁]; linarith
  have hr₁_norm : ‖(r₁ : ℂ)‖ < r := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
  let g : ℕ → ℂ → ℂ := fun m w ↦
    (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ)) * w ^ (2 * m + 4)
  let g' : ℕ → ℂ → ℂ := fun m w ↦ τ.periodPair.G (2 * m + 4) * w ^ (2 * m + 3)
  let u : ℕ → ℝ := fun m ↦ ‖-(τ.periodPair.G (2 * m + 4) * (r₁ : ℂ) ^ (2 * m + 3))‖
  have hu : Summable u :=
    (τ.periodPair.hasSum_weierstrassZeta_sub_inv hr0 hr hr₁_norm).summable.norm
  have hg : ∀ (m : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r₁ → HasDerivAt (g m) (g' m y) y := by
    intro m y _
    have hpow := (hasDerivAt_pow (2 * m + 4) y).const_mul
      (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ))
    have hne : ((2 * m + 4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 4 ≠ 0)
    have hval : (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ)) *
        (((2 * m + 4 : ℕ) : ℂ) * y ^ (2 * m + 4 - 1)) = g' m y := by
      simp only [g', show 2 * m + 4 - 1 = 2 * m + 3 by omega]
      rw [← mul_assoc, div_mul_cancel₀ _ hne]
    rwa [hval] at hpow
  have hg' : ∀ (m : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r₁ → ‖g' m y‖ ≤ u m := by
    intro m y hy
    have hy_lt : ‖y‖ < r₁ := by simpa [Metric.mem_ball] using hy
    simp only [u, g', norm_neg, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr₁_pos.le]
    gcongr
  have hg0 : Summable (fun m : ℕ ↦ g m 0) := by
    have h0 : (fun m : ℕ ↦ g m 0) = 0 := by
      ext m
      simp [g, zero_pow (by omega : 2 * m + 4 ≠ 0)]
    rw [h0]
    exact summable_zero
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r₁).isPreconnected hg hg' (Metric.mem_ball_self hr₁_pos) hg0
    (by simpa [Metric.mem_ball] using hz_lt_r₁)
  have hsum_val : (∑' m : ℕ, g' m z) = -(τ.periodPair.weierstrassZeta z - 1 / z) := by
    have hneg := (τ.periodPair.hasSum_weierstrassZeta_sub_inv hr0 hr hz).tsum_eq
    have htsum_neg : (∑' m : ℕ, -(g' m z)) = -(∑' m : ℕ, g' m z) := tsum_neg
    have heq : -(∑' m : ℕ, g' m z) = τ.periodPair.weierstrassZeta z - 1 / z := by
      rw [← htsum_neg]
      exact hneg
    calc
      ∑' m : ℕ, g' m z = -(-(∑' m : ℕ, g' m z)) := (neg_neg _).symm
      _ = -(τ.periodPair.weierstrassZeta z - 1 / z) := congrArg Neg.neg heq
  rwa [hsum_val] at hd

private theorem wittenBosonicFactor_eq_exp_on_ball (τ : ℍ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖)
    {z : ℂ} (hz0 : 0 < ‖z‖) (hzr : ‖z‖ < r) :
    ModularForm.wittenBosonicFactor (τ : ℂ) z =
      Complex.exp
        ((1 / 2 : ℂ) * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * z ^ 2 +
          ∑' m : ℕ,
            (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ)) * z ^ (2 * m + 4)) := by
  let η₁ : ℂ := τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩
  let S : ℂ → ℂ := fun w ↦
    (1 / 2 : ℂ) * η₁ * w ^ 2 +
      ∑' m : ℕ, (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ)) * w ^ (2 * m + 4)
  let h : ℂ → ℂ := fun w ↦ Complex.exp (S w)
  have hS0 : S 0 = 0 := by
    simp [S]
  have hh0 : h 0 = 1 := by
    simp [h, hS0]
  have hS_deriv : ∀ w : ℂ, ‖w‖ < r →
      HasDerivAt S (η₁ * w - (τ.periodPair.weierstrassZeta w - 1 / w)) w := by
    intro w hw
    have hd1 : HasDerivAt (fun u : ℂ ↦ (1 / 2 : ℂ) * η₁ * u ^ 2) (η₁ * w) w := by
      have hsq : HasDerivAt (fun u : ℂ ↦ u ^ 2) (2 * w ^ (2 - 1)) w := hasDerivAt_pow 2 w
      simpa [mul_assoc, mul_comm, mul_left_comm] using hsq.const_mul ((1 / 2 : ℂ) * η₁)
    have hd2 := hasDerivAt_wittenExpSeries τ hr0 hr hw
    have hadd : HasDerivAt S (η₁ * w + -(τ.periodPair.weierstrassZeta w - 1 / w)) w :=
      hd1.add hd2
    rwa [← sub_eq_add_neg] at hadd
  have hnotLat : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < r → w ∉ τ.periodPair.lattice := by
    intro w hw0 hwr hmem
    have hle := hr ⟨w, hmem⟩ (norm_pos_iff.mp hw0)
    linarith
  have hh_deriv : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < r →
      HasDerivAt h ((1 / w - deriv (τ.jacobiOddTheta) w / τ.jacobiOddTheta w) * h w) w := by
    intro w hw0 hwr
    have hSd := hS_deriv w hwr
    have hθ := τ.deriv_jacobiOddTheta_div_eq_weierstrassZeta_sub (hnotLat w hw0 hwr)
    have heq : η₁ * w - (τ.periodPair.weierstrassZeta w - 1 / w) =
        1 / w - deriv (τ.jacobiOddTheta) w / τ.jacobiOddTheta w := by
      rw [hθ]
      ring
    rw [heq] at hSd
    simpa [h, mul_comm] using hSd.cexp
  let g : ℝ → ℂ := fun t ↦
    if t = 0 then deriv (τ.jacobiOddTheta) 0
    else τ.jacobiOddTheta ((t : ℂ) * z) * h ((t : ℂ) * z) / ((t : ℂ) * z)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have htz_pos : 0 < ‖(t : ℂ) * z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact mul_pos ht.1 hz0
    have htz_lt : ‖(t : ℂ) * z‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      calc
        t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
        _ < r := by simpa using hzr
    have hw_ne : (t : ℂ) * z ≠ 0 := norm_pos_iff.mp htz_pos
    have hθ_ne : τ.jacobiOddTheta ((t : ℂ) * z) ≠ 0 := by
      intro h0
      exact hnotLat ((t : ℂ) * z) htz_pos htz_lt ((τ.jacobiOddTheta_eq_zero_iff _).mp h0)
    have h1 : HasDerivAt (fun w : ℂ ↦ τ.jacobiOddTheta w * h w / w) 0 ((t : ℂ) * z) := by
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
      have hdθ : HasDerivAt (fun w : ℂ ↦ τ.jacobiOddTheta w)
          (deriv (τ.jacobiOddTheta) ((t : ℂ) * z)) ((t : ℂ) * z) :=
        (τ.differentiable_jacobiOddTheta _).hasDerivAt
      have hdh := hh_deriv ((t : ℂ) * z) htz_pos htz_lt
      have hprod := hdθ.mul hdh
      have hdiv := hprod.div (hasDerivAt_id ((t : ℂ) * z)) hw_ne
      have hzero :
          ((deriv (τ.jacobiOddTheta) ((t : ℂ) * z) * h ((t : ℂ) * z) +
              τ.jacobiOddTheta ((t : ℂ) * z) *
                ((1 / ((t : ℂ) * z) -
                    deriv (τ.jacobiOddTheta) ((t : ℂ) * z) / τ.jacobiOddTheta ((t : ℂ) * z)) *
                  h ((t : ℂ) * z))) * ((t : ℂ) * z) -
            τ.jacobiOddTheta ((t : ℂ) * z) * h ((t : ℂ) * z) * 1) / ((t : ℂ) * z) ^ 2 = 0 := by
        field_simp [ht_ne, hz_ne, hθ_ne]
        ring
      have hdiv' : HasDerivAt (fun w : ℂ ↦ τ.jacobiOddTheta w * h w / w)
          (((deriv (τ.jacobiOddTheta) ((t : ℂ) * z) * h ((t : ℂ) * z) +
              τ.jacobiOddTheta ((t : ℂ) * z) *
                ((1 / ((t : ℂ) * z) -
                    deriv (τ.jacobiOddTheta) ((t : ℂ) * z) / τ.jacobiOddTheta ((t : ℂ) * z)) *
                  h ((t : ℂ) * z))) * ((t : ℂ) * z) -
            τ.jacobiOddTheta ((t : ℂ) * z) * h ((t : ℂ) * z) * 1) / ((t : ℂ) * z) ^ 2)
          ((t : ℂ) * z) := hdiv
      rwa [hzero] at hdiv'
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hcomp : HasDerivAt (fun s : ℝ ↦
        τ.jacobiOddTheta ((s : ℂ) * z) * h ((s : ℂ) * z) / ((s : ℂ) * z)) 0 t := by
      have hc := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
      have hval :
          ((ContinuousLinearMap.toSpanSingleton ℂ (0 : ℂ)).restrictScalars ℝ) z = 0 := by
        simp
      rw [hval] at hc
      exact hc
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht0] with s hs
    simp [g, hs]
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have hlim_slope :
          Filter.Tendsto (fun s : ℝ ↦ τ.jacobiOddTheta ((s : ℂ) * z) / ((s : ℂ) * z))
            (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (τ.jacobiOddTheta) 0)) := by
        have hd : HasDerivAt (τ.jacobiOddTheta) (deriv (τ.jacobiOddTheta) 0) 0 :=
          (τ.differentiable_jacobiOddTheta 0).hasDerivAt
        have hslope : Filter.Tendsto (fun w : ℂ ↦ τ.jacobiOddTheta w / w) (𝓝[≠] 0)
            (𝓝 (deriv (τ.jacobiOddTheta) 0)) := by
          have hd' := hasDerivAt_iff_tendsto_slope.mp hd
          refine hd'.congr fun w ↦ ?_
          simp [slope_def_field, UpperHalfPlane.jacobiOddTheta_zero]
        have hmap : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ) * z) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Continuous (fun s : ℝ ↦ (s : ℂ) * z) :=
              Complex.continuous_ofReal.mul continuous_const
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) (norm_pos_iff.mp hz0)
        exact hslope.comp hmap
      have hlim_h : Filter.Tendsto (fun s : ℝ ↦ h ((s : ℂ) * z)) (𝓝 (0 : ℝ)) (𝓝 1) := by
        have hScont : ContinuousAt S 0 := (hS_deriv 0 (by simpa using hr0)).continuousAt
        have hhcont : ContinuousAt h 0 := hScont.cexp
        have hline : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ) * z) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
          have hc : Continuous (fun s : ℝ ↦ (s : ℂ) * z) :=
            Complex.continuous_ofReal.mul continuous_const
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
        have hcomp := hhcont.tendsto.comp hline
        simpa [Function.comp_def, hh0] using hcomp
      have hlim : Filter.Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (τ.jacobiOddTheta) 0)) := by
        have hprod := hlim_slope.mul (hlim_h.mono_left nhdsWithin_le_nhds)
        rw [mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 0 := hs
        simp [g, hs', mul_div_right_comm]
      have hcont0 : ContinuousAt g 0 := by
        rw [continuousAt_iff_punctured_nhds]
        simpa [g] using hlim
      exact hcont0.continuousWithinAt
    · have htz_pos : 0 < ‖(t : ℂ) * z‖ := by
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact mul_pos ht_pos hz0
      have htz_lt : ‖(t : ℂ) * z‖ < r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc
          t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ < r := by simpa using hzr
      have hcont_at : ContinuousAt g t := by
        have hc1 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * z) t :=
          (Complex.continuous_ofReal.mul continuous_const).continuousAt
        have hc2 : ContinuousAt (fun s : ℝ ↦ τ.jacobiOddTheta ((s : ℂ) * z)) t :=
          (τ.differentiable_jacobiOddTheta.continuous.continuousAt (x := (t : ℂ) * z)).comp
            (f := fun s : ℝ ↦ (s : ℂ) * z) hc1
        have hc3 : ContinuousAt (fun s : ℝ ↦ h ((s : ℂ) * z)) t :=
          (hh_deriv _ htz_pos htz_lt).continuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * z) hc1
        have hdiv := (hc2.mul hc3).div hc1 (norm_pos_iff.mp htz_pos)
        refine hdiv.congr ?_
        filter_upwards [isOpen_ne.mem_nhds ht0] with s hs
        simp [g, hs]
      exact hcont_at.continuousWithinAt
  have hconst_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = g (1 / 2) := by
    intro t ht
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ by simp)
      (convex_Ioo (0 : ℝ) 1) hhalf ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    exact hle
  have h0_eq : g 0 = g (1 / 2) :=
    tendsto_nhds_unique
      ((hg_cont 0 (Set.left_mem_Icc.mpr zero_le_one)).mono_left
        (nhdsWithin_le_iff.mpr <| by
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
          exact Set.Ioo_subset_Icc_self hs))
      (tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
        exact (hconst_open s hs).symm)
  have h1_eq : g 1 = g (1 / 2) :=
    tendsto_nhds_unique
      ((hg_cont 1 (Set.right_mem_Icc.mpr zero_le_one)).mono_left
        (nhdsWithin_le_iff.mpr <| by
          filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
          exact Set.Ioo_subset_Icc_self hs))
      (tendsto_const_nhds.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with s hs
        exact (hconst_open s hs).symm)
  have hconst : g 1 = g 0 := h1_eq.trans h0_eq.symm
  simp only [g, one_ne_zero, ↓reduceIte, Complex.ofReal_one, one_mul] at hconst
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz0
  have hθ_ne : τ.jacobiOddTheta z ≠ 0 := by
    intro h0
    exact hnotLat z hz0 hzr ((τ.jacobiOddTheta_eq_zero_iff z).mp h0)
  rw [wittenBosonicFactor_eq_mul_deriv_div_jacobiOddTheta]
  have hmul : τ.jacobiOddTheta z * h z = deriv (τ.jacobiOddTheta) 0 * z := by
    calc
      τ.jacobiOddTheta z * h z = (τ.jacobiOddTheta z * h z / z) * z := by
        rw [div_mul_cancel₀ _ hz_ne]
      _ = deriv (τ.jacobiOddTheta) 0 * z := by rw [hconst]
  rw [← hmul, mul_div_cancel_left₀ _ hθ_ne]

/-- Analytic Witten genus exponential identity on small String Chern roots:
when `ModularForm.IsStringChernRoots x` ($\sum_j x_j^2 = 0$), the quasi-modular $\eta_1(\tau)$
anomaly cancels identically, expressing `ModularForm.wittenGenusProd τ x` solely in terms of the
holomorphic Eisenstein series $G_{2m+4}(\tau)$ ($m \ge 0$). -/
theorem wittenGenusProd_eq_exp_eisenstein_of_isStringChernRoots
    {ι : Type*} [Fintype ι] (τ : ℍ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : τ.periodPair.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖)
    {x : ι → ℂ} (hx : ModularForm.IsStringChernRoots x)
    (hx0 : ∀ j, 0 < ‖x j‖) (hxr : ∀ j, ‖x j‖ < r) :
    ModularForm.wittenGenusProd τ x =
      Complex.exp (∑' m : ℕ,
        (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ)) * (∑ j : ι, x j ^ (2 * m + 4))) := by
  rw [ModularForm.wittenGenusProd_def]
  have hfac : ∀ j : ι, ModularForm.wittenBosonicFactor (τ : ℂ) (x j) =
      Complex.exp
        ((1 / 2 : ℂ) * τ.periodPair.quasiPeriod ⟨1, τ.one_mem_lattice_periodPair⟩ * x j ^ 2 +
          ∑' m : ℕ,
            (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ)) * x j ^ (2 * m + 4)) :=
    fun j ↦ wittenBosonicFactor_eq_exp_on_ball τ hr0 hr (hx0 j) (hxr j)
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.sum_sq_eq_zero, mul_zero, zero_add]
  have hsumm : ∀ j : ι, Summable (fun m : ℕ ↦
      (τ.periodPair.G (2 * m + 4) / ((2 * m + 4 : ℕ) : ℂ)) * x j ^ (2 * m + 4)) := by
    intro j
    have hnorm := τ.periodPair.hasSum_weierstrassZeta_sub_inv hr0 hr (hxr j)
    have hbound : Summable (fun m : ℕ ↦
        ‖-(τ.periodPair.G (2 * m + 4) * x j ^ (2 * m + 3))‖ * ‖x j‖) :=
      hnorm.summable.norm.mul_right ‖x j‖
    refine Summable.of_norm_bounded hbound fun m ↦ ?_
    rw [norm_mul, norm_div, norm_neg, norm_mul, norm_pow, norm_pow,
      show 2 * m + 4 = (2 * m + 3) + 1 by omega, pow_succ]
    have hm1 : (1 : ℝ) ≤ ‖((2 * m + 4 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast (by omega : 1 ≤ 2 * m + 4)
    have hdiv : ‖τ.periodPair.G (2 * m + 4)‖ / ‖((2 * m + 4 : ℕ) : ℂ)‖ ≤
        ‖τ.periodPair.G (2 * m + 4)‖ := div_le_self (norm_nonneg _) hm1
    calc
      ‖τ.periodPair.G (2 * m + 4)‖ / ‖((2 * m + 4 : ℕ) : ℂ)‖ * (‖x j‖ ^ (2 * m + 3) * ‖x j‖) ≤
          ‖τ.periodPair.G (2 * m + 4)‖ * (‖x j‖ ^ (2 * m + 3) * ‖x j‖) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = ‖τ.periodPair.G (2 * m + 4)‖ * ‖x j‖ ^ (2 * m + 3) * ‖x j‖ := by ring
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsumm j)]
  congr 1
  ext m
  rw [Finset.mul_sum]

/-! ### Non-vacuity witness -/

example :
    ∃ (φ₂ φ₃ φ₄ : StringPontryaginRing →ₗ[ℚ] ℚ),
      φ₄ (MvPolynomial.X ⟨4, by decide⟩) ≠ φ₄ (MvPolynomial.X ⟨2, by decide⟩ ^ 2) ∧
      stringWittenGenusEval 2 φ₂ ≠ 0 ∧
      stringWittenGenusEval 3 φ₃ ≠ 0 := by
  refine ⟨MvPolynomial.lcoeff ℚ (Finsupp.single ⟨2, by decide⟩ 1),
    MvPolynomial.lcoeff ℚ (Finsupp.single ⟨3, by decide⟩ 1),
    MvPolynomial.lcoeff ℚ (Finsupp.single ⟨4, by decide⟩ 1), ?_, ?_, ?_⟩
  · have hneq : Finsupp.single (⟨2, by decide⟩ : {i : ℕ // 2 ≤ i}) 2 ≠
        Finsupp.single (⟨4, by decide⟩ : {i : ℕ // 2 ≤ i}) 1 := by
      intro heq
      have := congrArg (fun f ↦ f ⟨4, by decide⟩) heq
      simp at this
    simp [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow, hneq]
  · rw [stringWittenGenusEval_two]
    intro h
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) h
    simp [MvPolynomial.coeff_X, MvPolynomial.lcoeff_apply] at hc
  · rw [stringWittenGenusEval_three]
    intro h
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 1 1)) h
    simp [MvPolynomial.coeff_X, MvPolynomial.lcoeff_apply] at hc

end PaperLib.AlgebraicTopology.ChromaticHomotopy
