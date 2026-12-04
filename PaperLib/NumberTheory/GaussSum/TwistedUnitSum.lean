module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum

/-!
# Twisted Unit Gauss Sums and Cotangent Bounds

This module formalizes additive character orthogonality and finite Fourier expansions over
$\mathbb{Z}/p\mathbb{Z}$, bridges Mathlib's primitive additive character `ZMod.stdAddChar` to the
$1$-periodic additive character `CircleMethod.stdExp`, introduces the incomplete bimodular
exponential sums (twisted unit Gauss sums) $S_{q,m}(j)$ together with their total nonzero-frequency
sum $T_{q,m}$ and $\ell^1$ frequency norm sum $A_{q,m}$, proves the exact cancellation identity
$T_{q,m} = -S_{q,m}(0)$, and establishes closed-form trigonometric identities and pointwise
cotangent bounds for $S_{q,m}(j)$.

## Main declarations

- `GaussSum.sum_stdAddChar_mul_eq_ite`, `GaussSum.inv_cast_mul_sum_stdAddChar_mul_sub`,
  `GaussSum.one_div_mul_sum_stdAddChar_mul_sub`: additive character orthogonality over
  $\mathbb{Z}/p\mathbb{Z}$.
- `GaussSum.sum_Ico_stdAddChar_mul_of_ne_zero`, `GaussSum.sum_Ico_stdAddChar_neg_mul`,
  `GaussSum.sum_units_stdAddChar_mul`, `GaussSum.pow_eq_one_div_mul_sum_Ico_sum_stdAddChar`:
  incomplete and unit character sums and finite Fourier expansion over $\{1, \dots, p - 1\}$.
- `GaussSum.stdExp_nat_mul`, `GaussSum.stdAddChar_intCast_eq_stdExp`,
  `GaussSum.stdAddChar_natCast_eq_stdExp`, `GaussSum.stdAddChar_eq_stdExp_val`: bridges between
  `ZMod.stdAddChar` and `CircleMethod.stdExp`.
- `GaussSum.twistedUnitGaussSum`, `GaussSum.sumTwistedUnitGaussSum`,
  `GaussSum.sumNormTwistedUnitGaussSum`,
  `GaussSum.sumTwistedUnitGaussSum_eq_neg_twistedUnitGaussSum_zero`: the sums $S_{q,m}(j)$,
  $T_{q,m}$, and $A_{q,m}$, degenerate evaluations at $p = 1$ and $j = 0$, nonnegativity of
  $A_{q,m}$, and the exact identity $T_{q,m} = -S_{q,m}(0)$.
- `GaussSum.sum_Ico_stdExp_eq_exp_mul_sin_div_sin`,
  `GaussSum.twistedUnitGaussSum_natCast_eq_sum_Ico_stdExp`,
  `GaussSum.twistedUnitGaussSum_natCast_eq_exp_mul_sin_div_sin`,
  `GaussSum.norm_twistedUnitGaussSum_natCast_le_abs_cos_add_sin_mul_abs_cot`: trigonometric
  closed-form evaluation and pointwise cotangent bound for $S_{q,m}(j)$.
-/

@[expose] public section

namespace GaussSum

/-! ### Additive character orthogonality and finite Fourier expansion -/

section AdditiveCharacterOrthogonality

variable {p : ℕ} [NeZero p]

/-- For a positive integer $p$ and any $x \in \mathbb{Z}/p\mathbb{Z}$, the character sum
$\sum_{j \in \mathbb{Z}/p\mathbb{Z}} \psi_p(j x)$ equals $p$ if $x = 0$ and $0$ otherwise. -/
theorem sum_stdAddChar_mul_eq_ite (x : ZMod p) :
    (∑ j : ZMod p, ZMod.stdAddChar (j * x)) = if x = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := p)) x (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  exact h.trans (by split_ifs <;> simp)

/-- Orthogonality of the standard additive character on $\mathbb{Z}/p\mathbb{Z}$: for a positive
integer $p$ and $a, r \in \mathbb{Z}/p\mathbb{Z}$,
$p^{-1} \sum_{j \in \mathbb{Z}/p\mathbb{Z}} \psi_p(j(a - r)) = 1$ if $a = r$ and $0$ otherwise. -/
theorem inv_cast_mul_sum_stdAddChar_mul_sub (a r : ZMod p) :
    ((p : ℂ)⁻¹ * ∑ j : ZMod p, ZMod.stdAddChar (j * (a - r))) =
      if a = r then 1 else 0 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [sum_stdAddChar_mul_eq_ite (a - r)]
  simp only [sub_eq_zero]
  split_ifs
  · exact inv_mul_cancel₀ hp
  · exact mul_zero _

/-- Orthogonality of the standard additive character on $\mathbb{Z}/p\mathbb{Z}$ written with
$1 / p$: for $p \ge 1$ and $a, r \in \mathbb{Z}/p\mathbb{Z}$,
$\frac{1}{p} \sum_{j \in \mathbb{Z}/p\mathbb{Z}} \psi_p(j(a - r)) = 1$ if $a = r$ and $0$
otherwise. -/
theorem one_div_mul_sum_stdAddChar_mul_sub (a r : ZMod p) :
    ((1 / (p : ℂ)) * ∑ j : ZMod p, ZMod.stdAddChar (j * (a - r))) =
      if a = r then 1 else 0 := by
  rw [one_div, inv_cast_mul_sum_stdAddChar_mul_sub]

/-- For $p \ge 1$ and a nonzero $r \in \mathbb{Z}/p\mathbb{Z}$, the sum of $\psi_p(j r)$ over
$j \in \{1, \dots, p - 1\}$ equals $-1$. -/
theorem sum_Ico_stdAddChar_mul_of_ne_zero {r : ZMod p} (hr : r ≠ 0) :
    (∑ j ∈ Finset.Ico 1 p, ZMod.stdAddChar ((j : ZMod p) * r)) = -1 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hfull : (∑ j : ZMod p, ZMod.stdAddChar (j * r)) = 0 := by
    rw [sum_stdAddChar_mul_eq_ite r, ite_eq_right hr]
  have huniv :
      (∑ j : ZMod p, ZMod.stdAddChar (j * r)) =
        ∑ j ∈ Finset.range p, ZMod.stdAddChar ((j : ZMod p) * r) := by
    refine Finset.sum_bij (fun (j : ZMod p) _ ↦ j.val)
      (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
      (fun j₁ _ j₂ _ h ↦ ZMod.val_injective p h)
      (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun j _ ↦ by rw [ZMod.natCast_zmod_val])
  rw [huniv, ← Finset.sum_range_add_sum_Ico _ hp_pos, Finset.sum_range_one] at hfull
  simp only [Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one] at hfull
  exact eq_neg_of_add_eq_zero_right hfull

/-- For $p \ge 1$ and a nonzero $r \in \mathbb{Z}/p\mathbb{Z}$, the sum of $\psi_p(-j r)$ over
$j \in \{1, \dots, p - 1\}$ equals $-1$. -/
theorem sum_Ico_stdAddChar_neg_mul {r : ZMod p} (hr : r ≠ 0) :
    (∑ j ∈ Finset.Ico 1 p, ZMod.stdAddChar (-(j : ZMod p) * r)) = -1 := by
  have hneg : -r ≠ 0 := neg_ne_zero.mpr hr
  rw [← sum_Ico_stdAddChar_mul_of_ne_zero hneg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

/-- For a prime $p$ and $j \in \mathbb{Z}/p\mathbb{Z}$, the sum of $\psi_p(u j)$ over all units
$u \in (\mathbb{Z}/p\mathbb{Z})^\times$ equals $p - 1$ if $j = 0$ and $-1$ if $j \ne 0$. -/
theorem sum_units_stdAddChar_mul [Fact p.Prime] (j : ZMod p) :
    (∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) * j)) =
      if j = 0 then (p : ℂ) - 1 else -1 := by
  have hsum :
      (∑ x : ZMod p, ZMod.stdAddChar (x * j)) =
        ZMod.stdAddChar (0 * j) + ∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) * j) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), add_comm]
    congr 1
    symm
    refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ ↦ (u : ZMod p))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h ↦ Units.ext h)
      (fun x hx ↦ ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [sum_stdAddChar_mul_eq_ite j, zero_mul, AddChar.map_zero_eq_one] at hsum
  split_ifs at hsum ⊢
  · linear_combination -hsum
  · linear_combination -hsum

/-- When $j = 0$, the unit character sum over $(\mathbb{Z}/p\mathbb{Z})^\times$ for prime $p$
evaluates to $p - 1$. -/
theorem sum_units_stdAddChar_mul_of_eq_zero [Fact p.Prime] {j : ZMod p} (hj : j = 0) :
    (∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) * j)) = (p : ℂ) - 1 := by
  rw [sum_units_stdAddChar_mul, ite_eq_left hj]

/-- When $j \ne 0$, the unit character sum over $(\mathbb{Z}/p\mathbb{Z})^\times$ for prime $p$
evaluates to $-1$. -/
theorem sum_units_stdAddChar_mul_of_ne_zero [Fact p.Prime] {j : ZMod p} (hj : j ≠ 0) :
    (∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) * j)) = -1 := by
  rw [sum_units_stdAddChar_mul, ite_eq_right hj]

/-- Finite Fourier expansion over $\{1, \dots, p - 1\}$: for $p \ge 1$, $a \in \{1, \dots, p - 1\}$,
and any $z \in \mathbb{C}$,
$z^a = \frac{1}{p} \sum_{r=1}^{p-1} \sum_{j \in \mathbb{Z}/p\mathbb{Z}} z^r \psi_p(j(a - r))$. -/
theorem pow_eq_one_div_mul_sum_Ico_sum_stdAddChar {a : ℕ} (ha : a ∈ Finset.Ico 1 p) (z : ℂ) :
    z ^ a = (1 / (p : ℂ)) *
      ∑ r ∈ Finset.Ico 1 p, ∑ j : ZMod p,
        z ^ r * ZMod.stdAddChar (j * ((a : ZMod p) - (r : ZMod p))) := by
  rw [Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.Ico 1 p,
      (1 / (p : ℂ)) * (∑ j : ZMod p,
        z ^ r * ZMod.stdAddChar (j * ((a : ZMod p) - (r : ZMod p)))) =
        if r = a then z ^ r else 0 := by
    intro r hr
    rw [← Finset.mul_sum, mul_left_comm, one_div_mul_sum_stdAddChar_mul_sub]
    have ha_lt : a < p := (Finset.mem_Ico.mp ha).2
    have hr_lt : r < p := (Finset.mem_Ico.mp hr).2
    have heq : ((a : ZMod p) = (r : ZMod p)) ↔ r = a := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      have hval := congr_arg ZMod.val h
      rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hr_lt, eq_comm] at hval
    simp [heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Ico 1 p) a, ite_eq_left ha]

end AdditiveCharacterOrthogonality

/-! ### Bridges to `CircleMethod.stdExp` and twisted unit Gauss sums -/

section TwistedUnitGaussSums

/-- Multiplying the argument of `CircleMethod.stdExp` by a natural number $n \in \mathbb{N}$ raises
$e(x)$ to the $n$-th power: $e(n x) = e(x)^n$. -/
theorem stdExp_nat_mul (n : ℕ) (x : ℝ) :
    CircleMethod.stdExp ((n : ℝ) * x) = CircleMethod.stdExp x ^ n :=
  CircleMethod.stdExp_nat_mul n x

/-- For a positive integer $m$ and $a \in \mathbb{Z}$, the standard additive character on
$\mathbb{Z}/m\mathbb{Z}$ satisfies $\psi_m(a \bmod m) = e(a / m)$. -/
theorem stdAddChar_intCast_eq_stdExp {m : ℕ} [NeZero m] (a : ℤ) :
    ZMod.stdAddChar (a : ZMod m) = CircleMethod.stdExp ((a : ℝ) / (m : ℝ)) :=
  (CircleMethod.stdExp_div_eq_stdAddChar a).symm

/-- For a positive integer $m$ and $a \in \mathbb{N}$, the standard additive character on
$\mathbb{Z}/m\mathbb{Z}$ satisfies $\psi_m(a \bmod m) = e(a / m)$. -/
theorem stdAddChar_natCast_eq_stdExp {m : ℕ} [NeZero m] (a : ℕ) :
    ZMod.stdAddChar (a : ZMod m) = CircleMethod.stdExp ((a : ℝ) / (m : ℝ)) := by
  simpa using stdAddChar_intCast_eq_stdExp (m := m) (a : ℤ)

/-- For a positive integer $m$ and $x \in \mathbb{Z}/m\mathbb{Z}$, the standard additive character
agrees with $e(\mathrm{val}(x) / m)$. -/
theorem stdAddChar_eq_stdExp_val {m : ℕ} [NeZero m] (x : ZMod m) :
    ZMod.stdAddChar x = CircleMethod.stdExp ((x.val : ℝ) / (m : ℝ)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact stdAddChar_natCast_eq_stdExp x.val

/-- For $p, q, m \in \mathbb{N}$ with $p \ge 1$ and $j \in \mathbb{Z}/p\mathbb{Z}$, the twisted unit
Gauss sum (incomplete bimodular exponential sum) is defined by
$S_{q,m}(j) := \sum_{r=1}^{p-1} e\!\left(\frac{m r}{q}\right) \psi_p(-j r).$ -/
noncomputable def twistedUnitGaussSum (p q m : ℕ) [NeZero p] (j : ZMod p) : ℂ :=
  ∑ r ∈ Finset.Ico 1 p,
    CircleMethod.stdExp ((m : ℝ) * (r : ℝ) / (q : ℝ)) * ZMod.stdAddChar (-j * (r : ZMod p))

/-- Definitional unfolding for `GaussSum.twistedUnitGaussSum`. -/
theorem twistedUnitGaussSum_def (p q m : ℕ) [NeZero p] (j : ZMod p) :
    twistedUnitGaussSum p q m j =
      ∑ r ∈ Finset.Ico 1 p,
        CircleMethod.stdExp ((m : ℝ) * (r : ℝ) / (q : ℝ)) *
          ZMod.stdAddChar (-j * (r : ZMod p)) :=
  rfl

/-- At $j = 0$, the twisted unit Gauss sum evaluates to the untwisted geometric exponential sum
$S_{q,m}(0) = \sum_{r=1}^{p-1} e(m r / q)$. -/
@[simp, grind =]
theorem twistedUnitGaussSum_zero (p q m : ℕ) [NeZero p] :
    twistedUnitGaussSum p q m 0 =
      ∑ r ∈ Finset.Ico 1 p, CircleMethod.stdExp ((m : ℝ) * (r : ℝ) / (q : ℝ)) := by
  simp [twistedUnitGaussSum]

/-- At $p = 1$, the summation range $\{1, \dots, p - 1\}$ is empty, so `twistedUnitGaussSum`
vanishes identically. -/
@[simp, grind =]
theorem twistedUnitGaussSum_one_left (q m : ℕ) (j : ZMod 1) :
    twistedUnitGaussSum 1 q m j = 0 := by
  simp [twistedUnitGaussSum]

/-- The total nonzero-frequency twisted unit Gauss sum
$T_{q,m} := \sum_{j=1}^{p-1} S_{q,m}(j)$. -/
noncomputable def sumTwistedUnitGaussSum (p q m : ℕ) [NeZero p] : ℂ :=
  ∑ j ∈ Finset.Ico 1 p, twistedUnitGaussSum p q m (j : ZMod p)

/-- Definitional unfolding for `GaussSum.sumTwistedUnitGaussSum`. -/
theorem sumTwistedUnitGaussSum_def (p q m : ℕ) [NeZero p] :
    sumTwistedUnitGaussSum p q m =
      ∑ j ∈ Finset.Ico 1 p, twistedUnitGaussSum p q m (j : ZMod p) :=
  rfl

/-- At $p = 1$, the total nonzero-frequency sum $T_{q,m}$ vanishes. -/
@[simp, grind =]
theorem sumTwistedUnitGaussSum_one_left (q m : ℕ) :
    sumTwistedUnitGaussSum 1 q m = 0 := by
  simp [sumTwistedUnitGaussSum]

/-- Exact evaluation of $T_{q,m}$: for every $p \ge 1$ and $q, m \in \mathbb{N}$,
$T_{q,m} = -S_{q,m}(0)$. -/
theorem sumTwistedUnitGaussSum_eq_neg_twistedUnitGaussSum_zero (p q m : ℕ) [NeZero p] :
    sumTwistedUnitGaussSum p q m = -twistedUnitGaussSum p q m 0 := by
  rw [sumTwistedUnitGaussSum_def, twistedUnitGaussSum_zero]
  simp_rw [twistedUnitGaussSum_def]
  rw [Finset.sum_comm]
  have hterm : ∀ r ∈ Finset.Ico 1 p,
      (∑ x ∈ Finset.Ico 1 p,
        CircleMethod.stdExp ((m : ℝ) * (r : ℝ) / (q : ℝ)) *
          ZMod.stdAddChar (-(x : ZMod p) * (r : ZMod p))) =
        -CircleMethod.stdExp ((m : ℝ) * (r : ℝ) / (q : ℝ)) := by
    intro r hr
    rw [← Finset.mul_sum]
    have hr_ne : (r : ZMod p) ≠ 0 := by
      rcases Finset.mem_Ico.mp hr with ⟨_, hrp⟩
      intro h0
      have hval := congr_arg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hrp, ZMod.val_zero] at hval
      omega
    rw [sum_Ico_stdAddChar_neg_mul hr_ne, mul_neg, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]

/-- The $\ell^1$ norm sum of the twisted unit Gauss sums over nonzero frequencies:
$A_{q,m} := \sum_{j=1}^{p-1} \|S_{q,m}(j)\|$. -/
noncomputable def sumNormTwistedUnitGaussSum (p q m : ℕ) [NeZero p] : ℝ :=
  ∑ j ∈ Finset.Ico 1 p, ‖twistedUnitGaussSum p q m (j : ZMod p)‖

/-- Definitional unfolding for `GaussSum.sumNormTwistedUnitGaussSum`. -/
theorem sumNormTwistedUnitGaussSum_def (p q m : ℕ) [NeZero p] :
    sumNormTwistedUnitGaussSum p q m =
      ∑ j ∈ Finset.Ico 1 p, ‖twistedUnitGaussSum p q m (j : ZMod p)‖ :=
  rfl

/-- At $p = 1$, the $\ell^1$ frequency norm sum $A_{q,m}$ vanishes. -/
@[simp, grind =]
theorem sumNormTwistedUnitGaussSum_one_left (q m : ℕ) :
    sumNormTwistedUnitGaussSum 1 q m = 0 := by
  simp [sumNormTwistedUnitGaussSum]

/-- For all $p, q, m \in \mathbb{N}$ with $p \ge 1$, the $\ell^1$ norm sum $A_{q,m}$ is
nonnegative. -/
theorem sumNormTwistedUnitGaussSum_nonneg (p q m : ℕ) [NeZero p] :
    0 ≤ sumNormTwistedUnitGaussSum p q m :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

end TwistedUnitGaussSums

/-! ### Trigonometric evaluation and pointwise cotangent bound -/

section TrigonometricAndCotangentBounds

private lemma exp_I_mul_add_sub_exp_I_mul_sub (u v : ℝ) :
    Complex.exp (Complex.I * ((u + v : ℝ) : ℂ)) - Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ)) * (2 * Complex.I * (Real.sin v : ℂ)) := by
  have h1 : Complex.I * ((u + v : ℝ) : ℂ) = Complex.I * (u : ℂ) + Complex.I * (v : ℂ) := by
    push_cast; ring
  have h2 : Complex.I * ((u - v : ℝ) : ℂ) = Complex.I * (u : ℂ) + (-Complex.I * (v : ℂ)) := by
    push_cast; ring
  have hexp_sub :
      Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (-Complex.I * (v : ℂ)) =
        2 * Complex.I * (Real.sin v : ℂ) := by
    have hv1 : Complex.I * (v : ℂ) = (v : ℂ) * Complex.I := mul_comm _ _
    have hv2 : -Complex.I * (v : ℂ) = (-(v : ℂ)) * Complex.I := by ring
    rw [hv1, hv2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, hexp_sub]

/-- Closed-form trigonometric identity for the incomplete geometric exponential sum:
for $p \ge 1$ and $\alpha \in \mathbb{R}$ with $\sin(\pi \alpha) \ne 0$,
$\sum_{r=1}^{p-1} e(r \alpha) =
\exp(i p \pi \alpha)\, \frac{\sin((p - 1)\pi \alpha)}{\sin(\pi \alpha)}.$ -/
theorem sum_Ico_stdExp_eq_exp_mul_sin_div_sin {p : ℕ} (hp : 1 ≤ p) {α : ℝ}
    (hsin : Real.sin (Real.pi * α) ≠ 0) :
    (∑ r ∈ Finset.Ico 1 p, CircleMethod.stdExp ((r : ℝ) * α)) =
      Complex.exp (Complex.I * (p : ℂ) * Real.pi * α) *
        ((Real.sin (((p : ℝ) - 1) * Real.pi * α) : ℂ) / (Real.sin (Real.pi * α) : ℂ)) := by
  simp_rw [stdExp_nat_mul]
  have hdenom : CircleMethod.stdExp α - 1 =
      Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin (Real.pi * α) : ℂ)) := by
    have h := exp_I_mul_add_sub_exp_I_mul_sub (Real.pi * α) (Real.pi * α)
    have h1 : Complex.exp (Complex.I * ((Real.pi * α + Real.pi * α : ℝ) : ℂ)) =
        CircleMethod.stdExp α := by
      rw [CircleMethod.stdExp_def]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (Complex.I * ((Real.pi * α - Real.pi * α : ℝ) : ℂ)) = 1 := by
      simp
    rw [h1, h2] at h
    exact h
  have hsin_c : (Real.sin (Real.pi * α) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hexp_ne : Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have htwoI_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hne1 : CircleMethod.stdExp α ≠ 1 := by
    intro heq
    have h0 : CircleMethod.stdExp α - 1 = 0 := sub_eq_zero.mpr heq
    rw [hdenom] at h0
    exact (mul_ne_zero hexp_ne (mul_ne_zero htwoI_ne hsin_c)) h0
  rw [geom_sum_Ico hne1 hp, pow_one]
  have hnum : CircleMethod.stdExp α ^ p - CircleMethod.stdExp α =
      Complex.exp (Complex.I * (p : ℂ) * Real.pi * α) *
        (Real.sin (((p : ℝ) - 1) * Real.pi * α) : ℂ) *
        (Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) * (2 * Complex.I)) := by
    rw [← stdExp_nat_mul]
    have h := exp_I_mul_add_sub_exp_I_mul_sub
      ((p + 1 : ℝ) * Real.pi * α) (((p : ℝ) - 1) * Real.pi * α)
    have h1 : Complex.exp (Complex.I *
        ((((p + 1 : ℝ) * Real.pi * α + ((p : ℝ) - 1) * Real.pi * α : ℝ) : ℂ))) =
        CircleMethod.stdExp ((p : ℝ) * α) := by
      rw [CircleMethod.stdExp_def]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (Complex.I *
        ((((p + 1 : ℝ) * Real.pi * α - ((p : ℝ) - 1) * Real.pi * α : ℝ) : ℂ))) =
        CircleMethod.stdExp α := by
      rw [CircleMethod.stdExp_def]
      congr 1
      push_cast
      ring
    have h3 : Complex.exp (Complex.I * (((p + 1 : ℝ) * Real.pi * α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (p : ℂ) * Real.pi * α) *
          Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2, h3] at h
    linear_combination h
  rw [hnum, hdenom]
  have hcommon : Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) * (2 * Complex.I) ≠ 0 :=
    mul_ne_zero hexp_ne htwoI_ne
  calc
    Complex.exp (Complex.I * (p : ℂ) * Real.pi * α) *
        (Real.sin (((p : ℝ) - 1) * Real.pi * α) : ℂ) *
        (Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) * (2 * Complex.I)) /
      (Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin (Real.pi * α) : ℂ))) =
        (Complex.exp (Complex.I * (p : ℂ) * Real.pi * α) *
          (Real.sin (((p : ℝ) - 1) * Real.pi * α) : ℂ)) *
          (Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) * (2 * Complex.I)) /
        ((Real.sin (Real.pi * α) : ℂ) *
          (Complex.exp (Complex.I * ((Real.pi * α : ℝ) : ℂ)) * (2 * Complex.I))) := by
        congr 1; ring
    _ = (Complex.exp (Complex.I * (p : ℂ) * Real.pi * α) *
          (Real.sin (((p : ℝ) - 1) * Real.pi * α) : ℂ)) /
        (Real.sin (Real.pi * α) : ℂ) :=
        mul_div_mul_right _ _ hcommon
    _ = Complex.exp (Complex.I * (p : ℂ) * Real.pi * α) *
        ((Real.sin (((p : ℝ) - 1) * Real.pi * α) : ℂ) / (Real.sin (Real.pi * α) : ℂ)) :=
        mul_div_assoc _ _ _

/-- For $p \ge 1$ and $q, m, j \in \mathbb{N}$, the twisted unit Gauss sum $S_{q,m}(j)$ can be
written as the geometric exponential sum
$\sum_{r=1}^{p-1} e\bigl(r(\frac{m}{q} - \frac{j}{p})\bigr)$. -/
theorem twistedUnitGaussSum_natCast_eq_sum_Ico_stdExp (p q m j : ℕ) [NeZero p] :
    twistedUnitGaussSum p q m (j : ZMod p) =
      ∑ r ∈ Finset.Ico 1 p,
        CircleMethod.stdExp ((r : ℝ) * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ))) := by
  rw [twistedUnitGaussSum_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcast : -(j : ZMod p) * (r : ZMod p) = ((-((j : ℤ) * (r : ℤ)) : ℤ) : ZMod p) := by
    push_cast
    ring
  rw [hcast, stdAddChar_intCast_eq_stdExp, ← CircleMethod.stdExp_add]
  congr 1
  push_cast
  ring

/-- Trigonometric evaluation of $S_{q,m}(j)$: for $p \ge 1$ and $q, m, j \in \mathbb{N}$ such that
$\sin\bigl(\pi(\frac{m}{q} - \frac{j}{p})\bigr) \ne 0$,
$S_{q,m}(j) = \exp\!\left(i p \pi\left(\frac{m}{q} - \frac{j}{p}\right)\right)
  \frac{\sin((p - 1)\pi(\frac{m}{q} - \frac{j}{p}))}{\sin(\pi(\frac{m}{q} - \frac{j}{p}))}.$ -/
theorem twistedUnitGaussSum_natCast_eq_exp_mul_sin_div_sin {p q m j : ℕ} [NeZero p]
    (hsin : Real.sin (Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ))) ≠ 0) :
    twistedUnitGaussSum p q m (j : ZMod p) =
      Complex.exp (Complex.I * (p : ℂ) * Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ))) *
        ((Real.sin (((p : ℝ) - 1) * Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ))) : ℂ) /
          (Real.sin (Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ))) : ℂ)) := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [twistedUnitGaussSum_natCast_eq_sum_Ico_stdExp,
    sum_Ico_stdExp_eq_exp_mul_sin_div_sin hp hsin]
  push_cast
  rfl

/-- Pointwise cotangent bound for $\|S_{q,m}(j)\|$: for $p \ge 1$, $q \ge 1$, $m, j \in \mathbb{N}$,
and $r = (m (p \bmod q)) \bmod q$ with $\theta = r / q$, whenever
$\sin\bigl(\pi(\frac{m}{q} - \frac{j}{p})\bigr) \ne 0$,
$\|S_{q,m}(j)\| \le |\cos(\pi \theta)| +
\sin(\pi \theta) \left|\frac{\cos(\pi(m/q - j/p))}{\sin(\pi(m/q - j/p))}\right|.$ -/
theorem norm_twistedUnitGaussSum_natCast_le_abs_cos_add_sin_mul_abs_cot {p q m j : ℕ} [NeZero p]
    (hq : 1 ≤ q) (hsin : Real.sin (Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ))) ≠ 0) :
    ‖twistedUnitGaussSum p q m (j : ZMod p)‖ ≤
      |Real.cos (Real.pi * (((m * (p % q)) % q : ℕ) : ℝ) / (q : ℝ))| +
        Real.sin (Real.pi * (((m * (p % q)) % q : ℕ) : ℝ) / (q : ℝ)) *
          |Real.cos (Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ))) /
            Real.sin (Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ)))| := by
  have hq_pos : 0 < q := hq
  let r := (m * (p % q)) % q
  let θ : ℝ := (r : ℝ) / (q : ℝ)
  set α : ℝ := (m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ)
  rw [twistedUnitGaussSum_natCast_eq_exp_mul_sin_div_sin hsin, norm_mul]
  have hnorm_exp :
      ‖Complex.exp (Complex.I * (p : ℂ) * Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ)))‖ =
        1 := by
    have h1 : Complex.I * (p : ℂ) * Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ)) =
        (((p : ℝ) * Real.pi * α : ℝ) : ℂ) * Complex.I := by
      dsimp [α]
      push_cast
      ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  have hnorm_div :
      ‖(Real.sin (((p : ℝ) - 1) * Real.pi * α) : ℂ) / (Real.sin (Real.pi * α) : ℂ)‖ =
        |Real.sin (((p : ℝ) - 1) * Real.pi * α) / Real.sin (Real.pi * α)| := by
    rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_exp, one_mul, hnorm_div]
  have htrig : Real.sin (((p : ℝ) - 1) * Real.pi * α) / Real.sin (Real.pi * α) =
      Real.sin ((p : ℝ) * Real.pi * α) * (Real.cos (Real.pi * α) / Real.sin (Real.pi * α)) -
        Real.cos ((p : ℝ) * Real.pi * α) := by
    have hsub : ((p : ℝ) - 1) * Real.pi * α = (p : ℝ) * Real.pi * α - Real.pi * α := by ring
    rw [hsub, Real.sin_sub, sub_div, mul_div_assoc, mul_div_cancel_right₀ _ hsin]
  rw [htrig]
  have hmod : m * p % q = r := by
    simp [r, Nat.mul_mod]
  have hdiv : m * p = q * (m * p / q) + r := by
    rw [← hmod]
    exact (Nat.div_add_mod (m * p) q).symm
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  set k : ℤ := ((m * p / q : ℕ) : ℤ) - (j : ℤ)
  have hpα : (p : ℝ) * Real.pi * α = Real.pi * θ + (k : ℝ) * Real.pi := by
    dsimp [α, θ, k]
    have hdiv_r : (m : ℝ) * (p : ℝ) = (q : ℝ) * ((m * p / q : ℕ) : ℝ) + (r : ℝ) := by
      exact_mod_cast hdiv
    push_cast
    calc
      (p : ℝ) * Real.pi * ((m : ℝ) / (q : ℝ) - (j : ℝ) / (p : ℝ)) =
          Real.pi * (((m : ℝ) * (p : ℝ)) / (q : ℝ) - (j : ℝ)) := by
          field_simp [hp_ne, hq_ne]
      _ = Real.pi * (((q : ℝ) * ((m * p / q : ℕ) : ℝ) + (r : ℝ)) / (q : ℝ) - (j : ℝ)) := by
          rw [hdiv_r]
      _ = Real.pi * ((r : ℝ) / (q : ℝ)) + (((m * p / q : ℕ) : ℝ) - (j : ℝ)) * Real.pi := by
          field_simp [hq_ne]; ring
  have hsin_eq : |Real.sin ((p : ℝ) * Real.pi * α)| = Real.sin (Real.pi * θ) := by
    rw [hpα, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have h0 : 0 ≤ Real.pi * θ := by
      dsimp [θ]
      positivity
    have hle : Real.pi * θ ≤ Real.pi := by
      dsimp [θ]
      have hr_lt : r < q := Nat.mod_lt _ hq_pos
      have hθ1 : (r : ℝ) / (q : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hr_lt.le)
      nlinarith [Real.pi_pos]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hle)
  have hcos_eq : |Real.cos ((p : ℝ) * Real.pi * α)| = |Real.cos (Real.pi * θ)| := by
    rw [hpα, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hθ_rw : Real.pi * θ = Real.pi * (((m * (p % q)) % q : ℕ) : ℝ) / (q : ℝ) := by
    dsimp [θ, r]
    ring
  calc
    |Real.sin ((p : ℝ) * Real.pi * α) * (Real.cos (Real.pi * α) / Real.sin (Real.pi * α)) -
        Real.cos ((p : ℝ) * Real.pi * α)| ≤
        |Real.sin ((p : ℝ) * Real.pi * α) * (Real.cos (Real.pi * α) / Real.sin (Real.pi * α))| +
          |Real.cos ((p : ℝ) * Real.pi * α)| := abs_sub _ _
    _ = |Real.cos (Real.pi * (((m * (p % q)) % q : ℕ) : ℝ) / (q : ℝ))| +
        Real.sin (Real.pi * (((m * (p % q)) % q : ℕ) : ℝ) / (q : ℝ)) *
          |Real.cos (Real.pi * α) / Real.sin (Real.pi * α)| := by
      rw [abs_mul, hsin_eq, hcos_eq, hθ_rw, add_comm]

end TrigonometricAndCotangentBounds

end GaussSum
