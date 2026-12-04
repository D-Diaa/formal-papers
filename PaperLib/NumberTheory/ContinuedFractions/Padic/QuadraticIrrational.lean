module

public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.NumberTheory.Padics.Hensel

/-!
# Hensel Square-Root Lifting and $p$-adic Quadratic Irrationals

This module develops Hensel square-root lifting in $\mathbb{Z}_p$ and $\mathbb{Q}_p$ for odd
primes $p$, the theory of $p$-adic quadratic irrationals, and their Galois conjugation involution
together with its equivariance under rational affine operations, inversion, continued fraction
steps, and Möbius quadratic equations.

## Main declarations

- `PaperLib.PadicInt.existsUnique_sq_eq_of_norm_sub_sq_lt_one`,
  `PaperLib.PadicInt.existsUnique_sq_eq_of_norm_sub_one_lt_one`,
  `PaperLib.Padic.existsUnique_sq_eq_of_norm_sub_sq_lt_one`,
  `PaperLib.Padic.existsUnique_sq_eq_of_norm_sub_one_lt_one`,
  `PaperLib.Padic.existsUnique_sq_eq_intCast_of_dvd`: Hensel square-root lifting and uniqueness in
  $\mathbb{Z}_p$ and $\mathbb{Q}_p$ for odd primes $p$.
- `PaperLib.Padic.IsQuadraticIrrational`, `PaperLib.Padic.isQuadraticIrrational_def`,
  `PaperLib.Padic.isQuadraticIrrational_iff_monic`,
  `PaperLib.Padic.IsQuadraticIrrational.unique_monic_quad`,
  `PaperLib.Padic.IsQuadraticIrrational.cfStep`,
  `PaperLib.Padic.isQuadraticIrrational_sqrt_of_not_isSquare`,
  `PaperLib.Padic.isQuadraticIrrational_add_mul_sqrt`,
  `PaperLib.Padic.isQuadraticIrrational_int_sqrt_of_not_isSquare`: $p$-adic quadratic irrationals,
  uniqueness of minimal monic quadratic equations over $\mathbb{Q}$, and closure under rational
  operations and continued fraction steps.
- `PaperLib.Padic.quadConj`, `PaperLib.Padic.quadConj_eq_of_quad`,
  `PaperLib.Padic.add_quadConj_eq_of_quad`, `PaperLib.Padic.mul_quadConj_eq_of_quad`,
  `PaperLib.Padic.quad_eq_zero_quadConj`, `PaperLib.Padic.quadConj_ne_self`,
  `PaperLib.Padic.isQuadraticIrrational_quadConj`, `PaperLib.Padic.quadConj_quadConj`,
  `PaperLib.Padic.quadConj_cfStep`, `PaperLib.Padic.quadConj_sqrt_of_not_isSquare`,
  `PaperLib.Padic.quadConj_add_mul_sqrt`, `PaperLib.Padic.mul_quadConj_of_mobius`,
  `PaperLib.Padic.norm_mul_quadConj_of_mobius`: Galois conjugation on $\mathbb{Q}_p$, Vieta
  formulas, involution and equivariance identities, and Möbius norm product formulas.
- `PaperLib.Padic.exists_sqrt_two_isQuadraticIrrational_seven`,
  `PaperLib.Padic.not_isQuadraticIrrational_ratCast`: concrete non-vacuity and non-tautology
  witnesses.
-/

public section

namespace PaperLib.PadicInt

section HenselSqrt

variable {p : ℕ} [hp : Fact p.Prime]

private lemma norm_two_eq_one (hp2 : p ≠ 2) : ‖(2 : ℤ_[p])‖ = 1 := by
  have hndvd : ¬ (p : ℤ) ∣ (2 : ℤ) := fun h ↦
    hp2 (le_antisymm (Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h)) hp.out.two_le)
  have hnotlt : ¬ ‖((2 : ℤ) : ℤ_[p])‖ < 1 := by rwa [PadicInt.norm_intCast_lt_one_iff]
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (by simpa using hnotlt))

/-- **Hensel square-root lifting in $\mathbb{Z}_p$**: for an odd prime $p$ and $u, c \in
\mathbb{Z}_p$ with $\|c\|_p = 1$ and $\|u - c^2\|_p < 1$, there exists a unique $r \in \mathbb{Z}_p$
such that $r^2 = u$ and $\|r - c\|_p < 1$. -/
theorem existsUnique_sq_eq_of_norm_sub_sq_lt_one (hp2 : p ≠ 2) {u c : ℤ_[p]}
    (hc : ‖c‖ = 1) (hu : ‖u - c ^ 2‖ < 1) :
    ∃! r : ℤ_[p], r ^ 2 = u ∧ ‖r - c‖ < 1 := by
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C u
  have hF_eval : ∀ z : ℤ_[p], F.aeval z = z ^ 2 - u := fun z ↦ by simp [F]
  have hF_deriv : ∀ z : ℤ_[p], F.derivative.aeval z = 2 * z := fun z ↦ by
    simp only [F, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      sub_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_mul, map_ofNat, Polynomial.aeval_X]
  have hderiv_norm : ‖F.derivative.aeval c‖ = 1 := by
    rw [hF_deriv, norm_mul, norm_two_eq_one hp2, hc, mul_one]
  have hnorm : ‖F.aeval c‖ < ‖F.derivative.aeval c‖ ^ 2 := by
    rw [hF_eval, hderiv_norm, one_pow, norm_sub_rev]; exact hu
  obtain ⟨r, hr0, hr_lt, -, hr_uniq⟩ := hensels_lemma hnorm
  rw [hF_eval, sub_eq_zero] at hr0
  rw [hderiv_norm] at hr_lt
  exact ⟨r, ⟨hr0, hr_lt⟩, fun r' ⟨hr'0, hr'_lt⟩ ↦
    hr_uniq r' (by rw [hF_eval, hr'0, sub_self]) (by rwa [hderiv_norm])⟩

/-- **Hensel square-root lifting near $1$ in $\mathbb{Z}_p$**: for an odd prime $p$ and
$u \in \mathbb{Z}_p$ with $\|u - 1\|_p < 1$, there exists a unique $r \in \mathbb{Z}_p$ such that
$r^2 = u$ and $\|r - 1\|_p < 1$. -/
theorem existsUnique_sq_eq_of_norm_sub_one_lt_one (hp2 : p ≠ 2) {u : ℤ_[p]} (hu : ‖u - 1‖ < 1) :
    ∃! r : ℤ_[p], r ^ 2 = u ∧ ‖r - 1‖ < 1 := by
  simpa using existsUnique_sq_eq_of_norm_sub_sq_lt_one hp2 (c := 1) norm_one (by simpa using hu)

end HenselSqrt

end PaperLib.PadicInt

namespace PaperLib.Padic

section HenselSqrt

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Hensel square-root lifting in $\mathbb{Q}_p$**: for an odd prime $p$ and $u, c \in
\mathbb{Q}_p$ with $\|c\|_p = 1$ and $\|u - c^2\|_p < 1$, there exists a unique $r \in \mathbb{Q}_p$
such that $r^2 = u$ and $\|r - c\|_p < 1$. -/
theorem existsUnique_sq_eq_of_norm_sub_sq_lt_one (hp2 : p ≠ 2) {u c : ℚ_[p]}
    (hc : ‖c‖ = 1) (hu : ‖u - c ^ 2‖ < 1) :
    ∃! r : ℚ_[p], r ^ 2 = u ∧ ‖r - c‖ < 1 := by
  have hc_le : ‖c‖ ≤ 1 := hc.le
  have hu_le : ‖u‖ ≤ 1 := by
    calc
      ‖u‖ = ‖(u - c ^ 2) + c ^ 2‖ := by ring_nf
      _ ≤ max ‖u - c ^ 2‖ ‖c ^ 2‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le hu.le (by rw [norm_pow, hc, one_pow])
  let u' : ℤ_[p] := Padic.lift u hu_le
  let c' : ℤ_[p] := Padic.lift c hc_le
  have hc' : ‖c'‖ = 1 := by rw [← PadicInt.norm_coe]; exact hc
  have hu' : ‖u' - c' ^ 2‖ < 1 := by rw [← PadicInt.norm_coe]; simpa [u', c'] using hu
  obtain ⟨r', ⟨hr'sq, hr'lt⟩, hr'uniq⟩ :=
    PadicInt.existsUnique_sq_eq_of_norm_sub_sq_lt_one hp2 hc' hu'
  refine ⟨(r' : ℚ_[p]), ⟨?_, ?_⟩, ?_⟩
  · simpa [u'] using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hr'sq
  · rw [← PadicInt.norm_coe] at hr'lt; simpa [c'] using hr'lt
  · rintro r ⟨hrsq, hrlt⟩
    have hr_le : ‖r‖ ≤ 1 := by
      calc
        ‖r‖ = ‖(r - c) + c‖ := by ring_nf
        _ ≤ max ‖r - c‖ ‖c‖ := Padic.nonarchimedean _ _
        _ ≤ 1 := max_le hrlt.le hc_le
    let r₁ : ℤ_[p] := Padic.lift r hr_le
    have hr₁_eq : r₁ = r' := hr'uniq r₁
      ⟨PadicInt.ext (by simpa [r₁, u'] using hrsq),
        by rw [← PadicInt.norm_coe]; simpa [r₁, c'] using hrlt⟩
    simpa [r₁] using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hr₁_eq

/-- **Hensel square-root lifting near $1$ in $\mathbb{Q}_p$**: for an odd prime $p$ and
$u \in \mathbb{Q}_p$ with $\|u - 1\|_p < 1$, there exists a unique $r \in \mathbb{Q}_p$ such that
$r^2 = u$ and $\|r - 1\|_p < 1$. -/
theorem existsUnique_sq_eq_of_norm_sub_one_lt_one (hp2 : p ≠ 2) {u : ℚ_[p]}
    (hu : ‖u - 1‖ < 1) :
    ∃! r : ℚ_[p], r ^ 2 = u ∧ ‖r - 1‖ < 1 := by
  simpa using existsUnique_sq_eq_of_norm_sub_sq_lt_one hp2 (c := 1) norm_one (by simpa using hu)

/-- **Integer square-root lifting in $\mathbb{Q}_p$**: for an odd prime $p$ and integers $d, c$
with $p \nmid c$ and $p \mid (d - c^2)$, there exists a unique $r \in \mathbb{Q}_p$ such that
$r^2 = d$ and $\|r - c\|_p < 1$. -/
theorem existsUnique_sq_eq_intCast_of_dvd (hp2 : p ≠ 2) {d c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) (hd : (p : ℤ) ∣ d - c ^ 2) :
    ∃! r : ℚ_[p], r ^ 2 = (d : ℚ_[p]) ∧ ‖r - (c : ℚ_[p])‖ < 1 := by
  have hc_norm : ‖(c : ℚ_[p])‖ = 1 :=
    le_antisymm (Padic.norm_int_le_one c)
      (not_lt.mp (by rwa [Padic.norm_intCast_lt_one_iff]))
  have hd_norm : ‖(d : ℚ_[p]) - (c : ℚ_[p]) ^ 2‖ < 1 := by
    have hcast : (d : ℚ_[p]) - (c : ℚ_[p]) ^ 2 = ((d - c ^ 2 : ℤ) : ℚ_[p]) := by push_cast; rfl
    rw [hcast]
    exact (Padic.norm_intCast_lt_one_iff (p := p) (k := d - c ^ 2)).mpr hd
  exact existsUnique_sq_eq_of_norm_sub_sq_lt_one hp2 hc_norm hd_norm

end HenselSqrt

section QuadraticIrrational

/-- A $p$-adic number $x \in \mathbb{Q}_p$ is a *quadratic irrational* if $x \notin \mathbb{Q}$ and
$x$ is a root of a nonzero quadratic polynomial $a X^2 + b X + c \in \mathbb{Q}[X]$ with
$a \ne 0$. -/
def IsQuadraticIrrational (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : Prop :=
  (∀ q : ℚ, x ≠ (q : ℚ_[p])) ∧
    ∃ a b c : ℚ, a ≠ 0 ∧ (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0

variable {p : ℕ} [Fact p.Prime]

/-- Definitional unfolding of `PaperLib.Padic.IsQuadraticIrrational`. -/
theorem isQuadraticIrrational_def {x : ℚ_[p]} :
    IsQuadraticIrrational p x ↔
      (∀ q : ℚ, x ≠ (q : ℚ_[p])) ∧
        ∃ a b c : ℚ, a ≠ 0 ∧ (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0 :=
  Iff.rfl

private lemma monic_quad_of_quad {x : ℚ_[p]} {a b c : ℚ} (ha : a ≠ 0)
    (h : (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0) :
    x ^ 2 + ((b / a : ℚ) : ℚ_[p]) * x + ((c / a : ℚ) : ℚ_[p]) = 0 := by
  have ha' : (a : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr ha
  push_cast
  apply mul_left_cancel₀ ha'
  have hmul : (a : ℚ_[p]) * (x ^ 2 + (b : ℚ_[p]) / (a : ℚ_[p]) * x +
      (c : ℚ_[p]) / (a : ℚ_[p])) =
      (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) := by
    field_simp [ha']
  rw [hmul, h, mul_zero]

/-- A $p$-adic number is a quadratic irrational if and only if it is irrational and satisfies a
monic quadratic equation over $\mathbb{Q}$. -/
theorem isQuadraticIrrational_iff_monic {x : ℚ_[p]} :
    IsQuadraticIrrational p x ↔
      (∀ q : ℚ, x ≠ (q : ℚ_[p])) ∧
        ∃ b c : ℚ, x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0 := by
  rw [isQuadraticIrrational_def]
  constructor
  · rintro ⟨hirr, a, b, c, ha, hq⟩
    exact ⟨hirr, b / a, c / a, monic_quad_of_quad ha hq⟩
  · rintro ⟨hirr, b, c, hq⟩
    exact ⟨hirr, 1, b, c, one_ne_zero, by simpa using hq⟩

/-- No rational number in $\mathbb{Q}_p$ is a quadratic irrational. -/
@[simp]
theorem not_isQuadraticIrrational_ratCast (q : ℚ) : ¬ IsQuadraticIrrational p (q : ℚ_[p]) :=
  fun hx ↦ (isQuadraticIrrational_def.mp hx).1 q rfl

/-- A $p$-adic quadratic irrational is not equal to any rational number. -/
theorem IsQuadraticIrrational.ne_ratCast {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) (q : ℚ) :
    x ≠ (q : ℚ_[p]) :=
  (isQuadraticIrrational_def.mp hx).1 q

/-- A $p$-adic quadratic irrational is nonzero. -/
theorem IsQuadraticIrrational.ne_zero {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) : x ≠ 0 := by
  simpa using hx.ne_ratCast 0

private lemma const_ne_zero_of_monic_quad {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {b c : ℚ} (hq : x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0) : c ≠ 0 := by
  intro hc
  rw [hc, Rat.cast_zero, add_zero] at hq
  rcases mul_eq_zero.mp (show x * (x + (b : ℚ_[p])) = 0 by linear_combination hq) with rfl | hxb
  · exact hx.ne_zero rfl
  · exact hx.ne_ratCast (-b) (by push_cast; linear_combination hxb)

private lemma inv_quad_of_monic_quad {x : ℚ_[p]} (hx0 : x ≠ 0) {b c : ℚ}
    (hq : x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0) :
    (c : ℚ_[p]) * (x⁻¹) ^ 2 + (b : ℚ_[p]) * x⁻¹ + ((1 : ℚ) : ℚ_[p]) = 0 := by
  have hmul : (c : ℚ_[p]) * (x⁻¹) ^ 2 + (b : ℚ_[p]) * x⁻¹ + ((1 : ℚ) : ℚ_[p]) =
      (x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p])) * (x⁻¹) ^ 2 := by
    push_cast; field_simp [hx0]; ring
  rw [hmul, hq, zero_mul]

/-- The monic quadratic equation over $\mathbb{Q}$ satisfied by a $p$-adic quadratic irrational is
unique. -/
theorem IsQuadraticIrrational.unique_monic_quad {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {b₁ c₁ b₂ c₂ : ℚ}
    (h₁ : x ^ 2 + (b₁ : ℚ_[p]) * x + (c₁ : ℚ_[p]) = 0)
    (h₂ : x ^ 2 + (b₂ : ℚ_[p]) * x + (c₂ : ℚ_[p]) = 0) :
    b₁ = b₂ ∧ c₁ = c₂ := by
  have hsub : ((b₁ - b₂ : ℚ) : ℚ_[p]) * x + ((c₁ - c₂ : ℚ) : ℚ_[p]) = 0 := by
    push_cast; linear_combination h₁ - h₂
  have hb : b₁ = b₂ := by
    by_contra hne
    have hne' : ((b₁ - b₂ : ℚ) : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    apply hx.ne_ratCast (-((c₁ - c₂) / (b₁ - b₂)))
    apply mul_left_cancel₀ hne'
    rw [Rat.cast_neg, Rat.cast_div, mul_neg, mul_div_cancel₀ _ hne']
    linear_combination hsub
  refine ⟨hb, ?_⟩
  rw [hb, sub_self, Rat.cast_zero, zero_mul, zero_add] at hsub
  exact sub_eq_zero.mp (Rat.cast_eq_zero.mp hsub)

/-- Translating a $p$-adic quadratic irrational by a rational preserves quadratic irrationality. -/
theorem IsQuadraticIrrational.add_ratCast {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) (q : ℚ) :
    IsQuadraticIrrational p (x + (q : ℚ_[p])) := by
  rw [isQuadraticIrrational_iff_monic] at hx ⊢
  rcases hx with ⟨hirr, b, c, hq⟩
  refine ⟨fun r hr ↦ hirr (r - q) ?_, b - 2 * q, q ^ 2 - b * q + c, ?_⟩
  · push_cast; linear_combination hr
  · push_cast; linear_combination hq

/-- Subtracting a rational from a $p$-adic quadratic irrational preserves quadratic
irrationality. -/
theorem IsQuadraticIrrational.sub_ratCast {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) (q : ℚ) :
    IsQuadraticIrrational p (x - (q : ℚ_[p])) := by
  rw [sub_eq_add_neg, ← Rat.cast_neg]
  exact hx.add_ratCast (-q)

@[simp]
theorem isQuadraticIrrational_add_ratCast_iff {x : ℚ_[p]} (q : ℚ) :
    IsQuadraticIrrational p (x + (q : ℚ_[p])) ↔ IsQuadraticIrrational p x :=
  ⟨fun h ↦ by simpa using h.sub_ratCast q, fun h ↦ h.add_ratCast q⟩

@[simp]
theorem isQuadraticIrrational_sub_ratCast_iff {x : ℚ_[p]} (q : ℚ) :
    IsQuadraticIrrational p (x - (q : ℚ_[p])) ↔ IsQuadraticIrrational p x :=
  ⟨fun h ↦ by simpa using h.add_ratCast q, fun h ↦ h.sub_ratCast q⟩

/-- Scaling a $p$-adic quadratic irrational by a nonzero rational preserves quadratic
irrationality. -/
theorem IsQuadraticIrrational.ratCast_mul {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {r : ℚ} (hr : r ≠ 0) :
    IsQuadraticIrrational p ((r : ℚ_[p]) * x) := by
  rw [isQuadraticIrrational_iff_monic] at hx ⊢
  rcases hx with ⟨hirr, b, c, hq⟩
  have hr' : (r : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hr
  refine ⟨fun q hqr ↦ hirr (q / r) ?_, r * b, r ^ 2 * c, ?_⟩
  · push_cast; apply mul_left_cancel₀ hr'; rw [hqr, mul_div_cancel₀ _ hr']
  · push_cast; linear_combination (r : ℚ_[p]) ^ 2 * hq

/-- Negating a $p$-adic quadratic irrational preserves quadratic irrationality. -/
theorem IsQuadraticIrrational.neg {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) :
    IsQuadraticIrrational p (-x) := by
  simpa using hx.ratCast_mul (r := -1) (by norm_num)

@[simp]
theorem isQuadraticIrrational_neg_iff {x : ℚ_[p]} :
    IsQuadraticIrrational p (-x) ↔ IsQuadraticIrrational p x :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- The multiplicative inverse of a $p$-adic quadratic irrational is a quadratic irrational. -/
theorem IsQuadraticIrrational.inv {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) :
    IsQuadraticIrrational p x⁻¹ := by
  obtain ⟨b, c, hq⟩ := (isQuadraticIrrational_iff_monic.mp hx).2
  rw [isQuadraticIrrational_def]
  exact ⟨fun q hqinv ↦ hx.ne_ratCast q⁻¹ (by rw [Rat.cast_inv, ← hqinv, inv_inv]),
    c, b, 1, const_ne_zero_of_monic_quad hx hq, inv_quad_of_monic_quad hx.ne_zero hq⟩

@[simp]
theorem isQuadraticIrrational_inv_iff {x : ℚ_[p]} :
    IsQuadraticIrrational p x⁻¹ ↔ IsQuadraticIrrational p x :=
  ⟨fun h ↦ by simpa using h.inv, fun h ↦ h.inv⟩

/-- A continued fraction step $x \mapsto (x - q)^{-1}$ with $q \in \mathbb{Q}$ preserves quadratic
irrationality. -/
theorem IsQuadraticIrrational.cfStep {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) (q : ℚ) :
    IsQuadraticIrrational p (x - (q : ℚ_[p]))⁻¹ :=
  (hx.sub_ratCast q).inv

/-- Any $p$-adic square root of a non-square rational number is a quadratic irrational. -/
theorem isQuadraticIrrational_sqrt_of_not_isSquare {D : ℚ} (hD : ¬ IsSquare D)
    {δ : ℚ_[p]} (hδ : δ ^ 2 = (D : ℚ_[p])) :
    IsQuadraticIrrational p δ := by
  rw [isQuadraticIrrational_iff_monic]
  refine ⟨fun q hq ↦ hD ⟨q, ?_⟩, 0, -D, ?_⟩
  · apply Rat.cast_injective (α := ℚ_[p])
    push_cast
    rw [← sq, ← hq, hδ]
  · push_cast; linear_combination hδ

/-- For a non-square rational $D$, a $p$-adic square root $\delta$ of $D$, and rationals $a, r$
with $r \ne 0$, the element $a + r \delta \in \mathbb{Q}_p$ is a quadratic irrational. -/
theorem isQuadraticIrrational_add_mul_sqrt {D : ℚ} (hD : ¬ IsSquare D)
    {δ : ℚ_[p]} (hδ : δ ^ 2 = (D : ℚ_[p])) (a : ℚ) {r : ℚ} (hr : r ≠ 0) :
    IsQuadraticIrrational p ((a : ℚ_[p]) + (r : ℚ_[p]) * δ) := by
  rw [add_comm]
  exact ((isQuadraticIrrational_sqrt_of_not_isSquare hD hδ).ratCast_mul hr).add_ratCast a

/-- Any $p$-adic square root of a non-square integer is a quadratic irrational. -/
theorem isQuadraticIrrational_int_sqrt_of_not_isSquare {D : ℤ} (hD : ¬ IsSquare D)
    {δ : ℚ_[p]} (hδ : δ ^ 2 = (D : ℚ_[p])) :
    IsQuadraticIrrational p δ :=
  isQuadraticIrrational_sqrt_of_not_isSquare (by rwa [Rat.isSquare_intCast_iff]) (by simpa using hδ)

end QuadraticIrrational

section QuadConj

/-- The Galois conjugate $\overline{x}$ of $x \in \mathbb{Q}_p$: if $x$ is a quadratic irrational
satisfying the unique monic quadratic $x^2 + B x + C = 0$ over $\mathbb{Q}$, then
$\overline{x} = -B - x$; otherwise $\overline{x} = x$. -/
noncomputable def quadConj (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] := by
  classical
  exact if hx : IsQuadraticIrrational p x then
    -(((isQuadraticIrrational_iff_monic.mp hx).2.choose : ℚ) : ℚ_[p]) - x
  else x

variable {p : ℕ} [Fact p.Prime]

/-- On non-quadratic-irrational $p$-adic numbers, `quadConj` acts as the identity. -/
theorem quadConj_of_not_isQuadraticIrrational {x : ℚ_[p]} (hx : ¬ IsQuadraticIrrational p x) :
    quadConj p x = x := by
  classical
  simp [quadConj, hx]

/-- Galois conjugation fixes every rational number. -/
@[simp]
theorem quadConj_ratCast (q : ℚ) : quadConj p (q : ℚ_[p]) = (q : ℚ_[p]) :=
  quadConj_of_not_isQuadraticIrrational (not_isQuadraticIrrational_ratCast q)

/-- Galois conjugation fixes $0$. -/
@[simp]
theorem quadConj_zero : quadConj p (0 : ℚ_[p]) = 0 := by simpa using quadConj_ratCast (p := p) 0

/-- Galois conjugation fixes $1$. -/
@[simp]
theorem quadConj_one : quadConj p (1 : ℚ_[p]) = 1 := by simpa using quadConj_ratCast (p := p) 1

private lemma quadConj_eq_of_monic_quad {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {b c : ℚ} (h : x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0) :
    quadConj p x = -(b : ℚ_[p]) - x := by
  classical
  obtain ⟨C, hBC⟩ := (isQuadraticIrrational_iff_monic.mp hx).2.choose_spec
  have hB : (isQuadraticIrrational_iff_monic.mp hx).2.choose = b := (hx.unique_monic_quad hBC h).1
  simp only [quadConj, hx, ↓reduceDIte, hB]

/-- Explicit formula for the Galois conjugate from any nonzero quadratic equation over $\mathbb{Q}$:
if $a x^2 + b x + c = 0$ with $a \ne 0$, then $\overline{x} = -(b/a) - x$. -/
theorem quadConj_eq_of_quad {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {a b c : ℚ} (ha : a ≠ 0)
    (h : (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0) :
    quadConj p x = -((b / a : ℚ) : ℚ_[p]) - x :=
  quadConj_eq_of_monic_quad hx (monic_quad_of_quad ha h)

/-- **Vieta trace formula**: if a $p$-adic quadratic irrational $x$ satisfies
$a x^2 + b x + c = 0$ with $a \ne 0$, then $x + \overline{x} = -b / a$. -/
theorem add_quadConj_eq_of_quad {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {a b c : ℚ} (ha : a ≠ 0)
    (h : (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0) :
    x + quadConj p x = -((b / a : ℚ) : ℚ_[p]) := by
  rw [quadConj_eq_of_quad hx ha h]; ring

/-- **Vieta norm formula**: if a $p$-adic quadratic irrational $x$ satisfies
$a x^2 + b x + c = 0$ with $a \ne 0$, then $x \overline{x} = c / a$. -/
theorem mul_quadConj_eq_of_quad {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {a b c : ℚ} (ha : a ≠ 0)
    (h : (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0) :
    x * quadConj p x = ((c / a : ℚ) : ℚ_[p]) := by
  rw [quadConj_eq_of_quad hx ha h]
  have ha' : (a : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr ha
  push_cast
  apply mul_left_cancel₀ ha'
  have h1 : (a : ℚ_[p]) * (x * (-((b : ℚ_[p]) / (a : ℚ_[p])) - x)) =
      -((a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x) := by
    field_simp [ha']; ring
  rw [h1, mul_div_cancel₀ _ ha']
  linear_combination -h

/-- The Galois conjugate $\overline{x}$ satisfies the same quadratic equation over $\mathbb{Q}$ as
$x$. -/
theorem quad_eq_zero_quadConj {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {a b c : ℚ} (ha : a ≠ 0)
    (h : (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) = 0) :
    (a : ℚ_[p]) * (quadConj p x) ^ 2 + (b : ℚ_[p]) * quadConj p x + (c : ℚ_[p]) = 0 := by
  rw [quadConj_eq_of_quad hx ha h]
  have ha' : (a : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr ha
  push_cast
  have hid : (a : ℚ_[p]) * (-((b : ℚ_[p]) / (a : ℚ_[p])) - x) ^ 2 +
      (b : ℚ_[p]) * (-((b : ℚ_[p]) / (a : ℚ_[p])) - x) + (c : ℚ_[p]) =
      (a : ℚ_[p]) * x ^ 2 + (b : ℚ_[p]) * x + (c : ℚ_[p]) := by
    field_simp [ha']; ring
  rw [hid, h]

/-- A $p$-adic quadratic irrational is distinct from its Galois conjugate. -/
theorem quadConj_ne_self {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) :
    quadConj p x ≠ x := by
  obtain ⟨b, c, hq⟩ := (isQuadraticIrrational_iff_monic.mp hx).2
  rw [quadConj_eq_of_monic_quad hx hq]
  intro heq
  apply hx.ne_ratCast (-b / 2)
  push_cast
  have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h2
  rw [mul_div_cancel₀ _ h2]
  linear_combination -heq

/-- The Galois conjugate of a $p$-adic quadratic irrational is again a quadratic irrational. -/
theorem isQuadraticIrrational_quadConj {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) :
    IsQuadraticIrrational p (quadConj p x) := by
  obtain ⟨b, c, hq⟩ := (isQuadraticIrrational_iff_monic.mp hx).2
  have hconj_eq : quadConj p x = -(b : ℚ_[p]) - x := quadConj_eq_of_monic_quad hx hq
  have hconj_quad := quad_eq_zero_quadConj hx one_ne_zero (by simpa using hq)
  rw [isQuadraticIrrational_iff_monic]
  refine ⟨fun q hq' ↦ hx.ne_ratCast (-b - q) ?_, b, c, by simpa using hconj_quad⟩
  push_cast; linear_combination -hq' + hconj_eq

/-- The Galois conjugate of a $p$-adic quadratic irrational is nonzero. -/
theorem quadConj_ne_zero {x : ℚ_[p]} (hx : IsQuadraticIrrational p x) :
    quadConj p x ≠ 0 :=
  (isQuadraticIrrational_quadConj hx).ne_zero

/-- Galois conjugation is an involution on $\mathbb{Q}_p$. -/
@[simp]
theorem quadConj_quadConj (x : ℚ_[p]) : quadConj p (quadConj p x) = x := by
  by_cases hx : IsQuadraticIrrational p x
  · obtain ⟨b, c, hq⟩ := (isQuadraticIrrational_iff_monic.mp hx).2
    have hq' : (quadConj p x) ^ 2 + (b : ℚ_[p]) * quadConj p x + (c : ℚ_[p]) = 0 := by
      simpa using quad_eq_zero_quadConj hx one_ne_zero (by simpa using hq)
    rw [quadConj_eq_of_monic_quad (isQuadraticIrrational_quadConj hx) hq',
      quadConj_eq_of_monic_quad hx hq]
    ring
  · rw [quadConj_of_not_isQuadraticIrrational hx, quadConj_of_not_isQuadraticIrrational hx]

@[simp]
theorem isQuadraticIrrational_quadConj_iff {x : ℚ_[p]} :
    IsQuadraticIrrational p (quadConj p x) ↔ IsQuadraticIrrational p x :=
  ⟨fun h ↦ by simpa [quadConj_quadConj] using isQuadraticIrrational_quadConj h,
    isQuadraticIrrational_quadConj⟩

/-- Galois conjugation commutes with adding a rational on the right. -/
@[simp]
theorem quadConj_add_ratCast (x : ℚ_[p]) (q : ℚ) :
    quadConj p (x + (q : ℚ_[p])) = quadConj p x + (q : ℚ_[p]) := by
  by_cases hx : IsQuadraticIrrational p x
  · obtain ⟨b, c, hq⟩ := (isQuadraticIrrational_iff_monic.mp hx).2
    have hshift : (x + (q : ℚ_[p])) ^ 2 + ((b - 2 * q : ℚ) : ℚ_[p]) * (x + (q : ℚ_[p])) +
        ((q ^ 2 - b * q + c : ℚ) : ℚ_[p]) = 0 := by
      push_cast; linear_combination hq
    rw [quadConj_eq_of_monic_quad (hx.add_ratCast q) hshift, quadConj_eq_of_monic_quad hx hq]
    push_cast; ring
  · have hx' : ¬ IsQuadraticIrrational p (x + (q : ℚ_[p])) := by simpa using hx
    rw [quadConj_of_not_isQuadraticIrrational hx', quadConj_of_not_isQuadraticIrrational hx]

/-- Galois conjugation commutes with subtracting a rational. -/
@[simp]
theorem quadConj_sub_ratCast (x : ℚ_[p]) (q : ℚ) :
    quadConj p (x - (q : ℚ_[p])) = quadConj p x - (q : ℚ_[p]) := by
  rw [sub_eq_add_neg, ← Rat.cast_neg, quadConj_add_ratCast, Rat.cast_neg, ← sub_eq_add_neg]

/-- Galois conjugation commutes with adding a rational on the left. -/
@[simp]
theorem quadConj_ratCast_add (q : ℚ) (x : ℚ_[p]) :
    quadConj p ((q : ℚ_[p]) + x) = (q : ℚ_[p]) + quadConj p x := by
  rw [add_comm, quadConj_add_ratCast, add_comm]

/-- Galois conjugation commutes with negation. -/
@[simp]
theorem quadConj_neg (x : ℚ_[p]) : quadConj p (-x) = -quadConj p x := by
  by_cases hx : IsQuadraticIrrational p x
  · obtain ⟨b, c, hq⟩ := (isQuadraticIrrational_iff_monic.mp hx).2
    have hneg : (-x) ^ 2 + ((-b : ℚ) : ℚ_[p]) * (-x) + (c : ℚ_[p]) = 0 := by
      push_cast; linear_combination hq
    rw [quadConj_eq_of_monic_quad hx.neg hneg, quadConj_eq_of_monic_quad hx hq]
    push_cast; ring
  · have hx' : ¬ IsQuadraticIrrational p (-x) := by simpa using hx
    rw [quadConj_of_not_isQuadraticIrrational hx', quadConj_of_not_isQuadraticIrrational hx]

/-- Galois conjugation commutes with left multiplication by a rational. -/
@[simp]
theorem quadConj_ratCast_mul (r : ℚ) (x : ℚ_[p]) :
    quadConj p ((r : ℚ_[p]) * x) = (r : ℚ_[p]) * quadConj p x := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hx : IsQuadraticIrrational p x
  · obtain ⟨b, c, hq⟩ := (isQuadraticIrrational_iff_monic.mp hx).2
    have hmul : ((r : ℚ_[p]) * x) ^ 2 + ((r * b : ℚ) : ℚ_[p]) * ((r : ℚ_[p]) * x) +
        ((r ^ 2 * c : ℚ) : ℚ_[p]) = 0 := by
      push_cast; linear_combination (r : ℚ_[p]) ^ 2 * hq
    rw [quadConj_eq_of_monic_quad (hx.ratCast_mul hr) hmul, quadConj_eq_of_monic_quad hx hq]
    push_cast; ring
  · have hx' : ¬ IsQuadraticIrrational p ((r : ℚ_[p]) * x) := fun hrx ↦ by
      have h := hrx.ratCast_mul (r := r⁻¹) (inv_ne_zero hr)
      have hr' : (r : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hr
      have hcancel : ((r⁻¹ : ℚ) : ℚ_[p]) * ((r : ℚ_[p]) * x) = x := by
        rw [Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]
      exact hx (hcancel ▸ h)
    rw [quadConj_of_not_isQuadraticIrrational hx', quadConj_of_not_isQuadraticIrrational hx]

/-- Galois conjugation commutes with division by a rational. -/
@[simp]
theorem quadConj_div_ratCast (x : ℚ_[p]) (r : ℚ) :
    quadConj p (x / (r : ℚ_[p])) = quadConj p x / (r : ℚ_[p]) := by
  rw [div_eq_inv_mul, ← Rat.cast_inv, quadConj_ratCast_mul, Rat.cast_inv, ← div_eq_inv_mul]

/-- Galois conjugation commutes with multiplicative inversion. -/
@[simp]
theorem quadConj_inv (x : ℚ_[p]) : quadConj p x⁻¹ = (quadConj p x)⁻¹ := by
  by_cases hx : IsQuadraticIrrational p x
  · obtain ⟨b, c, hq⟩ := (isQuadraticIrrational_iff_monic.mp hx).2
    have hx0 : x ≠ 0 := hx.ne_zero
    have hxc0 : quadConj p x ≠ 0 := quadConj_ne_zero hx
    have hc0 : c ≠ 0 := const_ne_zero_of_monic_quad hx hq
    have hc' : (c : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hc0
    have hsum : x + quadConj p x = -(b : ℚ_[p]) := by
      simpa using add_quadConj_eq_of_quad hx one_ne_zero (by simpa using hq)
    have hprod : x * quadConj p x = (c : ℚ_[p]) := by
      simpa using mul_quadConj_eq_of_quad hx one_ne_zero (by simpa using hq)
    rw [quadConj_eq_of_quad hx.inv hc0 (inv_quad_of_monic_quad hx0 hq)]
    push_cast
    apply mul_left_cancel₀ hxc0
    rw [mul_inv_cancel₀ hxc0]
    apply mul_left_cancel₀ hx0
    have hmul : x * (quadConj p x * (-((b : ℚ_[p]) / (c : ℚ_[p])) - x⁻¹)) =
        (x * quadConj p x) * -((b : ℚ_[p]) / (c : ℚ_[p])) - quadConj p x := by
      field_simp [hx0]
    rw [hmul, hprod, mul_one, mul_neg, mul_div_cancel₀ _ hc']
    linear_combination -hsum
  · have hx' : ¬ IsQuadraticIrrational p x⁻¹ := by simpa using hx
    rw [quadConj_of_not_isQuadraticIrrational hx', quadConj_of_not_isQuadraticIrrational hx]

/-- Galois conjugation commutes with continued fraction steps $x \mapsto (x - q)^{-1}$ for all
$x \in \mathbb{Q}_p$ and $q \in \mathbb{Q}$. -/
theorem quadConj_cfStep (x : ℚ_[p]) (q : ℚ) :
    quadConj p (x - (q : ℚ_[p]))⁻¹ = (quadConj p x - (q : ℚ_[p]))⁻¹ := by
  rw [quadConj_inv, quadConj_sub_ratCast]

/-- The Galois conjugate of a $p$-adic square root of a non-square rational number is its
negative. -/
theorem quadConj_sqrt_of_not_isSquare {D : ℚ} (hD : ¬ IsSquare D)
    {δ : ℚ_[p]} (hδ : δ ^ 2 = (D : ℚ_[p])) :
    quadConj p δ = -δ := by
  have hqi := isQuadraticIrrational_sqrt_of_not_isSquare hD hδ
  have hmonic : δ ^ 2 + ((0 : ℚ) : ℚ_[p]) * δ + ((-D : ℚ) : ℚ_[p]) = 0 := by
    push_cast; linear_combination hδ
  simpa using quadConj_eq_of_monic_quad hqi hmonic

/-- The Galois conjugate of a $p$-adic square root of a non-square integer is its negative. -/
theorem quadConj_int_sqrt_of_not_isSquare {D : ℤ} (hD : ¬ IsSquare D)
    {δ : ℚ_[p]} (hδ : δ ^ 2 = (D : ℚ_[p])) :
    quadConj p δ = -δ :=
  quadConj_sqrt_of_not_isSquare (by rwa [Rat.isSquare_intCast_iff]) (by simpa using hδ)

/-- For a non-square rational $D$, a $p$-adic square root $\delta$ of $D$, and rationals $a, r$,
the Galois conjugate of $a + r \delta$ is $a - r \delta$. -/
theorem quadConj_add_mul_sqrt {D : ℚ} (hD : ¬ IsSquare D)
    {δ : ℚ_[p]} (hδ : δ ^ 2 = (D : ℚ_[p])) (a r : ℚ) :
    quadConj p ((a : ℚ_[p]) + (r : ℚ_[p]) * δ) = (a : ℚ_[p]) - (r : ℚ_[p]) * δ := by
  rw [quadConj_ratCast_add, quadConj_ratCast_mul, quadConj_sqrt_of_not_isSquare hD hδ]
  ring

/-- **Möbius Vieta product formula**: if a $p$-adic quadratic irrational $x$ satisfies the Möbius
fixed-point equation $C x^2 + (D - A) x - B = 0$ over $\mathbb{Q}$ with $C \ne 0$, then
$x \overline{x} = -B / C$. -/
theorem mul_quadConj_of_mobius {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {A B C D : ℚ} (hC : C ≠ 0)
    (h : (C : ℚ_[p]) * x ^ 2 + ((D - A : ℚ) : ℚ_[p]) * x - (B : ℚ_[p]) = 0) :
    x * quadConj p x = -((B / C : ℚ) : ℚ_[p]) := by
  have hquad : (C : ℚ_[p]) * x ^ 2 + ((D - A : ℚ) : ℚ_[p]) * x + ((-B : ℚ) : ℚ_[p]) = 0 := by
    simpa [sub_eq_add_neg] using h
  simpa [neg_div] using mul_quadConj_eq_of_quad hx hC hquad

/-- **Möbius Vieta norm product formula**: if a $p$-adic quadratic irrational $x$ satisfies the
Möbius fixed-point equation $C x^2 + (D - A) x - B = 0$ over $\mathbb{Q}$ with $C \ne 0$, then
$\|x\|_p \|\overline{x}\|_p = \|B\|_p / \|C\|_p$. -/
theorem norm_mul_quadConj_of_mobius {x : ℚ_[p]} (hx : IsQuadraticIrrational p x)
    {A B C D : ℚ} (hC : C ≠ 0)
    (h : (C : ℚ_[p]) * x ^ 2 + ((D - A : ℚ) : ℚ_[p]) * x - (B : ℚ_[p]) = 0) :
    ‖x‖ * ‖quadConj p x‖ = ‖(B : ℚ_[p])‖ / ‖(C : ℚ_[p])‖ := by
  rw [← norm_mul, mul_quadConj_of_mobius hx hC h, norm_neg, Rat.cast_div, norm_div]

end QuadConj

section Witness

/-- Concrete non-vacuity witness on $\mathbb{Q}_7$: since $3^2 \equiv 2 \pmod{7}$ and $2$ is not a
square in $\mathbb{Z}$, Hensel lifting yields $\delta \in \mathbb{Q}_7$ with $\delta^2 = 2$, which
is a $7$-adic quadratic irrational satisfying $\overline{\delta} = -\delta$. -/
theorem exists_sqrt_two_isQuadraticIrrational_seven :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ δ : ℚ_[7], δ ^ 2 = 2 ∧ IsQuadraticIrrational 7 δ ∧ quadConj 7 δ = -δ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨δ, ⟨hδ_sq, -⟩, -⟩ :=
    existsUnique_sq_eq_intCast_of_dvd (p := 7) (by decide)
      (c := 3) (d := 2) (by decide) (by decide)
  have h2 : ¬ IsSquare (2 : ℤ) := by
    rintro ⟨k, hk⟩
    have hle : k ≤ 1 := by nlinarith
    have hge : -1 ≤ k := by nlinarith
    rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl <;> norm_num at hk
  refine ⟨δ, by simpa using hδ_sq,
    isQuadraticIrrational_int_sqrt_of_not_isSquare h2 hδ_sq,
    quadConj_int_sqrt_of_not_isSquare h2 hδ_sq⟩

end Witness

end PaperLib.Padic
