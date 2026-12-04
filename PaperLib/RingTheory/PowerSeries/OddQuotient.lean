module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Even--Odd Decomposition and the Odd Quotient of Formal Power Series

This module develops the degree-parity predicates `PowerSeries.IsEven` and `PowerSeries.IsOdd`,
the canonical parity projections `PowerSeries.evenPart` and `PowerSeries.oddPart`, and the formal
odd quotient `PowerSeries.oddQuot f := f.oddPart * Ring.inverse f.evenPart` on univariate formal
power series `R⟦X⟧`.

Defining parity by coefficient vanishing in odd or even degrees avoids characteristic-`2`
degeneracy (`X = -X`), gives a direct-sum decomposition `f = f.evenPart + f.oddPart` over any
semiring `R`, yields exact multiplicative parity formulas `(f * g).evenPart` and `(f * g).oddPart`,
and over commutative rings gives the tangent-addition law
`(f * g).oddQuot = (f.oddQuot + g.oddQuot) * Ring.inverse (1 + f.oddQuot * g.oddQuot)` together
with its `< 3 * r` linearization theorem for finite products.

## Main declarations

* `PowerSeries.IsEven`, `PowerSeries.IsOdd`, `PowerSeries.isEven_iff`, `PowerSeries.isOdd_iff`,
  `PowerSeries.evenPart`, `PowerSeries.oddPart`, `PowerSeries.evenPart_def`,
  `PowerSeries.oddPart_def`, `PowerSeries.coeff_evenPart`, `PowerSeries.coeff_oddPart`,
  `PowerSeries.constantCoeff_evenPart`, `PowerSeries.constantCoeff_oddPart`.
* `PowerSeries.evenPart_add_oddPart`, `PowerSeries.eq_zero_of_isEven_of_isOdd`,
  `PowerSeries.isEven_and_isOdd_iff`, `PowerSeries.evenPart_mul`, `PowerSeries.oddPart_mul`,
  `PowerSeries.evenPart_mul_of_isEven`, `PowerSeries.oddPart_mul_of_isEven`,
  `PowerSeries.evenPart_mul_of_isEven_left`, `PowerSeries.oddPart_mul_of_isEven_left`.
* `PowerSeries.isUnit_evenPart_iff`, `PowerSeries.IsEven.ring_inverse`, `PowerSeries.oddQuot`,
  `PowerSeries.oddQuot_def`, `PowerSeries.isOdd_oddQuot`, `PowerSeries.constantCoeff_oddQuot`,
  `PowerSeries.oddQuot_eq_zero_of_isEven`, `PowerSeries.evenPart_mul_oddQuot`,
  `PowerSeries.oddQuot_mul_even`, `PowerSeries.even_mul_oddQuot`,
  `PowerSeries.isUnit_one_add_oddQuot_mul`, `PowerSeries.mul_oddQuot_add_eq`,
  `PowerSeries.oddQuot_mul`.
* `PowerSeries.coeff_oddQuot_eq_zero_of_lt`, `PowerSeries.coeff_oddQuot_mul_eq_add_of_lt`,
  `PowerSeries.coeff_oddQuot_prod_eq_sum`.
-/

@[expose] public section

namespace PowerSeries

section SemiringParity

variable {R : Type*} [Semiring R]

/-- A formal power series `f : R⟦X⟧` over a semiring `R` is even if every odd-degree coefficient
vanishes. -/
def IsEven (f : R⟦X⟧) : Prop :=
  ∀ n : ℕ, Odd n → coeff n f = 0

/-- A formal power series `f : R⟦X⟧` over a semiring `R` is odd if every even-degree coefficient
vanishes. -/
def IsOdd (f : R⟦X⟧) : Prop :=
  ∀ n : ℕ, Even n → coeff n f = 0

/-- Characterization of `PowerSeries.IsEven`: `f` is even iff all odd-degree coefficients vanish. -/
@[simp, grind =]
theorem isEven_iff {f : R⟦X⟧} : f.IsEven ↔ ∀ n : ℕ, Odd n → coeff n f = 0 := Iff.rfl

/-- Characterization of `PowerSeries.IsOdd`: `f` is odd iff all even-degree coefficients vanish. -/
@[simp, grind =]
theorem isOdd_iff {f : R⟦X⟧} : f.IsOdd ↔ ∀ n : ℕ, Even n → coeff n f = 0 := Iff.rfl

/-- The even part of `f : R⟦X⟧`, retaining coefficients in even degrees and zeroing odd degrees. -/
noncomputable def evenPart (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then coeff n f else 0

/-- Definitional expansion of `PowerSeries.evenPart`. -/
theorem evenPart_def (f : R⟦X⟧) :
    f.evenPart = PowerSeries.mk fun n ↦ if Even n then coeff n f else 0 := rfl

/-- The odd part of `f : R⟦X⟧`, retaining coefficients in odd degrees and zeroing even degrees. -/
noncomputable def oddPart (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Odd n then coeff n f else 0

/-- Definitional expansion of `PowerSeries.oddPart`. -/
theorem oddPart_def (f : R⟦X⟧) :
    f.oddPart = PowerSeries.mk fun n ↦ if Odd n then coeff n f else 0 := rfl

/-- The `n`-th coefficient of `f.evenPart` equals `coeff n f` if `Even n` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_evenPart (f : R⟦X⟧) (n : ℕ) :
    coeff n f.evenPart = if Even n then coeff n f else 0 :=
  coeff_mk n _

/-- The `n`-th coefficient of `f.oddPart` equals `coeff n f` if `Odd n` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_oddPart (f : R⟦X⟧) (n : ℕ) :
    coeff n f.oddPart = if Odd n then coeff n f else 0 :=
  coeff_mk n _

/-- The constant coefficient of `f.evenPart` equals `constantCoeff f`. -/
@[simp, grind =]
theorem constantCoeff_evenPart (f : R⟦X⟧) : constantCoeff f.evenPart = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_evenPart]
  simp [Even.zero]

/-- The constant coefficient of `f.oddPart` is `0`. -/
@[simp, grind =]
theorem constantCoeff_oddPart (f : R⟦X⟧) : constantCoeff f.oddPart = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_oddPart, ite_eq_right]
  exact fun h ↦ absurd h Nat.not_odd_zero

/-- The constant coefficient of an odd power series over any semiring vanishes. -/
theorem IsOdd.constantCoeff_eq_zero {f : R⟦X⟧} (hf : f.IsOdd) : constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact hf 0 Even.zero

/-- The even part `f.evenPart` of any formal power series is even. -/
theorem isEven_evenPart (f : R⟦X⟧) : f.evenPart.IsEven := fun _ hn ↦ by
  rw [coeff_evenPart, ite_eq_right]; exact fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn)

/-- The odd part `f.oddPart` of any formal power series is odd. -/
theorem isOdd_oddPart (f : R⟦X⟧) : f.oddPart.IsOdd := fun _ hn ↦ by
  rw [coeff_oddPart, ite_eq_right]; exact fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hn)

/-- Every formal power series decomposes as `f.evenPart + f.oddPart = f`. -/
theorem evenPart_add_oddPart (f : R⟦X⟧) : f.evenPart + f.oddPart = f := by
  ext n
  rw [map_add, coeff_evenPart, coeff_oddPart]
  rcases Nat.even_or_odd n with hn | hn
  · simp [hn, Nat.not_odd_iff_even.mpr hn]
  · simp [hn, Nat.not_even_iff_odd.mpr hn]

/-- A formal power series that is both even and odd is zero. -/
theorem eq_zero_of_isEven_of_isOdd {f : R⟦X⟧} (he : f.IsEven) (ho : f.IsOdd) : f = 0 := by
  ext n
  rw [map_zero]
  exact (Nat.even_or_odd n).elim (ho n) (he n)

/-- The zero power series `0 : R⟦X⟧` is even. -/
theorem IsEven.zero : (0 : R⟦X⟧).IsEven := fun n _ ↦ by simp

/-- The zero power series `0 : R⟦X⟧` is odd. -/
theorem IsOdd.zero : (0 : R⟦X⟧).IsOdd := fun n _ ↦ by simp

/-- A formal power series is both even and odd iff it equals zero. -/
theorem isEven_and_isOdd_iff {f : R⟦X⟧} : f.IsEven ∧ f.IsOdd ↔ f = 0 :=
  ⟨fun ⟨he, ho⟩ ↦ eq_zero_of_isEven_of_isOdd he ho, fun h ↦ h ▸ ⟨IsEven.zero, IsOdd.zero⟩⟩

/-- Every constant formal power series `C r` is even. -/
theorem isEven_C (r : R) : (C r).IsEven := fun n hn ↦ by
  rw [coeff_C, ite_eq_right]; rintro rfl; exact Nat.not_odd_zero hn

/-- The identity series `1 : R⟦X⟧` is even. -/
theorem isEven_one : (1 : R⟦X⟧).IsEven := by
  simpa only [map_one] using isEven_C (1 : R)

/-- The indeterminate `X : R⟦X⟧` is odd. -/
theorem isOdd_X : (X : R⟦X⟧).IsOdd := fun n hn ↦ by
  rw [coeff_X, ite_eq_right]; rintro rfl; exact Nat.not_even_iff_odd.mpr odd_one hn

/-- An even power `X ^ n` is an even formal power series. -/
theorem IsEven.X_pow_of_even {n : ℕ} (hn : Even n) : ((X : R⟦X⟧) ^ n).IsEven := fun k hk ↦ by
  rw [coeff_X_pow, ite_eq_right]; rintro rfl; exact Nat.not_even_iff_odd.mpr hk hn

/-- An odd power `X ^ n` is an odd formal power series. -/
theorem IsOdd.X_pow_of_odd {n : ℕ} (hn : Odd n) : ((X : R⟦X⟧) ^ n).IsOdd := fun k hk ↦ by
  rw [coeff_X_pow, ite_eq_right]; rintro rfl; exact Nat.not_odd_iff_even.mpr hk hn

/-- Every even power `X ^ (2 * n)` is an even formal power series. -/
theorem isEven_X_pow (n : ℕ) : ((X : R⟦X⟧) ^ (2 * n)).IsEven :=
  IsEven.X_pow_of_even (even_two_mul n)

/-- The sum of two even formal power series is even. -/
theorem IsEven.add {f g : R⟦X⟧} (hf : f.IsEven) (hg : g.IsEven) : (f + g).IsEven := fun n hn ↦ by
  rw [map_add, hf n hn, hg n hn, add_zero]

/-- The sum of two odd formal power series is odd. -/
theorem IsOdd.add {f g : R⟦X⟧} (hf : f.IsOdd) (hg : g.IsOdd) : (f + g).IsOdd := fun n hn ↦ by
  rw [map_add, hf n hn, hg n hn, add_zero]

/-- Even formal power series are closed under scalar multiplication. -/
theorem IsEven.smul {M : Type*} [Semiring M] [Module M R] {f : R⟦X⟧} (hf : f.IsEven) (c : M) :
    (c • f).IsEven := fun n hn ↦ by
  rw [coeff_smul, hf n hn, smul_zero]

/-- Odd formal power series are closed under scalar multiplication. -/
theorem IsOdd.smul {M : Type*} [Semiring M] [Module M R] {f : R⟦X⟧} (hf : f.IsOdd) (c : M) :
    (c • f).IsOdd := fun n hn ↦ by
  rw [coeff_smul, hf n hn, smul_zero]

/-- Any finite sum of even formal power series is even. -/
theorem IsEven.sum {ι : Type*} (s : Finset ι) {f : ι → R⟦X⟧} (hf : ∀ i ∈ s, (f i).IsEven) :
    (∑ i ∈ s, f i).IsEven := fun n hn ↦ by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi n hn

/-- Any finite sum of odd formal power series is odd. -/
theorem IsOdd.sum {ι : Type*} (s : Finset ι) {f : ι → R⟦X⟧} (hf : ∀ i ∈ s, (f i).IsOdd) :
    (∑ i ∈ s, f i).IsOdd := fun n hn ↦ by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi n hn

private lemma coeff_mul_eq_zero_of_or {f g : R⟦X⟧} {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → coeff i f = 0 ∨ coeff j g = 0) : coeff k (f * g) = 0 := by
  rw [coeff_mul]
  exact Finset.sum_eq_zero fun ij hij ↦ (h ij.1 ij.2 (Finset.mem_antidiagonal.mp hij)).elim
    (fun hi ↦ by rw [hi, zero_mul]) (fun hj ↦ by rw [hj, mul_zero])

/-- The product of two even formal power series is even. -/
theorem IsEven.mul {f g : R⟦X⟧} (hf : f.IsEven) (hg : g.IsEven) : (f * g).IsEven := fun _ hk ↦
  coeff_mul_eq_zero_of_or fun i j hij ↦ (Nat.even_or_odd i).elim
    (fun hi ↦ Or.inr (hg j (Nat.not_even_iff_odd.mp fun hj ↦
      Nat.not_even_iff_odd.mpr (hij ▸ hk) (hi.add hj))))
    (fun hi ↦ Or.inl (hf i hi))

/-- The product of two odd formal power series is even. -/
theorem IsOdd.mul {f g : R⟦X⟧} (hf : f.IsOdd) (hg : g.IsOdd) : (f * g).IsEven := fun _ hk ↦
  coeff_mul_eq_zero_of_or fun i j hij ↦ (Nat.even_or_odd i).elim
    (fun hi ↦ Or.inl (hf i hi))
    (fun hi ↦ Or.inr (hg j (Nat.not_odd_iff_even.mp fun hj ↦
      Nat.not_even_iff_odd.mpr (hij ▸ hk) (hi.add_odd hj))))

/-- The product of an even formal power series and an odd formal power series is odd. -/
theorem IsEven.mul_isOdd {f g : R⟦X⟧} (hf : f.IsEven) (hg : g.IsOdd) : (f * g).IsOdd := fun _ hk ↦
  coeff_mul_eq_zero_of_or fun i j hij ↦ (Nat.even_or_odd i).elim
    (fun hi ↦ Or.inr (hg j ((Nat.even_add.mp (hij ▸ hk)).mp hi)))
    (fun hi ↦ Or.inl (hf i hi))

/-- The product of an odd formal power series and an even formal power series is odd. -/
theorem IsOdd.mul_isEven {f g : R⟦X⟧} (hf : f.IsOdd) (hg : g.IsEven) : (f * g).IsOdd := fun _ hk ↦
  coeff_mul_eq_zero_of_or fun i j hij ↦ (Nat.even_or_odd i).elim
    (fun hi ↦ Or.inl (hf i hi))
    (fun hi ↦ Or.inr (hg j (Nat.not_even_iff_odd.mp fun hj ↦
      Nat.not_even_iff_odd.mpr hi ((Nat.even_add.mp (hij ▸ hk)).mpr hj))))

/-- Every natural power `f ^ n` of an even formal power series is even. -/
theorem IsEven.pow {f : R⟦X⟧} (hf : f.IsEven) (n : ℕ) : (f ^ n).IsEven := by
  induction n with
  | zero => exact pow_zero f ▸ isEven_one
  | succ m ih => exact pow_succ f m ▸ ih.mul hf

/-- Multiplying an even power series on the left by `X ^ (2 * n)` remains even. -/
theorem IsEven.X_pow_mul {f : R⟦X⟧} (hf : f.IsEven) (n : ℕ) : (X ^ (2 * n) * f).IsEven :=
  (isEven_X_pow n).mul hf

/-- Multiplying an odd power series on the left by `X ^ (2 * n)` remains odd. -/
theorem IsOdd.X_pow_mul {f : R⟦X⟧} (hf : f.IsOdd) (n : ℕ) : (X ^ (2 * n) * f).IsOdd :=
  (isEven_X_pow n).mul_isOdd hf

/-- Taking the even part is additive: `(f + g).evenPart = f.evenPart + g.evenPart`. -/
@[simp]
theorem evenPart_add (f g : R⟦X⟧) : (f + g).evenPart = f.evenPart + g.evenPart := by
  ext n; simp only [coeff_evenPart, map_add]; split_ifs <;> simp

/-- Taking the odd part is additive: `(f + g).oddPart = f.oddPart + g.oddPart`. -/
@[simp]
theorem oddPart_add (f g : R⟦X⟧) : (f + g).oddPart = f.oddPart + g.oddPart := by
  ext n; simp only [coeff_oddPart, map_add]; split_ifs <;> simp

/-- Taking the even part commutes with scalar multiplication. -/
@[simp]
theorem evenPart_smul {M : Type*} [Semiring M] [Module M R] (c : M) (f : R⟦X⟧) :
    (c • f).evenPart = c • f.evenPart := by
  ext n; simp only [coeff_evenPart, coeff_smul]; split_ifs <;> simp

/-- Taking the odd part commutes with scalar multiplication. -/
@[simp]
theorem oddPart_smul {M : Type*} [Semiring M] [Module M R] (c : M) (f : R⟦X⟧) :
    (c • f).oddPart = c • f.oddPart := by
  ext n; simp only [coeff_oddPart, coeff_smul]; split_ifs <;> simp

/-- An even formal power series equals its own even part. -/
theorem IsEven.evenPart_eq {f : R⟦X⟧} (hf : f.IsEven) : f.evenPart = f := by
  ext n
  rw [coeff_evenPart]
  split_ifs with hn
  · rfl
  · exact (hf n (Nat.not_even_iff_odd.mp hn)).symm

/-- The odd part of an even formal power series is zero. -/
theorem IsEven.oddPart_eq_zero {f : R⟦X⟧} (hf : f.IsEven) : f.oddPart = 0 := by
  ext n
  rw [coeff_oddPart, map_zero]
  split_ifs with hn
  · exact hf n hn
  · rfl

/-- An odd formal power series equals its own odd part. -/
theorem IsOdd.oddPart_eq {f : R⟦X⟧} (hf : f.IsOdd) : f.oddPart = f := by
  ext n
  rw [coeff_oddPart]
  split_ifs with hn
  · rfl
  · exact (hf n (Nat.not_odd_iff_even.mp hn)).symm

/-- The even part of an odd formal power series is zero. -/
theorem IsOdd.evenPart_eq_zero {f : R⟦X⟧} (hf : f.IsOdd) : f.evenPart = 0 := by
  ext n
  rw [coeff_evenPart, map_zero]
  split_ifs with hn
  · exact hf n hn
  · rfl

/-- A formal power series is even iff `f.oddPart = 0`. -/
theorem isEven_iff_oddPart_eq_zero {f : R⟦X⟧} : f.IsEven ↔ f.oddPart = 0 :=
  ⟨IsEven.oddPart_eq_zero, fun h ↦
    (by simpa [h] using evenPart_add_oddPart f : f.evenPart = f) ▸ isEven_evenPart f⟩

/-- A formal power series is odd iff `f.evenPart = 0`. -/
theorem isOdd_iff_evenPart_eq_zero {f : R⟦X⟧} : f.IsOdd ↔ f.evenPart = 0 :=
  ⟨IsOdd.evenPart_eq_zero, fun h ↦
    (by simpa [h] using evenPart_add_oddPart f : f.oddPart = f) ▸ isOdd_oddPart f⟩

@[simp]
theorem evenPart_zero : (0 : R⟦X⟧).evenPart = 0 := IsEven.zero.evenPart_eq

@[simp]
theorem oddPart_zero : (0 : R⟦X⟧).oddPart = 0 := IsOdd.zero.oddPart_eq

@[simp]
theorem evenPart_C (r : R) : (C r).evenPart = C r := (isEven_C r).evenPart_eq

@[simp]
theorem oddPart_C (r : R) : (C r).oddPart = 0 := (isEven_C r).oddPart_eq_zero

@[simp]
theorem evenPart_one : (1 : R⟦X⟧).evenPart = 1 := isEven_one.evenPart_eq

@[simp]
theorem oddPart_one : (1 : R⟦X⟧).oddPart = 0 := isEven_one.oddPart_eq_zero

@[simp]
theorem evenPart_X : (X : R⟦X⟧).evenPart = 0 := isOdd_X.evenPart_eq_zero

@[simp]
theorem oddPart_X : (X : R⟦X⟧).oddPart = X := isOdd_X.oddPart_eq

/-- Idempotence of `evenPart`: `f.evenPart.evenPart = f.evenPart`. -/
@[simp]
theorem evenPart_evenPart (f : R⟦X⟧) : f.evenPart.evenPart = f.evenPart :=
  (isEven_evenPart f).evenPart_eq

/-- Idempotence of `oddPart`: `f.oddPart.oddPart = f.oddPart`. -/
@[simp]
theorem oddPart_oddPart (f : R⟦X⟧) : f.oddPart.oddPart = f.oddPart :=
  (isOdd_oddPart f).oddPart_eq

/-- Orthogonality of parity projections: `f.oddPart.evenPart = 0`. -/
@[simp]
theorem evenPart_oddPart (f : R⟦X⟧) : f.oddPart.evenPart = 0 :=
  (isOdd_oddPart f).evenPart_eq_zero

/-- Orthogonality of parity projections: `f.evenPart.oddPart = 0`. -/
@[simp]
theorem oddPart_evenPart (f : R⟦X⟧) : f.evenPart.oddPart = 0 :=
  (isEven_evenPart f).oddPart_eq_zero

/-- Uniqueness of the even component in an even-plus-odd decomposition. -/
theorem eq_evenPart_of_isEven_of_isOdd_add_eq {f e o : R⟦X⟧}
    (he : e.IsEven) (ho : o.IsOdd) (h : e + o = f) : e = f.evenPart := by
  rw [← h, evenPart_add, he.evenPart_eq, ho.evenPart_eq_zero, add_zero]

/-- Uniqueness of the odd component in an even-plus-odd decomposition. -/
theorem eq_oddPart_of_isEven_of_isOdd_add_eq {f e o : R⟦X⟧}
    (he : e.IsEven) (ho : o.IsOdd) (h : e + o = f) : o = f.oddPart := by
  rw [← h, oddPart_add, he.oddPart_eq_zero, ho.oddPart_eq, zero_add]

/-- Product even-part identity over any semiring `R`:
`(f * g).evenPart = f.evenPart * g.evenPart + f.oddPart * g.oddPart`. -/
theorem evenPart_mul (f g : R⟦X⟧) :
    (f * g).evenPart = f.evenPart * g.evenPart + f.oddPart * g.oddPart := by
  refine (eq_evenPart_of_isEven_of_isOdd_add_eq
    (((isEven_evenPart f).mul (isEven_evenPart g)).add
      ((isOdd_oddPart f).mul (isOdd_oddPart g)))
    (((isEven_evenPart f).mul_isOdd (isOdd_oddPart g)).add
      ((isOdd_oddPart f).mul_isEven (isEven_evenPart g))) ?_).symm
  calc
    (f.evenPart * g.evenPart + f.oddPart * g.oddPart) +
        (f.evenPart * g.oddPart + f.oddPart * g.evenPart)
        = (f.evenPart + f.oddPart) * (g.evenPart + g.oddPart) := by
          simp only [add_mul, mul_add]; abel
    _ = f * g := by rw [evenPart_add_oddPart, evenPart_add_oddPart]

/-- Product odd-part identity over any semiring `R`:
`(f * g).oddPart = f.evenPart * g.oddPart + f.oddPart * g.evenPart`. -/
theorem oddPart_mul (f g : R⟦X⟧) :
    (f * g).oddPart = f.evenPart * g.oddPart + f.oddPart * g.evenPart := by
  refine (eq_oddPart_of_isEven_of_isOdd_add_eq
    (((isEven_evenPart f).mul (isEven_evenPart g)).add
      ((isOdd_oddPart f).mul (isOdd_oddPart g)))
    (((isEven_evenPart f).mul_isOdd (isOdd_oddPart g)).add
      ((isOdd_oddPart f).mul_isEven (isEven_evenPart g))) ?_).symm
  calc
    (f.evenPart * g.evenPart + f.oddPart * g.oddPart) +
        (f.evenPart * g.oddPart + f.oddPart * g.evenPart)
        = (f.evenPart + f.oddPart) * (g.evenPart + g.oddPart) := by
          simp only [add_mul, mul_add]; abel
    _ = f * g := by rw [evenPart_add_oddPart, evenPart_add_oddPart]

/-- Multiplying on the right by an even power series commutes with `evenPart`. -/
theorem evenPart_mul_of_isEven {f e : R⟦X⟧} (he : e.IsEven) :
    (f * e).evenPart = f.evenPart * e := by
  rw [evenPart_mul, he.evenPart_eq, he.oddPart_eq_zero, mul_zero, add_zero]

/-- Multiplying on the right by an even power series commutes with `oddPart`. -/
theorem oddPart_mul_of_isEven {f e : R⟦X⟧} (he : e.IsEven) :
    (f * e).oddPart = f.oddPart * e := by
  rw [oddPart_mul, he.evenPart_eq, he.oddPart_eq_zero, mul_zero, zero_add]

/-- Multiplying on the left by an even power series commutes with `evenPart`. -/
theorem evenPart_mul_of_isEven_left {e f : R⟦X⟧} (he : e.IsEven) :
    (e * f).evenPart = e * f.evenPart := by
  rw [evenPart_mul, he.evenPart_eq, he.oddPart_eq_zero, zero_mul, add_zero]

/-- Multiplying on the left by an even power series commutes with `oddPart`. -/
theorem oddPart_mul_of_isEven_left {e f : R⟦X⟧} (he : e.IsEven) :
    (e * f).oddPart = e * f.oddPart := by
  rw [oddPart_mul, he.evenPart_eq, he.oddPart_eq_zero, zero_mul, add_zero]

/-- Multiplying on the left by `X ^ (2 * n)` commutes with `evenPart`. -/
theorem evenPart_X_pow_mul (n : ℕ) (f : R⟦X⟧) :
    (X ^ (2 * n) * f).evenPart = X ^ (2 * n) * f.evenPart :=
  evenPart_mul_of_isEven_left (isEven_X_pow n)

/-- Multiplying on the left by `X ^ (2 * n)` commutes with `oddPart`. -/
theorem oddPart_X_pow_mul (n : ℕ) (f : R⟦X⟧) :
    (X ^ (2 * n) * f).oddPart = X ^ (2 * n) * f.oddPart :=
  oddPart_mul_of_isEven_left (isEven_X_pow n)

/-- Vanishing of low-degree coefficients of `oddPart` is preserved under products. -/
theorem coeff_oddPart_mul_eq_zero_of_lt {f g : R⟦X⟧} {r : ℕ}
    (hf : ∀ k < r, coeff k f.oddPart = 0) (hg : ∀ k < r, coeff k g.oddPart = 0) :
    ∀ k < r, coeff k (f * g).oddPart = 0 := by
  rw [← nat_le_order_iff] at hf hg ⊢
  rw [oddPart_mul]
  refine le_trans (le_min ?_ ?_) (min_order_le_order_add _ _)
  · exact hg.trans (le_add_self.trans (le_order_mul _ _))
  · exact hf.trans (le_self_add.trans (le_order_mul _ _))

end SemiringParity

section CommSemiringParts

variable {R : Type*} [CommSemiring R]

/-- Vanishing of low-degree coefficients of `oddPart` is preserved under finite products. -/
theorem coeff_oddPart_prod_eq_zero_of_lt {ι : Type*} (s : Finset ι) (F : ι → R⟦X⟧) (r : ℕ)
    (h : ∀ i ∈ s, ∀ k < r, coeff k (F i).oddPart = 0) :
    ∀ k < r, coeff k (∏ i ∈ s, F i).oddPart = 0 := by
  induction s using Finset.cons_induction with
  | empty => intro k _; simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact coeff_oddPart_mul_eq_zero_of_lt
      (h a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

end CommSemiringParts

section RingParityAndOddQuot

variable {R : Type*} [Ring R]

/-- Negation preserves even formal power series over any ring. -/
theorem IsEven.neg {f : R⟦X⟧} (hf : f.IsEven) : (-f).IsEven := fun n hn ↦ by
  rw [map_neg, hf n hn, neg_zero]

/-- Negation preserves odd formal power series over any ring. -/
theorem IsOdd.neg {f : R⟦X⟧} (hf : f.IsOdd) : (-f).IsOdd := fun n hn ↦ by
  rw [map_neg, hf n hn, neg_zero]

/-- Taking the even part commutes with negation over any ring. -/
@[simp]
theorem evenPart_neg (f : R⟦X⟧) : (-f).evenPart = -f.evenPart := by
  ext n; simp only [coeff_evenPart, map_neg]; split_ifs <;> simp

/-- Taking the odd part commutes with negation over any ring. -/
@[simp]
theorem oddPart_neg (f : R⟦X⟧) : (-f).oddPart = -f.oddPart := by
  ext n; simp only [coeff_oddPart, map_neg]; split_ifs <;> simp

/-- Taking the even part commutes with subtraction over any ring. -/
@[simp]
theorem evenPart_sub (f g : R⟦X⟧) : (f - g).evenPart = f.evenPart - g.evenPart := by
  rw [sub_eq_add_neg, evenPart_add, evenPart_neg, ← sub_eq_add_neg]

/-- Taking the odd part commutes with subtraction over any ring. -/
@[simp]
theorem oddPart_sub (f g : R⟦X⟧) : (f - g).oddPart = f.oddPart - g.oddPart := by
  rw [sub_eq_add_neg, oddPart_add, oddPart_neg, ← sub_eq_add_neg]

/-- A formal power series has an invertible even part iff it is itself invertible. -/
@[simp]
theorem isUnit_evenPart_iff (f : R⟦X⟧) : IsUnit f.evenPart ↔ IsUnit f := by
  rw [isUnit_iff_constantCoeff, constantCoeff_evenPart, ← isUnit_iff_constantCoeff]

/-- The totalized ring inverse `Ring.inverse e` of an even formal power series is even. -/
theorem IsEven.ring_inverse {e : R⟦X⟧} (he : e.IsEven) : (Ring.inverse e).IsEven := by
  by_cases hu : IsUnit e
  · have hmul : e * (Ring.inverse e).oddPart = 0 := by
      have h1 : (e * Ring.inverse e).oddPart = 0 := by
        rw [Ring.mul_inverse_cancel e hu, oddPart_one]
      rwa [oddPart_mul_of_isEven_left he] at h1
    have hodd : (Ring.inverse e).oddPart = 0 := by
      calc
        (Ring.inverse e).oddPart
            = (Ring.inverse e * e) * (Ring.inverse e).oddPart := by
              rw [Ring.inverse_mul_cancel e hu, one_mul]
        _ = Ring.inverse e * (e * (Ring.inverse e).oddPart) := mul_assoc _ _ _
        _ = 0 := by rw [hmul, mul_zero]
    exact isEven_iff_oddPart_eq_zero.mpr hodd
  · rw [Ring.inverse_non_unit e hu]
    exact IsEven.zero

/-- The formal odd quotient `f.oddPart * Ring.inverse f.evenPart` of `f : R⟦X⟧`. When
`constantCoeff f` is a unit, this equals `f_odd / f_even`. -/
noncomputable def oddQuot (f : R⟦X⟧) : R⟦X⟧ :=
  f.oddPart * Ring.inverse f.evenPart

/-- Definitional expansion of `PowerSeries.oddQuot`. -/
theorem oddQuot_def (f : R⟦X⟧) : f.oddQuot = f.oddPart * Ring.inverse f.evenPart := rfl

/-- The formal odd quotient of any power series over a ring is odd. -/
theorem isOdd_oddQuot (f : R⟦X⟧) : f.oddQuot.IsOdd :=
  (isOdd_oddPart f).mul_isEven (isEven_evenPart f).ring_inverse

/-- The constant coefficient of `f.oddQuot` is `0`. -/
@[simp, grind =]
theorem constantCoeff_oddQuot (f : R⟦X⟧) : constantCoeff f.oddQuot = 0 :=
  (isOdd_oddQuot f).constantCoeff_eq_zero

/-- An even formal power series has zero odd quotient. -/
theorem oddQuot_eq_zero_of_isEven {f : R⟦X⟧} (he : f.IsEven) : f.oddQuot = 0 := by
  rw [oddQuot_def, he.oddPart_eq_zero, zero_mul]

@[simp]
theorem oddQuot_zero : (0 : R⟦X⟧).oddQuot = 0 :=
  oddQuot_eq_zero_of_isEven IsEven.zero

@[simp]
theorem oddQuot_one : (1 : R⟦X⟧).oddQuot = 0 :=
  oddQuot_eq_zero_of_isEven isEven_one

@[simp]
theorem oddQuot_C (r : R) : (C r).oddQuot = 0 :=
  oddQuot_eq_zero_of_isEven (isEven_C r)

/-- Right-clearing the even denominator: `f.oddQuot * f.evenPart = f.oddPart` whenever
`constantCoeff f` is a unit. -/
theorem oddQuot_mul_evenPart {f : R⟦X⟧} (hf : IsUnit (constantCoeff f)) :
    f.oddQuot * f.evenPart = f.oddPart := by
  have heu : IsUnit f.evenPart := (isUnit_evenPart_iff f).mpr (isUnit_iff_constantCoeff.mpr hf)
  rw [oddQuot_def, mul_assoc, Ring.inverse_mul_cancel _ heu, mul_one]

/-- Right-multiplying by an invertible even series leaves `oddQuot` unchanged. -/
theorem oddQuot_mul_even {f e : R⟦X⟧} (hf : IsUnit (constantCoeff f)) (he : e.IsEven)
    (heu : IsUnit (constantCoeff e)) : (f * e).oddQuot = f.oddQuot := by
  have hfe : IsUnit (constantCoeff (f * e)) := by
    rw [map_mul]
    exact hf.mul heu
  have hfeu : IsUnit (f * e).evenPart :=
    (isUnit_evenPart_iff (f * e)).mpr (isUnit_iff_constantCoeff.mpr hfe)
  refine hfeu.mul_right_cancel ?_
  rw [oddQuot_mul_evenPart hfe, oddPart_mul_of_isEven he, evenPart_mul_of_isEven he,
    ← oddQuot_mul_evenPart hf, mul_assoc]

/-- The formal tangent-addition denominator `1 + f.oddQuot * g.oddQuot` is unconditionally a unit.
-/
theorem isUnit_one_add_oddQuot_mul (f g : R⟦X⟧) : IsUnit (1 + f.oddQuot * g.oddQuot) := by
  rw [isUnit_iff_constantCoeff, map_add, map_mul, map_one, constantCoeff_oddQuot, zero_mul,
    add_zero]
  exact isUnit_one

/-- Multiplying by `Ring.inverse f.evenPart` cannot decrease the `X`-adic order of `f.oddPart`. -/
theorem order_oddPart_le_order_oddQuot (f : R⟦X⟧) : f.oddPart.order ≤ f.oddQuot.order := by
  rw [oddQuot_def]
  exact le_self_add.trans (le_order_mul _ _)

/-- Zero-prefix preservation: if `coeff k f.oddPart = 0` for all `k < r`, then
`coeff k f.oddQuot = 0` for all `k < r`. -/
theorem coeff_oddQuot_eq_zero_of_lt {f : R⟦X⟧} {r : ℕ}
    (h : ∀ k < r, coeff k f.oddPart = 0) : ∀ k < r, coeff k f.oddQuot = 0 :=
  nat_le_order_iff.mp ((nat_le_order f.oddPart r h).trans (order_oddPart_le_order_oddQuot f))

end RingParityAndOddQuot

section CommRingOddQuot

variable {R : Type*} [CommRing R]

/-- Left-clearing the even denominator: `f.evenPart * f.oddQuot = f.oddPart` whenever
`constantCoeff f` is a unit. -/
theorem evenPart_mul_oddQuot {f : R⟦X⟧} (hf : IsUnit (constantCoeff f)) :
    f.evenPart * f.oddQuot = f.oddPart := by
  rw [mul_comm, oddQuot_mul_evenPart hf]

/-- Left-multiplying by an invertible even series leaves `oddQuot` unchanged. -/
theorem even_mul_oddQuot {e f : R⟦X⟧} (he : e.IsEven) (heu : IsUnit (constantCoeff e))
    (hf : IsUnit (constantCoeff f)) : (e * f).oddQuot = f.oddQuot := by
  rw [mul_comm, oddQuot_mul_even hf he heu]

/-- Tangent-addition identity in denominator-cleared form:
`(1 + f.oddQuot * g.oddQuot) * (f * g).oddQuot = f.oddQuot + g.oddQuot`. -/
theorem mul_oddQuot_add_eq {f g : R⟦X⟧} (hf : IsUnit (constantCoeff f))
    (hg : IsUnit (constantCoeff g)) :
    (1 + f.oddQuot * g.oddQuot) * (f * g).oddQuot = f.oddQuot + g.oddQuot := by
  have he₁ : IsUnit f.evenPart := (isUnit_evenPart_iff f).mpr (isUnit_iff_constantCoeff.mpr hf)
  have he₂ : IsUnit g.evenPart := (isUnit_evenPart_iff g).mpr (isUnit_iff_constantCoeff.mpr hg)
  have hfg : IsUnit (constantCoeff (f * g)) := by
    rw [map_mul]
    exact hf.mul hg
  refine (he₁.mul he₂).mul_left_cancel ?_
  calc
    (f.evenPart * g.evenPart) * ((1 + f.oddQuot * g.oddQuot) * (f * g).oddQuot)
        = (f.evenPart * g.evenPart + (f.evenPart * f.oddQuot) * (g.evenPart * g.oddQuot)) *
            (f * g).oddQuot := by ring
    _ = (f * g).evenPart * (f * g).oddQuot := by
          rw [evenPart_mul_oddQuot hf, evenPart_mul_oddQuot hg, evenPart_mul]
    _ = (f * g).oddPart := evenPart_mul_oddQuot hfg
    _ = f.evenPart * (g.evenPart * g.oddQuot) + (f.evenPart * f.oddQuot) * g.evenPart := by
          rw [oddPart_mul, evenPart_mul_oddQuot hf, evenPart_mul_oddQuot hg]
    _ = (f.evenPart * g.evenPart) * (f.oddQuot + g.oddQuot) := by ring

/-- Multiplicative tangent-addition law for the formal odd quotient:
`(f * g).oddQuot = (f.oddQuot + g.oddQuot) * Ring.inverse (1 + f.oddQuot * g.oddQuot)`. -/
theorem oddQuot_mul {f g : R⟦X⟧} (hf : IsUnit (constantCoeff f))
    (hg : IsUnit (constantCoeff g)) :
    (f * g).oddQuot = (f.oddQuot + g.oddQuot) * Ring.inverse (1 + f.oddQuot * g.oddQuot) := by
  have hu := isUnit_one_add_oddQuot_mul f g
  refine hu.mul_left_cancel ?_
  calc
    (1 + f.oddQuot * g.oddQuot) * (f * g).oddQuot
        = f.oddQuot + g.oddQuot := mul_oddQuot_add_eq hf hg
    _ = (f.oddQuot + g.oddQuot) * ((1 + f.oddQuot * g.oddQuot) *
          Ring.inverse (1 + f.oddQuot * g.oddQuot)) := by
          rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (1 + f.oddQuot * g.oddQuot) *
          ((f.oddQuot + g.oddQuot) * Ring.inverse (1 + f.oddQuot * g.oddQuot)) := by ring

/-- Cubic (`< 3 * r`) linearization for the odd quotient of a product: if `f.oddPart` and
`g.oddPart` vanish below degree `r`, then `(f * g).oddQuot` agrees with `f.oddQuot + g.oddQuot`
below degree `3 * r`. -/
theorem coeff_oddQuot_mul_eq_add_of_lt {f g : R⟦X⟧} {r : ℕ}
    (hf : IsUnit (constantCoeff f)) (hg : IsUnit (constantCoeff g))
    (hfr : ∀ k < r, coeff k f.oddPart = 0) (hgr : ∀ k < r, coeff k g.oddPart = 0) :
    ∀ k < 3 * r, coeff k (f * g).oddQuot = coeff k f.oddQuot + coeff k g.oddQuot := by
  set a := f.oddQuot
  set b := g.oddQuot
  set u := Ring.inverse (1 + a * b)
  have hu : (1 + a * b) * u = 1 := Ring.mul_inverse_cancel _ (isUnit_one_add_oddQuot_mul f g)
  have hu_eq : u = 1 - (a * b) * u := eq_sub_of_add_eq (by simpa [add_mul, one_mul] using hu)
  have hdiff : (f * g).oddQuot - (a + b) = -((a + b) * (a * b) * u) := by
    rw [oddQuot_mul hf hg]
    calc
      (a + b) * u - (a + b) = (a + b) * (1 - (a * b) * u) - (a + b) := by rw [← hu_eq]
      _ = -((a + b) * (a * b) * u) := by ring
  have ha : (r : ℕ∞) ≤ a.order := nat_le_order _ r (coeff_oddQuot_eq_zero_of_lt hfr)
  have hb : (r : ℕ∞) ≤ b.order := nat_le_order _ r (coeff_oddQuot_eq_zero_of_lt hgr)
  have hord : ((3 * r : ℕ) : ℕ∞) ≤ ((f * g).oddQuot - (a + b)).order := by
    rw [hdiff, order_neg]
    have h1 : (r : ℕ∞) ≤ (a + b).order := (le_min ha hb).trans (min_order_le_order_add a b)
    have h2 : ((2 * r : ℕ) : ℕ∞) ≤ (a * b).order := by
      rw [two_mul, Nat.cast_add]
      exact (add_le_add ha hb).trans (le_order_mul a b)
    have h3 : ((3 * r : ℕ) : ℕ∞) ≤ ((a + b) * (a * b)).order := by
      rw [show 3 * r = r + 2 * r by omega, Nat.cast_add]
      exact (add_le_add h1 h2).trans (le_order_mul _ _)
    exact h3.trans (le_self_add.trans (le_order_mul _ _))
  intro k hk
  have hsub : coeff k ((f * g).oddQuot - (a + b)) = 0 := nat_le_order_iff.mp hord k hk
  rw [map_sub, map_add, sub_eq_zero] at hsub
  exact hsub

/-- Cubic (`< 3 * r`) linearization for the odd quotient of a finite product: if every factor `F i`
has unit constant coefficient and `coeff k (F i).oddPart = 0` for all `k < r`, then
`coeff k (∏ i ∈ s, F i).oddQuot = ∑ i ∈ s, coeff k (F i).oddQuot` for all `k < 3 * r`. -/
theorem coeff_oddQuot_prod_eq_sum {ι : Type*} (s : Finset ι) (F : ι → R⟦X⟧) (r : ℕ)
    (hu : ∀ i ∈ s, IsUnit (constantCoeff (F i)))
    (hord : ∀ i ∈ s, ∀ k < r, coeff k (F i).oddPart = 0) :
    ∀ k < 3 * r, coeff k (∏ i ∈ s, F i).oddQuot = ∑ i ∈ s, coeff k (F i).oddQuot := by
  induction s using Finset.cons_induction with
  | empty => intro k _; simp
  | cons a s ha ih =>
    intro k hk
    have ha_u : IsUnit (constantCoeff (F a)) := hu a (Finset.mem_cons_self a s)
    have hs_u : IsUnit (constantCoeff (∏ i ∈ s, F i)) := by
      rw [map_prod]
      exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
        fun i hi ↦ hu i (Finset.mem_cons_of_mem hi)
    have ha_ord : ∀ m < r, coeff m (F a).oddPart = 0 := hord a (Finset.mem_cons_self a s)
    have hs_ord : ∀ m < r, coeff m (∏ i ∈ s, F i).oddPart = 0 :=
      coeff_oddPart_prod_eq_zero_of_lt s F r fun i hi ↦ hord i (Finset.mem_cons_of_mem hi)
    rw [Finset.prod_cons, coeff_oddQuot_mul_eq_add_of_lt ha_u hs_u ha_ord hs_ord k hk,
      Finset.sum_cons, ih (fun i hi ↦ hu i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hord i (Finset.mem_cons_of_mem hi)) k hk]

end CommRingOddQuot

section Witnesses

/-- Over any nontrivial semiring `R`, `X : R⟦X⟧` is not even. -/
theorem not_isEven_X {R : Type*} [Semiring R] [Nontrivial R] : ¬ (X : R⟦X⟧).IsEven := fun h ↦ by
  have h1 := h 1 odd_one
  rw [coeff_one_X] at h1
  exact one_ne_zero h1

/-- Over any nontrivial semiring `R`, `1 : R⟦X⟧` is not odd. -/
theorem not_isOdd_one {R : Type*} [Semiring R] [Nontrivial R] : ¬ (1 : R⟦X⟧).IsOdd := fun h ↦ by
  have h0 := h.constantCoeff_eq_zero
  rw [constantCoeff_one] at h0
  exact one_ne_zero h0

/-- Over any nontrivial semiring `R`, there exists a nonzero even formal power series. -/
theorem exists_isEven_of_nontrivial {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ f : R⟦X⟧, f ≠ 0 ∧ f.IsEven :=
  ⟨1, one_ne_zero, isEven_one⟩

/-- Over any nontrivial semiring `R`, there exists a formal power series that is not even. -/
theorem exists_not_isEven_of_nontrivial {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ f : R⟦X⟧, ¬ f.IsEven :=
  ⟨X, not_isEven_X⟩

/-- Over any nontrivial semiring `R`, there exists a nonzero odd formal power series. -/
theorem exists_isOdd_of_nontrivial {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ f : R⟦X⟧, f ≠ 0 ∧ f.IsOdd :=
  ⟨X, X_ne_zero, isOdd_X⟩

/-- Over any nontrivial semiring `R`, there exists a formal power series that is not odd. -/
theorem exists_not_isOdd_of_nontrivial {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ f : R⟦X⟧, ¬ f.IsOdd :=
  ⟨1, not_isOdd_one⟩

/-- Concrete integer witness: `1 + X ^ 2 : ℤ⟦X⟧` is even and not odd. -/
theorem isEven_and_not_isOdd_one_add_X_sq_int :
    (1 + X ^ 2 : ℤ⟦X⟧).IsEven ∧ ¬ (1 + X ^ 2 : ℤ⟦X⟧).IsOdd := by
  refine ⟨isEven_one.add (isEven_X_pow 1), fun h ↦ ?_⟩
  have h0 := h.constantCoeff_eq_zero
  simp at h0

private lemma oddQuot_one_add_X_int : (1 + X : ℤ⟦X⟧).oddQuot = X := by
  rw [oddQuot_def, evenPart_add, oddPart_add, evenPart_one, oddPart_one, evenPart_X, oddPart_X,
    add_zero, zero_add, Ring.inverse_one, mul_one]

/-- Concrete integer witness: `(1 + X : ℤ⟦X⟧).oddQuot = X`, with linear coefficient `1`. -/
theorem coeff_one_oddQuot_one_add_X_int :
    coeff 1 (1 + X : ℤ⟦X⟧).oddQuot = 1 := by
  rw [oddQuot_one_add_X_int, coeff_one_X]

/-- Concrete sharpness witness at `r = 1`: `coeff 3 ((1 + X : ℤ⟦X⟧) ^ 2).oddQuot = -2`. -/
theorem coeff_three_oddQuot_one_add_X_sq_int :
    coeff 3 ((1 + X : ℤ⟦X⟧) ^ 2).oddQuot = -2 := by
  set f : ℤ⟦X⟧ := 1 + X
  have hf_u : IsUnit (constantCoeff f) := by
    rw [map_add, constantCoeff_one, constantCoeff_X, add_zero]
    exact isUnit_one
  have hmul : (1 + X ^ 2 : ℤ⟦X⟧) * (f ^ 2).oddQuot = X + X := by
    have h := mul_oddQuot_add_eq hf_u hf_u
    rwa [← sq, oddQuot_one_add_X_int, ← sq] at h
  have hc1 : coeff 1 ((f ^ 2).oddQuot) = 2 := by
    have h1 := congrArg (coeff 1) hmul
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul' _ 2 1, ite_eq_right, add_zero,
      map_add, coeff_one_X] at h1
    · exact h1
    · decide
  have hc3 : coeff 3 ((f ^ 2).oddQuot) + coeff 1 ((f ^ 2).oddQuot) = 0 := by
    have h3 := congrArg (coeff 3) hmul
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul _ 2 1, map_add, coeff_X,
      ite_eq_right, add_zero] at h3
    · exact h3
    · decide
  linarith

/-- Sharpness of `< 3 * r` at `r = 1`:
`coeff 3 ((1 + X : ℤ⟦X⟧) ^ 2).oddQuot ≠ 2 * coeff 3 (1 + X : ℤ⟦X⟧).oddQuot`. -/
theorem coeff_three_oddQuot_one_add_X_sq_ne_int :
    coeff 3 ((1 + X : ℤ⟦X⟧) ^ 2).oddQuot ≠ 2 * coeff 3 (1 + X : ℤ⟦X⟧).oddQuot := by
  rw [coeff_three_oddQuot_one_add_X_sq_int, oddQuot_one_add_X_int, coeff_X, ite_eq_right,
    mul_zero]
  · decide
  · decide

end Witnesses

end PowerSeries
