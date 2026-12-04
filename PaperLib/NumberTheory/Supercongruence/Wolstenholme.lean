module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence

/-!
# Wolstenholme's and Lehmer's Prime-Power Congruences

This module establishes the foundational modular-reduction laws, symmetric-polynomial product
expansions, Wolstenholme congruences, and Lehmer harmonic/Fermat-quotient congruences:

1. **Prime-power scaling, `QModEq.congr`, and `ZMod` homomorphism laws**
   (`Rat.QModEq.congr`, `Rat.QModEq.mul_prime_pow_modulus`, `Rat.isModIntegral_div_two_pow`,
   `Rat.zmodOf_add`, `Rat.zmodOf_sum`, `Rat.zmodOf_natCast_inv`).
2. **Symmetric-polynomial product expansions** (`Rat.qModEq_prod_one_add_mul_prime_sq` and
   `Rat.qModEq_prod_one_add_mul_prime_cube`): expanding $\prod_i (1 + p a_i)$ modulo $p^2$ and
   modulo $p^3$ in terms of power sums $\sum_i a_i$ and $\sum_i a_i^2$.
3. **Quadratic harmonic sums and Wolstenholme's congruences**
   (`NumberTheory.quadraticHarmonic_pred_prime_modEq_zero`,
   `NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero`,
   `NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero`,
   `NumberTheory.wolstenholme_choose_modEq`,
   `NumberTheory.wolstenholme_choose_three`): $H_{p-1}' \equiv H_{(p-1)/2}' \equiv 0 \pmod p$,
   $H_{p-1} \equiv 0 \pmod{p^2}$, and $\binom{2p-1}{p-1} \equiv 1 \pmod{p^3}$ for primes $p \ge 5$
   (with sharpness at $p = 3$).
4. **Lehmer's base-$2$ congruence** (`NumberTheory.two_pow_pred_prime_modEq_harmonic`):
   expressing $2^{p-1}$ modulo $p^3$ as $1 - \frac{1}{2} p H_{(p-1)/2} + \frac{1}{8} p^2
   H_{(p-1)/2}^2$.

## Main declarations

- `Rat.QModEq.congr`, `Rat.QModEq.mul_prime_pow_modulus`, `Rat.QModEq.cancel_natCast_modulus`,
  `Rat.zmodOf_add`, `Rat.zmodOf_sum`, `Rat.zmodOf_natCast_inv`: modular congruence and `ZMod`
  homomorphism utilities.
- `Rat.qModEq_prod_one_add_mul_prime_sq`, `Rat.qModEq_prod_one_add_mul_prime_cube`: second- and
  third-order symmetric-polynomial expansions for $\prod_{i \in s} (1 + p a_i)$.
- `NumberTheory.quadraticHarmonic`, `NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero`,
  `NumberTheory.wolstenholme_choose_modEq`, `NumberTheory.wolstenholme_choose_three`: quadratic
  harmonic sums and Wolstenholme's congruences.
- `NumberTheory.two_pow_pred_prime_modEq_harmonic`: Lehmer's modulo-$p^3$ congruence for
  $2^{p-1}$.
-/

@[expose] public section

namespace Rat

/-! ### Prime-Power Integrality, `ZMod` Homomorphism Laws, and Truncated Product Expansions -/

/-- Equality transport on both arguments of `Rat.QModEq M`. -/
theorem QModEq.congr {M : ℕ} {x₁ y₁ x₂ y₂ : ℚ} (h : QModEq M x₁ y₁) (hx : x₁ = x₂)
    (hy : y₁ = y₂) : QModEq M x₂ y₂ :=
  hx ▸ hy ▸ h

/-- Equality transport for `Rat.IsModIntegral M`. -/
theorem IsModIntegral.congr {M : ℕ} {x y : ℚ} (h : IsModIntegral M x) (hxy : x = y) :
    IsModIntegral M y :=
  hxy ▸ h

/-- For $m \ge 1$, a rational number is $p^m$-integral if and only if it is $p$-integral. -/
theorem isModIntegral_pow_iff {p m : ℕ} (hm : 1 ≤ m) {x : ℚ} :
    IsModIntegral (p ^ m) x ↔ IsModIntegral p x :=
  ⟨fun h ↦ h.coprime_dvd_right (dvd_pow_self p (by omega)), fun h ↦ h.pow_right m⟩

/-- Any dyadic rational $a / 2^k$ is $M$-integral whenever $\gcd(2, M) = 1$. -/
theorem isModIntegral_div_two_pow {M k : ℕ} (a : ℤ) (h2 : (2 : ℕ).Coprime M) :
    IsModIntegral M ((a : ℚ) / (2 : ℚ) ^ k) := by
  refine (isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero k two_ne_zero) (h2.pow_left k)
    (a := a) ?_).1
  push_cast
  rfl

/-- Multiplying a $p$-integral rational by $p^k$ yields $0$ modulo $p^m$ whenever $m \le k$. -/
theorem qModEq_mul_prime_pow_zero {p k m : ℕ} {x : ℚ} (hx : IsModIntegral p x) (hkm : m ≤ k) :
    QModEq (p ^ m) ((p : ℚ) ^ k * x) 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [qModEq_iff]
  · have hEq : (p : ℚ) ^ k * x - 0 = (((p ^ k : ℕ) * x.num : ℤ) : ℚ) / (x.den : ℚ) := by
      conv_lhs => rw [sub_zero, ← num_div_den x]
      push_cast
      ring
    have hPair := isModIntegral_and_dvd_num_of_eq_div x.den_ne_zero (hx.pow_right m) hEq
    refine ⟨hPair.1, hPair.2 ?_⟩
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hkm)) x.num

/-- Multiplying both sides of `QModEq (p ^ m) x y` ($m \ge 1$) by $p^k$ lifts the modulus to
$p^{k + m}$ without requiring any additional integrality hypothesis. -/
theorem QModEq.mul_prime_pow_modulus {p k m : ℕ} (hm : 1 ≤ m) {x y : ℚ}
    (h : QModEq (p ^ m) x y) :
    QModEq (p ^ (k + m)) ((p : ℚ) ^ k * x) ((p : ℚ) ^ k * y) := by
  have hCopP : (x - y).den.Coprime p := h.1.coprime_dvd_right (dvd_pow_self p (by omega))
  have hScaled := h.mul_natCast_modulus (p := p ^ k) (hCopP.pow_right k)
  exact (pow_add p k m ▸ hScaled).congr (by push_cast; rfl) (by push_cast; rfl)

/-- Cancelling a nonzero common factor $p$ from both the terms and the modulus:
if $p x \equiv p y \pmod{p M}$ with $p \ne 0$, then $x \equiv y \pmod M$. -/
theorem QModEq.cancel_natCast_modulus {p M : ℕ} (hp0 : p ≠ 0) {x y : ℚ}
    (hx : IsModIntegral M x) (hy : IsModIntegral M y)
    (h : QModEq (p * M) ((p : ℚ) * x) ((p : ℚ) * y)) :
    QModEq M x y := by
  set d := x - y
  have hd : IsModIntegral M d := hx.sub hy
  obtain ⟨hDenPM, k, hk⟩ := h
  have hSubEq : (p : ℚ) * x - (p : ℚ) * y = (p : ℚ) * d := by ring
  rw [hSubEq] at hDenPM hk
  have hdDen0 : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_ne_zero
  have hCrossQ : (((p : ℚ) * d).num : ℚ) * (d.den : ℚ) =
      (p : ℚ) * (d.num : ℚ) * (((p : ℚ) * d).den : ℚ) := by
    have h1 := num_div_den ((p : ℚ) * d)
    have h2 := num_div_den d
    have hpdDen0 : (((p : ℚ) * d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((p : ℚ) * d).den_ne_zero
    field_simp [hdDen0, hpdDen0] at h1 h2
    calc (((p : ℚ) * d).num : ℚ) * (d.den : ℚ)
        = (p : ℚ) * d * (((p : ℚ) * d).den : ℚ) * (d.den : ℚ) := by rw [h1]
      _ = (p : ℚ) * (d * (d.den : ℚ)) * (((p : ℚ) * d).den : ℚ) := by ring
      _ = (p : ℚ) * (d.num : ℚ) * (((p : ℚ) * d).den : ℚ) := by rw [← h2]
  have hCrossZ : ((p : ℚ) * d).num * (d.den : ℤ) =
      (p : ℤ) * d.num * (((p : ℚ) * d).den : ℤ) := by exact_mod_cast hCrossQ
  rw [hk] at hCrossZ
  push_cast at hCrossZ
  have hCancelP : (M : ℤ) * k * (d.den : ℤ) = d.num * (((p : ℚ) * d).den : ℤ) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp0 : (p : ℤ) ≠ 0)
    linear_combination hCrossZ
  have hDvdProd : (M : ℤ) ∣ d.num * (((p : ℚ) * d).den : ℤ) :=
    ⟨k * (d.den : ℤ), by linear_combination hCancelP.symm⟩
  have hCopM : (((p : ℚ) * d).den).Coprime M :=
    hDenPM.coprime_dvd_right (Nat.dvd_mul_left M p)
  have hDvdNat : M ∣ d.num.natAbs * ((p : ℚ) * d).den := by
    have hAbs := Int.natCast_dvd.mp hDvdProd
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at hAbs
  exact ⟨hd, Int.natCast_dvd.mpr (hCopM.symm.dvd_of_dvd_mul_right hDvdNat)⟩

/-- If $q = a / b$ in $\mathbb{Q}$ with $b \ne 0$ and $\gcd(b, M) = 1$, then
`zmodOf M q = (a : ZMod M) * (b : ZMod M)⁻¹`. -/
theorem zmodOf_eq_intCast_mul_inv_of_eq_div {M b : ℕ} {a : ℤ} {q : ℚ}
    (hb0 : b ≠ 0) (hbC : b.Coprime M) (hq : q = (a : ℚ) / (b : ℚ)) :
    zmodOf M q = (a : ZMod M) * (b : ZMod M)⁻¹ := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hqDenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hCrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) = q * (q.den : ℚ) := by
      have h := num_div_den q; field_simp [hqDenQ] at h; linarith
    have h2 : q * (b : ℚ) = (a : ℚ) := by rw [hq]; exact div_mul_cancel₀ _ hbQ
    calc (q.num : ℚ) * (b : ℚ) = (q * (b : ℚ)) * (q.den : ℚ) := by rw [h1]; ring
      _ = (a : ℚ) * (q.den : ℚ) := by rw [h2]
  have hCrossZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hCrossQ
  have hMod : (q.num : ZMod M) * (b : ZMod M) = (a : ZMod M) * (q.den : ZMod M) := by
    have h := congrArg (Int.cast : ℤ → ZMod M) hCrossZ
    simpa [Int.cast_mul, Int.cast_natCast] using h
  have hqInt : IsModIntegral M q := (isModIntegral_and_dvd_num_of_eq_div hb0 hbC hq).1
  have huB : IsUnit (b : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime b hbC]; exact Units.isUnit _
  have huD : IsUnit (q.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime q.den hqInt]; exact Units.isUnit _
  rw [zmodOf_def]
  calc (q.num : ZMod M) * (q.den : ZMod M)⁻¹
      = (q.num : ZMod M) * ((b : ZMod M) * (b : ZMod M)⁻¹) * (q.den : ZMod M)⁻¹ := by
          rw [ZMod.mul_inv_of_unit _ huB, mul_one]
    _ = ((q.num : ZMod M) * (b : ZMod M)) * (b : ZMod M)⁻¹ * (q.den : ZMod M)⁻¹ := by ring
    _ = (a : ZMod M) * ((q.den : ZMod M) * (q.den : ZMod M)⁻¹) * (b : ZMod M)⁻¹ := by
          rw [hMod]; ring
    _ = (a : ZMod M) * (b : ZMod M)⁻¹ := by rw [ZMod.mul_inv_of_unit _ huD, mul_one]

/-- `Rat.zmodOf M` maps integer casts to their standard images in `ZMod M`. -/
theorem zmodOf_intCast (M : ℕ) (a : ℤ) : zmodOf M (a : ℚ) = (a : ZMod M) := by
  simp [zmodOf_def]

/-- `Rat.zmodOf M` maps natural-number casts to their standard images in `ZMod M`. -/
theorem zmodOf_natCast (M n : ℕ) : zmodOf M (n : ℚ) = (n : ZMod M) := by
  simpa using zmodOf_intCast M (n : ℤ)

/-- `Rat.zmodOf M` preserves addition on $M$-integral rationals. -/
theorem zmodOf_add {M : ℕ} {x y : ℚ} (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    zmodOf M (x + y) = zmodOf M x + zmodOf M y := by
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
  have hEq : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← num_div_den x, ← num_div_den y]
    push_cast
    field_simp [hx0, hy0]
  rw [zmodOf_eq_intCast_mul_inv_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) hEq]
  have huX : IsUnit (x.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime x.den hx]; exact Units.isUnit _
  have huY : IsUnit (y.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime y.den hy]; exact Units.isUnit _
  have hInvMul : ((x.den * y.den : ℕ) : ZMod M)⁻¹ = (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ := by
    apply (huX.mul huY).mul_left_cancel
    have hProdUnit : IsUnit (((x.den * y.den : ℕ) : ZMod M)) := by
      rw [Nat.cast_mul]; exact huX.mul huY
    have hL : (x.den : ZMod M) * (y.den : ZMod M) * ((x.den * y.den : ℕ) : ZMod M)⁻¹ = 1 := by
      simpa only [Nat.cast_mul] using ZMod.mul_inv_of_unit _ hProdUnit
    have hR : (x.den : ZMod M) * (y.den : ZMod M) *
        ((x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹) = 1 := by
      calc (x.den : ZMod M) * (y.den : ZMod M) * ((x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹)
          = ((x.den : ZMod M) * (x.den : ZMod M)⁻¹) *
              ((y.den : ZMod M) * (y.den : ZMod M)⁻¹) := by ring
        _ = 1 := by rw [ZMod.mul_inv_of_unit _ huX, ZMod.mul_inv_of_unit _ huY, mul_one]
    exact hL.trans hR.symm
  rw [hInvMul, zmodOf_def, zmodOf_def]
  push_cast
  calc ((x.num : ZMod M) * (y.den : ZMod M) + (y.num : ZMod M) * (x.den : ZMod M)) *
        ((x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹)
      = (x.num : ZMod M) * (x.den : ZMod M)⁻¹ * ((y.den : ZMod M) * (y.den : ZMod M)⁻¹) +
          (y.num : ZMod M) * (y.den : ZMod M)⁻¹ * ((x.den : ZMod M) * (x.den : ZMod M)⁻¹) := by
        ring
    _ = (x.num : ZMod M) * (x.den : ZMod M)⁻¹ + (y.num : ZMod M) * (y.den : ZMod M)⁻¹ := by
        rw [ZMod.mul_inv_of_unit _ huY, ZMod.mul_inv_of_unit _ huX, mul_one, mul_one]

/-- `Rat.zmodOf M` preserves finite sums of $M$-integral rationals. -/
theorem zmodOf_sum {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) :
    zmodOf M (∑ i ∈ s, f i) = ∑ i ∈ s, zmodOf M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodOf_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      zmodOf_add (hf a (Finset.mem_insert_self a s))
        (isModIntegral_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For a natural number $b \ne 0$ coprime to $M$, `zmodOf M ((b : ℚ)⁻¹) = (b : ZMod M)⁻¹`. -/
theorem zmodOf_natCast_inv {M b : ℕ} (hb0 : b ≠ 0) (hbC : b.Coprime M) :
    zmodOf M ((b : ℚ)⁻¹) = (b : ZMod M)⁻¹ := by
  simpa using zmodOf_eq_intCast_mul_inv_of_eq_div hb0 hbC (a := 1) (by simp)

/-- Second-order symmetric-polynomial expansion of a product $\prod_{i \in s} (1 + p a_i)$ modulo
$p^2$:
$$\prod_{i \in s} (1 + p a_i) \equiv 1 + p \sum_{i \in s} a_i \pmod{p^2}.$$ -/
theorem qModEq_prod_one_add_mul_prime_sq {ι : Type*} {p : ℕ} (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, IsModIntegral p (a i)) :
    QModEq (p ^ 2) (∏ i ∈ s, (1 + (p : ℚ) * a i)) (1 + (p : ℚ) * ∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hjInt : IsModIntegral p (a j) := ha j (Finset.mem_insert_self j t)
    have htInt : ∀ i ∈ t, IsModIntegral p (a i) := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hSumInt : IsModIntegral p (∑ i ∈ t, a i) := isModIntegral_sum t a htInt
    have hFactorInt : IsModIntegral (p ^ 2) (1 + (p : ℚ) * a j) :=
      (isModIntegral_one (p ^ 2)).add ((isModIntegral_natCast (p ^ 2) p).mul (hjInt.pow_right 2))
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine ((ih htInt).mul_left hFactorInt).trans ?_
    exact ((QModEq.refl (p ^ 2) (1 + (p : ℚ) * (a j + ∑ i ∈ t, a i))).add
      (qModEq_mul_prime_pow_zero (hjInt.mul hSumInt) (le_refl 2))).congr (by ring) (by ring)

/-- Third-order symmetric-polynomial expansion of a product $\prod_{i \in s} (1 + p a_i)$ modulo
$p^3$ for odd $p$ ($\gcd(2, p) = 1$):
$$\prod_{i \in s} (1 + p a_i) \equiv 1 + p \sum_{i \in s} a_i +
  \frac{p^2}{2}\!\left(\Bigl(\sum_{i \in s} a_i\Bigr)^2 - \sum_{i \in s} a_i^2\right)
  \pmod{p^3}.$$ -/
theorem qModEq_prod_one_add_mul_prime_cube {ι : Type*} {p : ℕ} (hp2 : (2 : ℕ).Coprime p)
    (s : Finset ι) (a : ι → ℚ) (ha : ∀ i ∈ s, IsModIntegral p (a i)) :
    QModEq (p ^ 3) (∏ i ∈ s, (1 + (p : ℚ) * a i))
      (1 + (p : ℚ) * (∑ i ∈ s, a i) +
        (1 / 2 : ℚ) * (p : ℚ) ^ 2 * ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2)) := by
  classical
  have hHalfInt : IsModIntegral p (1 / 2 : ℚ) :=
    (isModIntegral_div_two_pow (M := p) (k := 1) 1 hp2).congr (by norm_num)
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hjInt : IsModIntegral p (a j) := ha j (Finset.mem_insert_self j t)
    have htInt : ∀ i ∈ t, IsModIntegral p (a i) := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    set A₁ : ℚ := ∑ i ∈ t, a i
    set A₂ : ℚ := ∑ i ∈ t, a i ^ 2
    have hA₁Int : IsModIntegral p A₁ := isModIntegral_sum t a htInt
    have hA₂Int : IsModIntegral p A₂ := isModIntegral_sum t (fun i ↦ a i ^ 2)
      fun i hi ↦ (htInt i hi).pow 2
    have hFactorInt : IsModIntegral (p ^ 3) (1 + (p : ℚ) * a j) :=
      (isModIntegral_one (p ^ 3)).add ((isModIntegral_natCast (p ^ 3) p).mul (hjInt.pow_right 3))
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    refine ((ih htInt).mul_left hFactorInt).trans ?_
    have hRemInt : IsModIntegral p ((1 / 2 : ℚ) * a j * (A₁ ^ 2 - A₂)) :=
      (hHalfInt.mul hjInt).mul ((hA₁Int.pow 2).sub hA₂Int)
    exact ((QModEq.refl (p ^ 3)
      (1 + (p : ℚ) * (a j + A₁) + (1 / 2 : ℚ) * (p : ℚ) ^ 2 *
        ((a j + A₁) ^ 2 - (a j ^ 2 + A₂)))).add
      (qModEq_mul_prime_pow_zero hRemInt (le_refl 3))).congr (by ring) (by ring)

end Rat

namespace NumberTheory

/-! ### Quadratic Harmonic Sums and Wolstenholme's Congruences -/

/-- The quadratic harmonic number $H_n' = \sum_{l=1}^n \frac{1}{l^2} \in \mathbb{Q}$. -/
def quadraticHarmonic (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹

/-- Definitional unfolding of `NumberTheory.quadraticHarmonic`. -/
theorem quadraticHarmonic_def (n : ℕ) :
    quadraticHarmonic n = ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹ :=
  rfl

/-- `quadraticHarmonic 0 = 0`. -/
@[simp, grind =]
theorem quadraticHarmonic_zero : quadraticHarmonic 0 = 0 :=
  rfl

/-- Recurrence $H_{n+1}' = H_n' + \frac{1}{(n+1)^2}$. -/
@[simp, grind =]
theorem quadraticHarmonic_succ (n : ℕ) :
    quadraticHarmonic (n + 1) = quadraticHarmonic n + (((n + 1 : ℕ) : ℚ) ^ 2)⁻¹ :=
  Finset.sum_range_succ _ n

/-- Faulhaber's sum-of-squares formula $6 \sum_{j=0}^{m-1} j^2 = (m - 1) m (2m - 1)$ in any
commutative ring. -/
theorem six_mul_sum_range_sq {R : Type*} [CommRing R] (m : ℕ) :
    (6 : R) * (∑ j ∈ Finset.range m, (j : R) ^ 2) =
      ((m : R) - 1) * (m : R) * (2 * (m : R) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Every harmonic number $H_k$ with $k < p$ is $p$-integral for a prime $p$. -/
theorem isModIntegral_harmonic_of_lt {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    Rat.IsModIntegral p (harmonic k) := by
  refine Rat.isModIntegral_sum (Finset.range k) _ fun i hi ↦ ?_
  have hiLt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
  have hCop : (i + 1).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  simpa using (Rat.isModIntegral_one p).div_natCast (by omega) hCop

/-- Every quadratic harmonic number $H_k'$ with $k < p$ is $p$-integral for a prime $p$. -/
theorem isModIntegral_quadraticHarmonic_of_lt {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    Rat.IsModIntegral p (quadraticHarmonic k) := by
  refine Rat.isModIntegral_sum (Finset.range k) _ fun i hi ↦ ?_
  have hiLt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
  have hCop : ((i + 1) ^ 2).Coprime p :=
    ((hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_left 2
  rw [show (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹ = (1 : ℚ) / (((i + 1) ^ 2 : ℕ) : ℚ) by push_cast; ring]
  exact (Rat.isModIntegral_one p).div_natCast (pow_ne_zero 2 (by omega)) hCop

/-- For any prime $p \ge 5$, $H_{p-1}' = \sum_{l=1}^{p-1} l^{-2} \equiv 0 \pmod p$. -/
theorem quadraticHarmonic_pred_prime_modEq_zero {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq p (quadraticHarmonic (p - 1)) 0 := by
  have hInt : Rat.IsModIntegral p (quadraticHarmonic (p - 1)) :=
    isModIntegral_quadraticHarmonic_of_lt hp.out (by omega)
  rw [Rat.qModEq_iff_zmodOf_eq hInt (Rat.isModIntegral_zero p),
    show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero,
    quadraticHarmonic_def, Rat.zmodOf_sum]
  · have hTermEq : ∀ i ∈ Finset.range (p - 1),
        Rat.zmodOf p ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) = (((i + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
      intro i hi
      have hiLt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
      have hCop : ((i + 1) ^ 2).Coprime p :=
        ((hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_left 2
      have hCast : (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹ = ((((i + 1) ^ 2 : ℕ) : ℚ))⁻¹ := by push_cast; rfl
      rw [hCast, Rat.zmodOf_natCast_inv (pow_ne_zero 2 (by omega)) hCop, Nat.cast_pow]
    rw [Finset.sum_congr rfl hTermEq]
    have hBij : Function.Bijective (fun j : Fin p ↦ (j.val : ZMod p)) :=
      ⟨fun a b hab ↦ Fin.ext (by
        simpa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using
          congrArg ZMod.val hab),
       fun x ↦ ⟨⟨x.val, x.val_lt⟩, ZMod.natCast_zmod_val x⟩⟩
    have hUniv : ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
        ∑ x : ZMod p, (x ^ 2)⁻¹ := by
      have hFinRange : ∑ x : ZMod p, (x ^ 2)⁻¹ =
          ∑ j ∈ Finset.range p, ((j : ZMod p) ^ 2)⁻¹ := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ((j : ZMod p) ^ 2)⁻¹) p]
        exact (Fintype.sum_bijective _ hBij _ _ fun _ ↦ rfl).symm
      rw [hFinRange]
      rcases p with _ | m
      · omega
      · rw [Nat.add_sub_cancel, Finset.sum_range_succ', Nat.cast_zero, zero_pow two_ne_zero,
          inv_zero, add_zero]
    rw [hUniv, Fintype.sum_equiv (Equiv.inv (ZMod p)) _ (fun x : ZMod p ↦ x ^ 2)
      (fun x ↦ (inv_pow x 2).symm)]
    have hFinRange2 : (∑ x : ZMod p, x ^ 2) = ∑ j ∈ Finset.range p, (j : ZMod p) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (j : ZMod p) ^ 2) p]
      exact (Fintype.sum_bijective _ hBij _ _ fun _ ↦ rfl).symm
    rw [hFinRange2]
    have hSix : (6 : ZMod p) * (∑ j ∈ Finset.range p, (j : ZMod p) ^ 2) = 0 := by
      rw [six_mul_sum_range_sq p, CharP.cast_eq_zero, mul_zero, zero_mul]
    have hSixNe : (6 : ZMod p) ≠ 0 := by
      intro h0
      have hDvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by exact_mod_cast h0)
      have hLe6 : p ≤ 6 := Nat.le_of_dvd (by decide) hDvd
      rcases (show p = 5 ∨ p = 6 by omega) with rfl | rfl
      · exact absurd hDvd (by decide)
      · exact absurd hp.out (by decide)
    exact (mul_eq_zero.mp hSix).resolve_left hSixNe
  · intro i hi
    have hiLt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
    have hCop : ((i + 1) ^ 2).Coprime p :=
      ((hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_left 2
    rw [show (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹ = (1 : ℚ) / (((i + 1) ^ 2 : ℕ) : ℚ) by push_cast; ring]
    exact (Rat.isModIntegral_one p).div_natCast (pow_ne_zero 2 (by omega)) hCop

/-- Reflection decomposition of `quadraticHarmonic (2 * n)` into lower and upper halves. -/
theorem quadraticHarmonic_two_mul (n : ℕ) :
    quadraticHarmonic (2 * n) =
      quadraticHarmonic n +
        ∑ i ∈ Finset.range n, (((2 * n - i : ℕ) : ℚ) ^ 2)⁻¹ := by
  have hSplit : quadraticHarmonic (n + n) =
      quadraticHarmonic n + ∑ i ∈ Finset.range n, (((n + i + 1 : ℕ) : ℚ) ^ 2)⁻¹ := by
    simp only [quadraticHarmonic_def, Finset.sum_range_add, Nat.add_assoc]
  conv_lhs => rw [show 2 * n = n + n by omega]
  rw [hSplit]
  congr 1
  rw [← Finset.sum_range_reflect (fun j ↦ (((n + j + 1 : ℕ) : ℚ) ^ 2)⁻¹) n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiLt : i < n := Finset.mem_range.mp hi
  have hIdx : n + (n - 1 - i) + 1 = 2 * n - i := by omega
  rw [hIdx]

/-- For any prime $p \ge 5$ and $n = (p - 1) / 2$, the half-range quadratic harmonic sum satisfies
$H_n' = \sum_{l=1}^{(p-1)/2} l^{-2} \equiv 0 \pmod p$. -/
theorem quadraticHarmonic_half_pred_prime_modEq_zero {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq p (quadraticHarmonic ((p - 1) / 2)) 0 := by
  set n := (p - 1) / 2
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hpEq : p - 1 = 2 * n := by omega
  have hnInt : Rat.IsModIntegral p (quadraticHarmonic n) :=
    isModIntegral_quadraticHarmonic_of_lt hp.out (by omega)
  have hFull := quadraticHarmonic_pred_prime_modEq_zero hp5
  rw [hpEq, quadraticHarmonic_two_mul] at hFull
  have hReflMod : Rat.QModEq p
      (∑ i ∈ Finset.range n, (((2 * n - i : ℕ) : ℚ) ^ 2)⁻¹) (quadraticHarmonic n) := by
    rw [quadraticHarmonic_def]
    refine Rat.QModEq.sum (Finset.range n) fun i hi ↦ ?_
    have hiLt : i < n := Finset.mem_range.mp hi
    rw [show 2 * n - i = p - (i + 1) by omega]
    have hNe1 : (p - (i + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have hNe2 : (i + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have hCop1 : ((p - (i + 1)) ^ 2).Coprime p :=
      ((hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_left 2
    have hCop2 : ((i + 1) ^ 2).Coprime p :=
      ((hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_left 2
    have hInt1 : Rat.IsModIntegral p ((((p - (i + 1) : ℕ) : ℚ) ^ 2)⁻¹) := by
      rw [show ((((p - (i + 1) : ℕ) : ℚ) ^ 2)⁻¹) = (1 : ℚ) / (((p - (i + 1)) ^ 2 : ℕ) : ℚ) by
        push_cast; ring]
      exact (Rat.isModIntegral_one p).div_natCast hNe1 hCop1
    have hInt2 : Rat.IsModIntegral p ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) := by
      rw [show ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) = (1 : ℚ) / (((i + 1) ^ 2 : ℕ) : ℚ) by push_cast; ring]
      exact (Rat.isModIntegral_one p).div_natCast hNe2 hCop2
    rw [Rat.qModEq_iff_zmodOf_eq hInt1 hInt2,
      show ((((p - (i + 1) : ℕ) : ℚ) ^ 2)⁻¹) = ((((p - (i + 1)) ^ 2 : ℕ) : ℚ))⁻¹ by
        push_cast; rfl,
      show ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) = ((((i + 1) ^ 2 : ℕ) : ℚ))⁻¹ by push_cast; rfl,
      Rat.zmodOf_natCast_inv hNe1 hCop1, Rat.zmodOf_natCast_inv hNe2 hCop2]
    congr 1
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod p) p,
      zero_sub, neg_sq]
  have hTwoMul : Rat.QModEq p (quadraticHarmonic n + quadraticHarmonic n) 0 :=
    ((Rat.QModEq.refl p (quadraticHarmonic n)).add hReflMod).symm.trans hFull
  rw [Rat.qModEq_iff_zmodOf_eq hnInt (Rat.isModIntegral_zero p)]
  have hZ := (Rat.qModEq_iff_zmodOf_eq (hnInt.add hnInt)
    (Rat.isModIntegral_zero p)).mp hTwoMul
  rw [Rat.zmodOf_add hnInt hnInt, ← two_mul] at hZ
  rw [show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero] at hZ ⊢
  have hTwoNe : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hDvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by omega) hDvd; omega
  exact (mul_eq_zero.mp hZ).resolve_left hTwoNe

/-- Reflection pairing identity for `harmonic (2 * n)`:
$$H_{2n} = (2n + 1) \sum_{i=0}^{n-1} \frac{1}{(i + 1)(2n - i)}.$$ -/
theorem harmonic_two_mul_eq_mul_sum (n : ℕ) :
    harmonic (2 * n) =
      ((2 * n + 1 : ℕ) : ℚ) *
        ∑ i ∈ Finset.range n, (((i + 1) * (2 * n - i) : ℕ) : ℚ)⁻¹ := by
  have hSplit : harmonic (2 * n) =
      ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℚ)⁻¹ + ((2 * n - i : ℕ) : ℚ)⁻¹) := by
    have hAdd : harmonic (n + n) =
        harmonic n + ∑ i ∈ Finset.range n, ((n + i + 1 : ℕ) : ℚ)⁻¹ := by
      unfold harmonic
      simp only [Finset.sum_range_add, Nat.add_assoc]
    conv_lhs => rw [show 2 * n = n + n by omega]
    rw [hAdd]
    have hRefl : (∑ i ∈ Finset.range n, ((n + i + 1 : ℕ) : ℚ)⁻¹) =
        ∑ i ∈ Finset.range n, ((2 * n - i : ℕ) : ℚ)⁻¹ := by
      rw [← Finset.sum_range_reflect (fun j ↦ ((n + j + 1 : ℕ) : ℚ)⁻¹) n]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiLt : i < n := Finset.mem_range.mp hi
      rw [show n + (n - 1 - i) + 1 = 2 * n - i by omega]
    rw [hRefl]
    unfold harmonic
    rw [Finset.sum_add_distrib]
  rw [hSplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiLt : i < n := Finset.mem_range.mp hi
  have h1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((2 * n - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAdd : ((i + 1 : ℕ) : ℚ) + ((2 * n - i : ℕ) : ℚ) = ((2 * n + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : (i + 1) + (2 * n - i) = 2 * n + 1)
  rw [Nat.cast_mul]
  field_simp [h1, h2]
  rw [add_comm, hAdd]

/-- **Wolstenholme's harmonic congruence**: for any prime $p \ge 5$,
$H_{p-1} = \sum_{k=1}^{p-1} \frac{1}{k} \equiv 0 \pmod{p^2}$. -/
theorem wolstenholme_harmonic_pred_prime_modEq_zero {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ 2) (harmonic (p - 1)) 0 := by
  set n := (p - 1) / 2
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hpEq : p - 1 = 2 * n := by omega
  have hpEq2 : 2 * n + 1 = p := by omega
  rw [hpEq, harmonic_two_mul_eq_mul_sum, hpEq2]
  have hPairSum : Rat.QModEq p
      (∑ i ∈ Finset.range n, (((i + 1) * (2 * n - i) : ℕ) : ℚ)⁻¹)
      (-quadraticHarmonic n) := by
    rw [quadraticHarmonic_def, ← Finset.sum_neg_distrib]
    refine Rat.QModEq.sum (Finset.range n) fun i hi ↦ ?_
    have hiLt : i < n := Finset.mem_range.mp hi
    rw [show 2 * n - i = p - (i + 1) by omega]
    have hNeL : (i + 1) * (p - (i + 1)) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hNeR : (i + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have hCopL : ((i + 1) * (p - (i + 1))).Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm.mul_left
      (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm
    have hCopR : ((i + 1) ^ 2).Coprime p :=
      ((hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_left 2
    have hIntPosR : Rat.IsModIntegral p ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) := by
      rw [show ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) = (1 : ℚ) / (((i + 1) ^ 2 : ℕ) : ℚ) by push_cast; ring]
      exact (Rat.isModIntegral_one p).div_natCast hNeR hCopR
    have hIntL : Rat.IsModIntegral p ((((i + 1) * (p - (i + 1)) : ℕ) : ℚ)⁻¹) := by
      rw [show ((((i + 1) * (p - (i + 1)) : ℕ) : ℚ)⁻¹) =
        (1 : ℚ) / (((i + 1) * (p - (i + 1)) : ℕ) : ℚ) by ring]
      exact (Rat.isModIntegral_one p).div_natCast hNeL hCopL
    rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntPosR.neg,
      Rat.zmodOf_natCast_inv hNeL hCopL]
    have hNegZ : Rat.zmodOf p (-((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹)) =
        -((((i + 1 : ℕ) : ZMod p) ^ 2)⁻¹) := by
      have hAdd0 := (Rat.zmodOf_add hIntPosR.neg hIntPosR).symm
      have hRVal : Rat.zmodOf p ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) = (((i + 1 : ℕ) : ZMod p) ^ 2)⁻¹ := by
        rw [show ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) = ((((i + 1) ^ 2 : ℕ) : ℚ))⁻¹ by push_cast; rfl,
          Rat.zmodOf_natCast_inv hNeR hCopR, Nat.cast_pow]
      rw [neg_add_cancel, show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero,
        hRVal] at hAdd0
      exact eq_neg_of_add_eq_zero_left hAdd0
    rw [hNegZ, Nat.cast_mul, Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod p) p, zero_sub,
      mul_neg, ← sq, inv_neg]
  have hZero : Rat.QModEq p (∑ i ∈ Finset.range n, (((i + 1) * (2 * n - i) : ℕ) : ℚ)⁻¹) 0 :=
    hPairSum.trans ((quadraticHarmonic_half_pred_prime_modEq_zero hp5).neg.congr rfl (by ring))
  have hZero1 : Rat.QModEq (p ^ 1)
      (∑ i ∈ Finset.range n, (((i + 1) * (2 * n - i) : ℕ) : ℚ)⁻¹) 0 := by
    rwa [pow_one]
  have hScaled := hZero1.mul_prime_pow_modulus (k := 1) (m := 1) (le_refl 1)
  exact hScaled.congr (by ring) (by ring)

/-- Product formula $\binom{a + k}{k} = \prod_{i=0}^{k-1} (1 + \frac{a}{i + 1})$ in $\mathbb{Q}$. -/
theorem choose_add_eq_prod_range (a k : ℕ) :
    ((a + k).choose k : ℚ) = ∏ i ∈ Finset.range k, (1 + (a : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hStepNat : ((a + k) + 1) * (a + k).choose k = (a + (k + 1)).choose (k + 1) * (k + 1) := by
      simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (a + k) k
    have hStepQ : ((a + (k + 1)).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        (((a + k) + 1 : ℕ) : ℚ) * ((a + k).choose k : ℚ) := by exact_mod_cast hStepNat.symm
    have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.prod_range_succ, ← ih]
    apply mul_right_cancel₀ hk0
    rw [hStepQ]
    push_cast
    field_simp [hk0]
    ring

/-- **Wolstenholme's binomial congruence**: for any prime $p \ge 5$,
$\binom{2p - 1}{p - 1} \equiv 1 \pmod{p^3}$. -/
theorem wolstenholme_choose_modEq {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq (p ^ 3) (((2 * p - 1).choose (p - 1) : ℕ) : ℚ) 1 := by
  have hAdd : p + (p - 1) = 2 * p - 1 := by omega
  rw [← hAdd, choose_add_eq_prod_range p (p - 1)]
  have hp2 : (2 : ℕ).Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm
  have haInt : ∀ i ∈ Finset.range (p - 1), Rat.IsModIntegral p (((i + 1 : ℕ) : ℚ)⁻¹) := by
    intro i hi
    have hiLt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
    have hCop : (i + 1).Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm
    simpa using (Rat.isModIntegral_one p).div_natCast (by omega) hCop
  refine (Rat.qModEq_prod_one_add_mul_prime_cube hp2 (Finset.range (p - 1)) _ haInt).trans ?_
  have hSum1 : (∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ℚ)⁻¹)) = harmonic (p - 1) := rfl
  have hSum2 : (∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ℚ)⁻¹) ^ 2) =
      quadraticHarmonic (p - 1) := by
    rw [quadraticHarmonic_def]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hSum1, hSum2]
  have hHalf3 : Rat.IsModIntegral (p ^ 3) (1 / 2 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p ^ 3) (k := 1) 1 (hp2.pow_right 3)).congr (by norm_num)
  have hH1 : Rat.QModEq (p ^ 3) ((p : ℚ) * harmonic (p - 1)) 0 :=
    ((wolstenholme_harmonic_pred_prime_modEq_zero hp5).mul_prime_pow_modulus (k := 1) (m := 2)
      (by omega)).congr (by ring) (by ring)
  have hH1Sq : Rat.QModEq (p ^ 3) ((1 / 2 : ℚ) * (p : ℚ) ^ 2 * harmonic (p - 1) ^ 2) 0 := by
    have hHInt : Rat.IsModIntegral p (harmonic (p - 1)) :=
      isModIntegral_harmonic_of_lt hp.out (by omega)
    have hFactor : Rat.IsModIntegral (p ^ 3) ((1 / 2 : ℚ) * (p : ℚ) * harmonic (p - 1)) :=
      (hHalf3.mul (Rat.isModIntegral_natCast _ p)).mul (hHInt.pow_right 3)
    exact (hH1.mul_left hFactor).congr (by ring) (by ring)
  have hH2 : Rat.QModEq (p ^ 3) ((1 / 2 : ℚ) * (p : ℚ) ^ 2 * quadraticHarmonic (p - 1)) 0 := by
    have hQ1 : Rat.QModEq (p ^ 1) (quadraticHarmonic (p - 1)) 0 := by
      rw [pow_one]; exact quadraticHarmonic_pred_prime_modEq_zero hp5
    have hScaled := hQ1.mul_prime_pow_modulus (k := 2) (m := 1) (le_refl 1)
    exact (hScaled.mul_left hHalf3).congr (by ring) (by ring)
  have hDiff : Rat.QModEq (p ^ 3)
      ((1 / 2 : ℚ) * (p : ℚ) ^ 2 * (harmonic (p - 1) ^ 2 - quadraticHarmonic (p - 1))) 0 :=
    (hH1Sq.sub hH2).congr (by ring) (by ring)
  exact (((Rat.QModEq.refl (p ^ 3) 1).add hH1).add hDiff).congr (by ring) (by ring)

/-- Sharpness of Wolstenholme's prime threshold $p \ge 5$: at $p = 3$,
$\binom{2 \cdot 3 - 1}{3 - 1} = 10 \equiv 1 \pmod{3^2}$ holds modulo $3^2$, while failing modulo
$3^3 = 27$. -/
theorem wolstenholme_choose_three :
    Rat.QModEq (3 ^ 2) (((2 * 3 - 1).choose (3 - 1) : ℕ) : ℚ) 1 ∧
      ¬ Rat.QModEq (3 ^ 3) (((2 * 3 - 1).choose (3 - 1) : ℕ) : ℚ) 1 := by
  have hChoose : (2 * 3 - 1).choose (3 - 1) = 10 := by decide
  rw [hChoose]
  norm_num [Rat.qModEq_iff]

/-! ### Lehmer's Congruences and Fermat Quotients -/

/-- Alternating product formula $\binom{N - 1}{r} = (-1)^r \prod_{j=0}^{r-1} (1 - \frac{N}{j + 1})$
for $r < N$. -/
theorem choose_sub_one_eq_neg_one_pow_mul_prod {N r : ℕ} (hr : r < N) :
    (((N - 1).choose r : ℕ) : ℚ) =
      (-1 : ℚ) ^ r * ∏ j ∈ Finset.range r, (1 - (N : ℚ) * ((j + 1 : ℕ) : ℚ)⁻¹) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hStepNat : (N - 1 - r) * (N - 1).choose r = (N - 1).choose (r + 1) * (r + 1) := by
      have hFac1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ N - 1 by omega)
      have hFac2 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ N - 1 by omega)
      have hSplit1 : (N - 1 - r).factorial = (N - 1 - r) * (N - 1 - (r + 1)).factorial := by
        rcases h : N - 1 - r with _ | t
        · omega
        · rw [show N - 1 - (r + 1) = t by omega, Nat.factorial_succ]
      rw [hSplit1] at hFac1
      have hFacEq : (N - 1).choose (r + 1) * (r + 1) * r.factorial *
            (N - 1 - (r + 1)).factorial =
          (N - 1 - r) * (N - 1).choose r * r.factorial * (N - 1 - (r + 1)).factorial := by
        calc (N - 1).choose (r + 1) * (r + 1) * r.factorial * (N - 1 - (r + 1)).factorial
            = (N - 1).choose (r + 1) * (r + 1).factorial * (N - 1 - (r + 1)).factorial := by
                rw [Nat.factorial_succ]; ring
          _ = (N - 1).factorial := hFac2
          _ = (N - 1).choose r * r.factorial * ((N - 1 - r) * (N - 1 - (r + 1)).factorial) :=
                hFac1.symm
          _ = (N - 1 - r) * (N - 1).choose r * r.factorial * (N - 1 - (r + 1)).factorial := by
                ring
      have hCancel1 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hFacEq
      exact (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hCancel1).symm
    have hStepQ : (((N - 1).choose (r + 1) : ℕ) : ℚ) * ((r + 1 : ℕ) : ℚ) =
        ((N - 1 - r : ℕ) : ℚ) * (((N - 1).choose r : ℕ) : ℚ) := by exact_mod_cast hStepNat.symm
    have hr0 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.prod_range_succ, pow_succ, ← mul_assoc, mul_right_comm ((-1 : ℚ) ^ r),
      ← ih (by omega)]
    apply mul_right_cancel₀ hr0
    rw [hStepQ]
    have hSubCast : ((N - 1 - r : ℕ) : ℚ) = (N : ℚ) - ((r + 1 : ℕ) : ℚ) := by
      have hNat : (N - 1 - r) + (r + 1) = N := by omega
      have hQ : ((N - 1 - r : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast hNat
      linarith
    rw [hSubCast]
    field_simp [hr0]
    ring

/-- Alternating harmonic sum identity
$\sum_{i=0}^{2n-1} \frac{(-1)^i}{i + 1} = H_{2n} - H_n$. -/
theorem sum_alternating_inv_two_mul (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n), (-1 : ℚ) ^ i * ((i + 1 : ℕ) : ℚ)⁻¹) =
      harmonic (2 * n) - harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, harmonic_succ (2 * n + 1), harmonic_succ (2 * n), harmonic_succ n]
    have hEven : (-1 : ℚ) ^ (2 * n) = 1 := by simp [pow_mul]
    have hOdd : (-1 : ℚ) ^ (2 * n + 1) = -1 := by rw [pow_succ, hEven, mul_neg_one]
    rw [hEven, hOdd]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ((2 * n + 1 + 1 : ℕ) : ℚ) = 2 * ((n + 1 : ℕ) : ℚ) by push_cast; ring]
    field_simp [hn1]
    ring

/-- Congruence modulo $p^3$ for $\binom{mp}{i + 1}$ when $0 \le i < p - 1$ and $m \ge 1$:
$$\binom{mp}{i + 1} \equiv (-1)^i \frac{mp}{i + 1} - (-1)^i \frac{m^2 p^2 H_i}{i + 1}
  \pmod{p^3}.$$ -/
theorem choose_mul_prime_modEq_cube {p m i : ℕ} [hp : Fact p.Prime] (hm : 1 ≤ m)
    (hi : i < p - 1) :
    Rat.QModEq (p ^ 3) (((m * p).choose (i + 1) : ℕ) : ℚ)
      ((-1 : ℚ) ^ i * (m : ℚ) * (p : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹ -
        (-1 : ℚ) ^ i * (m : ℚ) ^ 2 * (p : ℚ) ^ 2 * (((i + 1 : ℕ) : ℚ)⁻¹ * harmonic i)) := by
  have hiLtMp : i < m * p := by
    have : p ≤ m * p := Nat.le_mul_of_pos_left p hm; omega
  have hStepNat : (m * p) * (m * p - 1).choose i = (m * p).choose (i + 1) * (i + 1) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ m * p by omega)] using
      Nat.add_one_mul_choose_eq (m * p - 1) i
  have hi0 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEqChoose : (((m * p).choose (i + 1) : ℕ) : ℚ) =
      (p : ℚ) * ((m : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹ * (((m * p - 1).choose i : ℕ) : ℚ)) := by
    apply mul_right_cancel₀ hi0
    have hQ : (((m * p).choose (i + 1) : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ) =
        ((m * p : ℕ) : ℚ) * (((m * p - 1).choose i : ℕ) : ℚ) := by exact_mod_cast hStepNat.symm
    rw [hQ, Nat.cast_mul]; field_simp [hi0]
  rw [hEqChoose, choose_sub_one_eq_neg_one_pow_mul_prod hiLtMp]
  have hRewriteProd : (∏ j ∈ Finset.range i, (1 - ((m * p : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)⁻¹)) =
      ∏ j ∈ Finset.range i, (1 + (p : ℚ) * (-(m : ℚ) * ((j + 1 : ℕ) : ℚ)⁻¹)) := by
    refine Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  rw [hRewriteProd]
  have haInt : ∀ j ∈ Finset.range i, Rat.IsModIntegral p (-(m : ℚ) * ((j + 1 : ℕ) : ℚ)⁻¹) := by
    intro j hj
    have hjLt : j + 1 < p := by have := Finset.mem_range.mp hj; omega
    have hCop : (j + 1).Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm
    exact (Rat.isModIntegral_natCast p m).neg.mul
      (by simpa using (Rat.isModIntegral_one p).div_natCast (by omega) hCop)
  have hProdMod := Rat.qModEq_prod_one_add_mul_prime_sq (Finset.range i) _ haInt
  have hSumEq : (∑ j ∈ Finset.range i, (-(m : ℚ) * ((j + 1 : ℕ) : ℚ)⁻¹)) =
      -(m : ℚ) * harmonic i := by
    unfold harmonic; rw [Finset.mul_sum]
  rw [hSumEq] at hProdMod
  have hCopI : (i + 1).Coprime (p ^ 2) :=
    ((hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_right 2
  have hCoefInt : Rat.IsModIntegral (p ^ 2)
      ((m : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹ * (-1 : ℚ) ^ i) := by
    refine ((Rat.isModIntegral_natCast (p ^ 2) m).mul ?_).mul
      ((Rat.isModIntegral_one (p ^ 2)).neg.pow i)
    simpa using (Rat.isModIntegral_one (p ^ 2)).div_natCast (by omega) hCopI
  have hScaled := (hProdMod.mul_left hCoefInt).mul_prime_pow_modulus (k := 1) (m := 2) (by omega)
  exact hScaled.congr (by ring) (by ring)

/-- Auxiliary binomial expansion modulo $p^3$ for $\sum_{i=0}^{p-2} \binom{mp}{i+1}$ ($m \ge 1$,
$p \ge 5$). -/
theorem sum_choose_mul_prime_modEq_cube {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hm : 1 ≤ m) :
    Rat.QModEq (p ^ 3)
      (∑ i ∈ Finset.range (p - 1), (((m * p).choose (i + 1) : ℕ) : ℚ))
      (-(m : ℚ) * (p : ℚ) * harmonic ((p - 1) / 2) -
        (m : ℚ) ^ 2 * (p : ℚ) ^ 2 *
          ∑ i ∈ Finset.range (p - 1), (-1 : ℚ) ^ i * (((i + 1 : ℕ) : ℚ)⁻¹ * harmonic i)) := by
  set n := (p - 1) / 2
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hpEq : p - 1 = 2 * n := by omega
  have hAltMod : Rat.QModEq (p ^ 3)
      ((p : ℚ) * ∑ i ∈ Finset.range (p - 1), (-1 : ℚ) ^ i * ((i + 1 : ℕ) : ℚ)⁻¹)
      (-(p : ℚ) * harmonic n) := by
    rw [hpEq, sum_alternating_inv_two_mul, ← hpEq]
    have hDiff : Rat.QModEq (p ^ 2) (harmonic (p - 1) - harmonic n) (-harmonic n) :=
      ((wolstenholme_harmonic_pred_prime_modEq_zero hp5).sub
        (Rat.QModEq.refl (p ^ 2) (harmonic n))).congr
        rfl (by ring)
    exact (hDiff.mul_prime_pow_modulus (k := 1) (m := 2) (by omega)).congr (by ring) (by ring)
  have hTerm := Rat.QModEq.sum (Finset.range (p - 1)) fun i hi ↦
    choose_mul_prime_modEq_cube (p := p) (m := m) hm (Finset.mem_range.mp hi)
  refine hTerm.trans ?_
  set S : ℚ := ∑ i ∈ Finset.range (p - 1), (-1 : ℚ) ^ i * (((i + 1 : ℕ) : ℚ)⁻¹ * harmonic i)
  have hLin : (∑ i ∈ Finset.range (p - 1),
      ((-1 : ℚ) ^ i * (m : ℚ) * (p : ℚ) * ((i + 1 : ℕ) : ℚ)⁻¹ -
        (-1 : ℚ) ^ i * (m : ℚ) ^ 2 * (p : ℚ) ^ 2 * (((i + 1 : ℕ) : ℚ)⁻¹ * harmonic i))) =
      (m : ℚ) * ((p : ℚ) * ∑ i ∈ Finset.range (p - 1), (-1 : ℚ) ^ i * ((i + 1 : ℕ) : ℚ)⁻¹) -
        (m : ℚ) ^ 2 * (p : ℚ) ^ 2 * S := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum, S]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLin]
  have hmAlt := hAltMod.mul_left (Rat.isModIntegral_natCast (p ^ 3) m)
  exact (hmAlt.sub (Rat.QModEq.refl (p ^ 3) ((m : ℚ) ^ 2 * (p : ℚ) ^ 2 * S))).congr rfl (by ring)

/-- Symmetric splitting of $2^{2p} = \sum_{k=0}^{2p} \binom{2p}{k}$ around the central term
$\binom{2p}{p}$. -/
theorem two_pow_two_mul_eq_add_choose_sum {p : ℕ} (hp1 : 1 ≤ p) :
    ((2 : ℚ) ^ (2 * p)) =
      2 + (((2 * p).choose p : ℕ) : ℚ) +
        2 * ∑ i ∈ Finset.range (p - 1), (((2 * p).choose (i + 1) : ℕ) : ℚ) := by
  have hBin := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_range_choose (2 * p)).symm
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum,
    show 2 * p + 1 = p + (p + 1) by omega, Finset.sum_range_add] at hBin
  rcases p with _ | m
  · omega
  · have hLeft : (∑ x ∈ Finset.range (m + 1), (((2 * (m + 1)).choose x : ℕ) : ℚ)) =
        1 + ∑ i ∈ Finset.range m, (((2 * (m + 1)).choose (i + 1) : ℕ) : ℚ) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, add_comm]
    have hRight : (∑ x ∈ Finset.range (m + 1 + 1), (((2 * (m + 1)).choose (m + 1 + x) : ℕ) : ℚ)) =
        (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) +
          (∑ i ∈ Finset.range m, (((2 * (m + 1)).choose (i + 1) : ℕ) : ℚ)) + 1 := by
      rw [Finset.sum_range_succ, show m + 1 + (m + 1) = 2 * (m + 1) by omega, Nat.choose_self,
        Nat.cast_one]
      congr 1
      rw [Finset.sum_range_succ', add_zero, add_comm _ (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ)]
      congr 1
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiLt : i < m := Finset.mem_range.mp hi
      have hSym := Nat.choose_symm (n := 2 * (m + 1)) (k := i + 1) (by omega)
      rw [show 2 * (m + 1) - (i + 1) = m + 1 + (m - 1 - i + 1) by omega] at hSym
      exact_mod_cast hSym
    rw [Nat.add_sub_cancel, hBin, hLeft, hRight]
    ring

/-- **Lehmer's congruence for $2^{p-1}$ modulo $p^3$**: for every odd prime $p > 2$ and
$n = (p - 1) / 2$,
$$2^{p - 1} \equiv 1 - \frac{1}{2} p H_n + \frac{1}{8} p^2 H_n^2 \pmod{p^3}.$$ -/
theorem two_pow_pred_prime_modEq_harmonic {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Rat.QModEq (p ^ 3) ((2 : ℚ) ^ (p - 1))
      (1 - (1 / 2 : ℚ) * (p : ℚ) * harmonic ((p - 1) / 2) +
        (1 / 8 : ℚ) * (p : ℚ) ^ 2 * harmonic ((p - 1) / 2) ^ 2) := by
  rcases eq_or_ne p 3 with rfl | hpNe3
  · norm_num [harmonic, Finset.sum_range_one, Rat.qModEq_iff]
  · have hp5 : 5 ≤ p := by
      have hpOdd := hp.out.eq_two_or_odd.resolve_left (by omega); omega
    set n := (p - 1) / 2
    have hCop2 : (2 : ℕ).Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd; omega).symm
    set S : ℚ := ∑ i ∈ Finset.range (p - 1),
      (-1 : ℚ) ^ i * (((i + 1 : ℕ) : ℚ)⁻¹ * harmonic i)
    have hSInt : Rat.IsModIntegral p S := by
      refine Rat.isModIntegral_sum (Finset.range (p - 1)) _ fun i hi ↦ ?_
      have hiLt : i + 1 < p := by have := Finset.mem_range.mp hi; omega
      have hCopI : (i + 1).Coprime p :=
        (hp.out.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := Nat.le_of_dvd (by omega) hd; omega).symm
      have hInvI : Rat.IsModIntegral p (((i + 1 : ℕ) : ℚ)⁻¹) :=
        ((Rat.isModIntegral_one p).div_natCast (by omega) hCopI).congr (one_div _)
      exact ((Rat.isModIntegral_one p).neg.pow i).mul
        (hInvI.mul (isModIntegral_harmonic_of_lt hp.out (by omega)))
    have hHnInt : Rat.IsModIntegral p (harmonic n) :=
      isModIntegral_harmonic_of_lt hp.out (by omega)
    have h2pSplit : ((2 : ℚ) ^ p) =
        2 + ∑ i ∈ Finset.range (p - 1), ((p.choose (i + 1) : ℕ) : ℚ) := by
      have hBin := congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_range_choose p).symm
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] at hBin
      rcases p with _ | m
      · omega
      · rw [hBin, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
          Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, Nat.add_sub_cancel]
        ring
    have h2pMod : Rat.QModEq (p ^ 3) ((2 : ℚ) ^ p)
        (2 - (p : ℚ) * harmonic n - (p : ℚ) ^ 2 * S) := by
      rw [h2pSplit]
      have h1 := sum_choose_mul_prime_modEq_cube (p := p) (m := 1) hp5 (le_refl 1)
      exact ((Rat.QModEq.refl (p ^ 3) 2).add h1).congr (by simp only [one_mul])
        (by dsimp only [n, S]; push_cast; ring)
    have hCenterChoose : Rat.QModEq (p ^ 3) (((2 * p).choose p : ℕ) : ℚ) 2 := by
      have hNat : 2 * p * (2 * p - 1).choose (p - 1) = (2 * p).choose p * p := by
        have h := Nat.add_one_mul_choose_eq (2 * p - 1) (p - 1)
        rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
      have hEq : (((2 * p).choose p : ℕ) : ℚ) = 2 * (((2 * p - 1).choose (p - 1) : ℕ) : ℚ) := by
        apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ) ≠ 0)
        have hQ : (((2 * p).choose p : ℕ) : ℚ) * (p : ℚ) =
            ((2 * p : ℕ) : ℚ) * (((2 * p - 1).choose (p - 1) : ℕ) : ℚ) := by
          exact_mod_cast hNat.symm
        rw [hQ, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hEq]
      exact ((wolstenholme_choose_modEq hp5).mul_left
        (Rat.isModIntegral_natCast (p ^ 3) 2)).congr (by push_cast; rfl) (by norm_num)
    have h2p2Direct : Rat.QModEq (p ^ 3) ((2 : ℚ) ^ (2 * p))
        (4 - 4 * (p : ℚ) * harmonic n - 8 * (p : ℚ) ^ 2 * S) := by
      rw [two_pow_two_mul_eq_add_choose_sum (by omega)]
      have h2 := sum_choose_mul_prime_modEq_cube (p := p) (m := 2) hp5 (by omega)
      have hMid := ((Rat.QModEq.refl (p ^ 3) 2).add hCenterChoose).add
        (h2.mul_left (Rat.isModIntegral_natCast (p ^ 3) 2))
      exact hMid.congr (by push_cast; rfl) (by dsimp only [n, S]; push_cast; ring)
    have h2pSq : Rat.QModEq (p ^ 3) ((2 : ℚ) ^ (2 * p))
        (4 - 4 * (p : ℚ) * harmonic n + (p : ℚ) ^ 2 * harmonic n ^ 2 - 4 * (p : ℚ) ^ 2 * S) := by
      rw [pow_mul']
      have h2Int : Rat.IsModIntegral (p ^ 3) (2 : ℚ) :=
        (Rat.isModIntegral_natCast (p ^ 3) 2).congr (by norm_num)
      refine (h2pMod.pow (h2Int.pow p) 2).trans ?_
      have hTailInt : Rat.IsModIntegral p (2 * harmonic n * S + (p : ℚ) * S ^ 2) :=
        (((Rat.isModIntegral_natCast p 2).mul hHnInt).mul hSInt).add
          ((Rat.isModIntegral_natCast p p).mul (hSInt.pow 2))
      exact ((Rat.QModEq.refl (p ^ 3)
        (4 - 4 * (p : ℚ) * harmonic n + (p : ℚ) ^ 2 * harmonic n ^ 2 -
          4 * (p : ℚ) ^ 2 * S)).add
        (Rat.qModEq_mul_prime_pow_zero hTailInt (le_refl 3))).congr (by ring) (by ring)
    have hDiffZero : Rat.QModEq (p ^ 3)
        ((p : ℚ) ^ 2 * harmonic n ^ 2 + 4 * (p : ℚ) ^ 2 * S) 0 :=
      ((h2pSq.symm.trans h2p2Direct).sub (Rat.QModEq.refl (p ^ 3)
        (4 - 4 * (p : ℚ) * harmonic n - 8 * (p : ℚ) ^ 2 * S))).congr (by ring) (by ring)
    have hQuarterInt : Rat.IsModIntegral (p ^ 3) (-(1 / 4 : ℚ)) :=
      (Rat.isModIntegral_div_two_pow (M := p ^ 3) (k := 2) (-1) (hCop2.pow_right 3)).congr
        (by norm_num)
    have hNegPS : Rat.QModEq (p ^ 3) (-(p : ℚ) ^ 2 * S)
        ((1 / 4 : ℚ) * (p : ℚ) ^ 2 * harmonic n ^ 2) :=
      ((hDiffZero.mul_left hQuarterInt).add
        (Rat.QModEq.refl (p ^ 3) ((1 / 4 : ℚ) * (p : ℚ) ^ 2 * harmonic n ^ 2))).congr
        (by ring) (by ring)
    have h2pFinal : Rat.QModEq (p ^ 3) ((2 : ℚ) ^ p)
        (2 - (p : ℚ) * harmonic n + (1 / 4 : ℚ) * (p : ℚ) ^ 2 * harmonic n ^ 2) :=
      h2pMod.trans (((Rat.QModEq.refl (p ^ 3) (2 - (p : ℚ) * harmonic n)).add hNegPS).congr
        (by ring) (by ring))
    have hHalfInt3 : Rat.IsModIntegral (p ^ 3) (1 / 2 : ℚ) :=
      (Rat.isModIntegral_div_two_pow (M := p ^ 3) (k := 1) 1 (hCop2.pow_right 3)).congr
        (by norm_num)
    have hPowPred : (1 / 2 : ℚ) * (2 : ℚ) ^ p = (2 : ℚ) ^ (p - 1) := by
      rcases p with _ | m
      · omega
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    exact (h2pFinal.mul_left hHalfInt3).congr hPowPred (by ring)

end NumberTheory
