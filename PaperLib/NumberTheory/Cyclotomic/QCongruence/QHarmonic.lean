module

public import PaperLib.NumberTheory.Cyclotomic.QCongruence.Basic

import PaperLib.NumberTheory.Cyclotomic.QCongruence.Wolstenholme
import PaperLib.RingTheory.HabiroRing.Cyclotomic

/-!
# $q$-Harmonic Congruences, Cyclotomic Taylor Expansions, and Full $q$-Lucas

This module extends `PaperLib.NumberTheory.Cyclotomic.QCongruence.Basic` and
`PaperLib.NumberTheory.Cyclotomic.QCongruence.Wolstenholme` with four reusable components for
rational $q$-congruences over polynomial rings and $\mathbb{Z}(X)$:

1. **Coprime-modulus Chinese remainder lifting and integer-power congruence**
   **(`PaperLib.RatFunc`)**: combining `PaperLib.RatFunc.IsQCongruentZero` and
   `PaperLib.RatFunc.QModEq` across relatively prime moduli (and finite pairwise relatively prime
   families), transporting local invertibility across `PaperLib.RatFunc.QModEq` modulo a non-unit,
   and lifting `PaperLib.RatFunc.QModEq` to reciprocals and arbitrary integer powers.
2. **Shi--Pan $q$-harmonic series congruences (`PaperLib.RatFunc`)**: pairing
   $j \leftrightarrow n - j$ together with
   `PaperLib.RatFunc.qModEq_sum_X_pow_div_one_sub_X_pow_sq` establishes
   $\sum_{j=1}^{n-1} (1 - X^j)^{-1} \equiv (n-1)/2 + (n^2-1)(1 - X^n)/24 \pmod{\Phi_n(X)^2}$
   and $\sum_{j = 1}^{n - 1} (1 - X^j)^{-2} \equiv -(n - 1)(n - 5)/12 \pmod{\Phi_n(X)}$
   for all $n \ge 1$.
3. **Cyclotomic Taylor expansions of $X^{s n}$ (`PaperLib.RatFunc`)**: for every $n \ge 1$ and
   every $s \in \mathbb{Z}$, $X^{s n} \equiv 1 - s(1 - X^n) \pmod{\Phi_n(X)^2}$ and
   $X^{s n} \equiv 1 - s(1 - X^n) + \frac{s(s - 1)}{2}(1 - X^n)^2 \pmod{\Phi_n(X)^3}$.
4. **Full $q$-Lucas congruence (`PaperLib.QAnalogue`)**: for every $d \ge 1$ and
   $a, b, c, e \in \mathbb{N}$ with $b < d$ and $e < d$,
   $\Phi_d(X) \mid \binom{a d + b}{c d + e}_X - \binom{a}{c}\binom{b}{e}_X$ in $\mathbb{Z}[X]$,
   together with its rational congruence form in $\mathbb{Z}(X)$.

## Main declarations

- `PaperLib.RatFunc.IsQCongruentZero.mul_modulus`, `PaperLib.RatFunc.QModEq.mul_modulus`,
  `PaperLib.RatFunc.IsQCongruentZero.prod_modulus`, `PaperLib.RatFunc.QModEq.prod_modulus`,
  `PaperLib.RatFunc.IsQLocalAt.inv_of_qModEq`, `PaperLib.RatFunc.QModEq.inv`,
  `PaperLib.RatFunc.QModEq.zpow`
- `PaperLib.RatFunc.qModEq_sum_inv_one_sub_X_pow_cyclotomic_sq`,
  `PaperLib.RatFunc.qModEq_sum_inv_one_sub_X_pow_cyclotomic`,
  `PaperLib.RatFunc.qModEq_sum_inv_one_sub_X_pow_sq_cyclotomic`
- `PaperLib.RatFunc.qModEq_X_zpow_mul_cyclotomic_sq`,
  `PaperLib.RatFunc.qModEq_X_zpow_mul_cyclotomic_cube`
- `PaperLib.QAnalogue.cyclotomic_dvd_polyQBinom_of_not_dvd`,
  `PaperLib.QAnalogue.cyclotomic_dvd_polyQBinom_add_sub_choose_mul`,
  `PaperLib.QAnalogue.qModEq_polyQBinom_add_cyclotomic`
-/

public section

namespace PaperLib.RatFunc

section CoprimeAndZPow
open scoped _root_.Polynomial _root_.RatFunc
open _root_.RatFunc

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

omit [UniqueFactorizationMonoid R] in
private lemma isRelPrime_div_gcd_local {d a b a' b' : R[X]} (hd : d ≠ 0)
    (ha : a = d * a') (hb : b = d * b')
    (hgcd : ∀ e : R[X], e ∣ a → e ∣ b → e ∣ d) : IsRelPrime a' b' := by
  intro e hea heb
  have h1 : d * e ∣ a := ha ▸ mul_dvd_mul_left d hea
  have h2 : d * e ∣ b := hb ▸ mul_dvd_mul_left d heb
  obtain ⟨k, hk⟩ := hgcd (d * e) h1 h2
  have hk' : d * (e * k) = d * 1 := by linear_combination -hk
  exact isUnit_iff_exists_inv.mpr ⟨k, mul_left_cancel₀ hd hk'⟩

/-- Chinese remainder lifting for `PaperLib.RatFunc.IsQCongruentZero`: if $P_1, P_2 \in R[X]$ are
relatively prime and $f \equiv 0 \pmod{P_1}$ and $f \equiv 0 \pmod{P_2}$, then
$f \equiv 0 \pmod{P_1 P_2}$. -/
theorem IsQCongruentZero.mul_modulus {P₁ P₂ : R[X]} (hP : IsRelPrime P₁ P₂) {f : R⟮X⟯}
    (h₁ : IsQCongruentZero P₁ f) (h₂ : IsQCongruentZero P₂ f) :
    IsQCongruentZero (P₁ * P₂) f := by
  classical
  rcases h₁ with ⟨A₁, A₂, hA₂, hfA, hP₁A₁, hrelA⟩
  rcases h₂ with ⟨B₁, B₂, hB₂, hfB, hP₂B₁, hrelB⟩
  let _ : GCDMonoid R[X] := UniqueFactorizationMonoid.toGCDMonoid R[X]
  set d : R[X] := GCDMonoid.gcd A₁ A₂
  have hd0 : d ≠ 0 := fun hd ↦ hA₂ (zero_dvd_iff.mp (hd ▸ GCDMonoid.gcd_dvd_right A₁ A₂))
  obtain ⟨A₁', hA₁'⟩ : d ∣ A₁ := GCDMonoid.gcd_dvd_left A₁ A₂
  obtain ⟨A₂', hA₂'⟩ : d ∣ A₂ := GCDMonoid.gcd_dvd_right A₁ A₂
  have hA₂'0 : A₂' ≠ 0 := fun h0 ↦ hA₂ (by rw [hA₂', h0, mul_zero])
  have hrel12 : IsRelPrime A₁' A₂' :=
    isRelPrime_div_gcd_local hd0 hA₁' hA₂' (fun _ h1 h2 ↦ GCDMonoid.dvd_gcd h1 h2)
  have hfA' : f = algebraMap R[X] R⟮X⟯ A₁' / algebraMap R[X] R⟮X⟯ A₂' := by
    rw [hfA, hA₁', hA₂', map_mul, map_mul,
      mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hd0)]
  have hCross : A₁' * B₂ = B₁ * A₂' := RatFunc.algebraMap_injective R <| by
    rw [map_mul, map_mul]
    have h := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hA₂'0)
      (RatFunc.algebraMap_ne_zero hB₂)).mp (hfA'.symm.trans hfB)
    simpa [mul_comm] using h
  have hP₁A₁' : P₁ ∣ A₁' :=
    (hrelA.of_dvd_left ⟨A₂', hA₂'⟩).symm.dvd_of_dvd_mul_left (hA₁' ▸ hP₁A₁)
  have hP₂A₁' : P₂ ∣ A₁' := by
    have hdvd : P₂ ∣ A₁' * B₂ := hCross ▸ dvd_mul_of_dvd_left hP₂B₁ A₂'
    exact hrelB.symm.dvd_of_dvd_mul_right hdvd
  have hP₁₂A₁' : P₁ * P₂ ∣ A₁' := hP.mul_dvd hP₁A₁' hP₂A₁'
  have hA₂'DvdB₂ : A₂' ∣ B₂ :=
    hrel12.symm.dvd_of_dvd_mul_left ⟨B₁, by linear_combination hCross⟩
  have hrelA'₁ : IsRelPrime A₂' P₁ := hrelA.of_dvd_left ⟨d, by rw [hA₂', mul_comm]⟩
  have hrelA'₂ : IsRelPrime A₂' P₂ := hrelB.of_dvd_left hA₂'DvdB₂
  exact ⟨A₁', A₂', hA₂'0, hfA', hP₁₂A₁', hrelA'₁.mul_right hrelA'₂⟩

/-- Chinese remainder lifting for `PaperLib.RatFunc.QModEq` across relatively prime moduli. -/
theorem QModEq.mul_modulus {P₁ P₂ : R[X]} (hP : IsRelPrime P₁ P₂) {f g : R⟮X⟯}
    (h₁ : QModEq P₁ f g) (h₂ : QModEq P₂ f g) : QModEq (P₁ * P₂) f g :=
  IsQCongruentZero.mul_modulus hP h₁ h₂

/-- Chinese remainder lifting for `PaperLib.RatFunc.IsQCongruentZero` across a finite family of
pairwise relatively prime moduli. -/
theorem IsQCongruentZero.prod_modulus {ι : Type*} (s : Finset ι) (P : ι → R[X]) {f : R⟮X⟯}
    (hpair : (s : Set ι).Pairwise fun i j ↦ IsRelPrime (P i) (P j))
    (hf : ∀ i ∈ s, IsQCongruentZero (P i) f) :
    IsQCongruentZero (∏ i ∈ s, P i) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    obtain ⟨A₁, A₂, hA₂mem, hEq⟩ := IsFractionRing.div_surjective (A := R[X]) f
    have hA₂ : A₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hA₂mem
    exact ⟨A₁, A₂, hA₂, hEq.symm, one_dvd _, isRelPrime_one_right⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hrel : IsRelPrime (P a) (∏ i ∈ s, P i) :=
      IsRelPrime.prod_right fun i hi ↦
        hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun hEq ↦ ha (hEq ▸ hi))
    have hpair' : (s : Set ι).Pairwise fun i j ↦ IsRelPrime (P i) (P j) :=
      hpair.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    exact IsQCongruentZero.mul_modulus hrel (hf a (Finset.mem_insert_self a s))
      (ih hpair' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Chinese remainder lifting for `PaperLib.RatFunc.QModEq` across a finite family of pairwise
relatively prime moduli. -/
theorem QModEq.prod_modulus {ι : Type*} (s : Finset ι) (P : ι → R[X]) {f g : R⟮X⟯}
    (hpair : (s : Set ι).Pairwise fun i j ↦ IsRelPrime (P i) (P j))
    (hfg : ∀ i ∈ s, QModEq (P i) f g) :
    QModEq (∏ i ∈ s, P i) f g :=
  IsQCongruentZero.prod_modulus s P hpair hfg

/-- Transporting local invertibility across `PaperLib.RatFunc.QModEq` for any non-unit modulus
$P \in R[X]$: if $u \equiv v \pmod P$ with $u, v, v^{-1}$ all $P$-local and $v \neq 0$, then
$u \neq 0$ and $u^{-1}$ is $P$-local. -/
theorem IsQLocalAt.inv_of_qModEq {P : R[X]} (hP : ¬ IsUnit P) {u v : R⟮X⟯}
    (huv : QModEq P u v) (hu : IsQLocalAt P u) (hv : IsQLocalAt P v)
    (hvinv : IsQLocalAt P v⁻¹) (hv0 : v ≠ 0) : u ≠ 0 ∧ IsQLocalAt P u⁻¹ := by
  rcases hu with ⟨A₁, A₂, hA₂, rfl, hrelA⟩
  rcases hv with ⟨B₁, B₂, hB₂, rfl, hrelB⟩
  rcases hvinv with ⟨C₁, C₂, hC₂, hEqC, hrelC⟩
  have hB₁0 : B₁ ≠ 0 := by
    intro h0
    apply hv0
    simp [h0]
  have hCrossBC : B₂ * C₂ = B₁ * C₁ := RatFunc.algebraMap_injective R <| by
    rw [map_mul, map_mul]
    have hinv : (algebraMap R[X] R⟮X⟯ B₁ / algebraMap R[X] R⟮X⟯ B₂)⁻¹ =
        algebraMap R[X] R⟮X⟯ B₂ / algebraMap R[X] R⟮X⟯ B₁ := inv_div _ _
    have h := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hB₁0)
      (RatFunc.algebraMap_ne_zero hC₂)).mp (hinv.symm.trans hEqC)
    simpa [mul_comm] using h
  have hrelB₁ : IsRelPrime B₁ P :=
    (hrelB.mul_left hrelC).of_dvd_left ⟨C₁, hCrossBC⟩
  have hdvd : P ∣ A₁ * B₂ - B₁ * A₂ :=
    (qModEq_div_iff_dvd hA₂ hB₂ hrelA hrelB).mp huv
  have hrelA₁ : IsRelPrime A₁ P := by
    intro d hdA₁ hdP
    have hdBA : d ∣ B₁ * A₂ := by
      have hdSub : d ∣ A₁ * B₂ - B₁ * A₂ := hdP.trans hdvd
      have hd1 : d ∣ A₁ * B₂ := dvd_mul_of_dvd_left hdA₁ B₂
      simpa using dvd_sub hd1 hdSub
    exact (hrelB₁.mul_left hrelA) hdBA hdP
  have hA₁0 : A₁ ≠ 0 := by
    intro h0
    rw [h0] at hrelA₁
    exact hP (hrelA₁ (dvd_zero P) dvd_rfl)
  refine ⟨div_ne_zero (RatFunc.algebraMap_ne_zero hA₁0) (RatFunc.algebraMap_ne_zero hA₂),
    ⟨A₂, A₁, hA₁0, inv_div _ _, hrelA₁⟩⟩

/-- Reciprocal congruence: if $u, v \neq 0$ satisfy $u \equiv v \pmod P$ and $u^{-1}, v^{-1}$ are
$P$-local, then $u^{-1} \equiv v^{-1} \pmod P$. -/
theorem QModEq.inv {P : R[X]} {u v : R⟮X⟯} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (huinv : IsQLocalAt P u⁻¹) (hvinv : IsQLocalAt P v⁻¹) (h : QModEq P u v) :
    QModEq P u⁻¹ v⁻¹ := by
  have hdiff : u⁻¹ - v⁻¹ = -(u - v) * (u⁻¹ * v⁻¹) := by
    field_simp [hu0, hv0]
    ring
  rw [qModEq_def, hdiff]
  exact (IsQCongruentZero.neg h).mul_right (huinv.mul hvinv)

/-- Integer-power congruence: if $u, v \neq 0$ satisfy $u \equiv v \pmod P$ and
$u, v, u^{-1}, v^{-1}$ are all $P$-local, then $u^z \equiv v^z \pmod P$ for every
$z \in \mathbb{Z}$. -/
theorem QModEq.zpow {P : R[X]} {u v : R⟮X⟯} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu : IsQLocalAt P u) (hv : IsQLocalAt P v)
    (huinv : IsQLocalAt P u⁻¹) (hvinv : IsQLocalAt P v⁻¹) (h : QModEq P u v) (z : ℤ) :
    QModEq P (u ^ z) (v ^ z) := by
  cases z with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h.pow hu hv k
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact (h.inv hu0 hv0 huinv hvinv).pow huinv hvinv (k + 1)

end CoprimeAndZPow

section ShiPanHarmonic
open scoped _root_.Polynomial _root_.RatFunc
open _root_.RatFunc

private lemma one_sub_X_pow_poly_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - (Polynomial.X : ℤ[X]) ^ m) ≠ 0 := by
  intro h0
  have h1 := congrArg (Polynomial.eval (0 : ℤ)) h0
  simp [zero_pow (by omega : m ≠ 0)] at h1

private lemma one_sub_X_pow_ratFunc_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - (X : ℤ⟮X⟯) ^ m) ≠ 0 := by
  have h0 := RatFunc.algebraMap_ne_zero (one_sub_X_pow_poly_ne_zero hm)
  simpa [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using h0

private lemma isQCongruentZero_one_sub_X_pow_cyclotomic {n : ℕ} (hn : 0 < n) :
    IsQCongruentZero (Polynomial.cyclotomic n ℤ) (1 - (X : ℤ⟮X⟯) ^ n) := by
  have hdvd : Polynomial.cyclotomic n ℤ ∣ 1 - (Polynomial.X : ℤ[X]) ^ n :=
    (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl
  rw [← isQCongruentZero_algebraMap_iff] at hdvd
  simpa [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using hdvd

private lemma ratFunc_ofNat_ne_zero {m : ℕ} (hm : m ≠ 0) : (m : ℤ⟮X⟯) ≠ 0 := by
  rw [← map_natCast (algebraMap ℤ[X] ℤ⟮X⟯), ← map_zero (algebraMap ℤ[X] ℤ⟮X⟯)]
  exact (RatFunc.algebraMap_injective ℤ).ne (Nat.cast_ne_zero.mpr hm)

private lemma isQLocalAt_inv_two_cyclotomic_pow {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ k) ((1 : ℤ⟮X⟯) / 2) := by
  refine (isQLocalAt_pow_iff hk).mpr ?_
  exact ⟨1, Polynomial.C 2, Polynomial.C_ne_zero.mpr (by decide), by simp [map_ofNat],
    Polynomial.isRelPrime_C_cyclotomic hn (by decide)⟩

private lemma qModEq_one_div_pair_cyclotomic {n j : ℕ} (hn : 0 < n) (hj1 : 1 ≤ j) (hjn : j < n) :
    QModEq (Polynomial.cyclotomic n ℤ)
      (1 / ((1 - (X : ℤ⟮X⟯) ^ j) * (1 - (X : ℤ⟮X⟯) ^ (n - j))))
      (-((X : ℤ⟮X⟯) ^ j / (1 - (X : ℤ⟮X⟯) ^ j) ^ 2)) := by
  have hnj1 : 1 ≤ n - j := by omega
  have hA : (1 - (Polynomial.X : ℤ[X]) ^ j) ≠ 0 := one_sub_X_pow_poly_ne_zero hj1
  have hB : (1 - (Polynomial.X : ℤ[X]) ^ (n - j)) ≠ 0 := one_sub_X_pow_poly_ne_zero hnj1
  have hrelA : IsRelPrime (1 - (Polynomial.X : ℤ[X]) ^ j) (Polynomial.cyclotomic n ℤ) :=
    Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hj1 (Nat.not_dvd_of_pos_of_lt hj1 hjn)
  have hrelB : IsRelPrime (1 - (Polynomial.X : ℤ[X]) ^ (n - j)) (Polynomial.cyclotomic n ℤ) :=
    Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hnj1
      (Nat.not_dvd_of_pos_of_lt hnj1 (by omega))
  have hLHS : 1 / ((1 - (X : ℤ⟮X⟯) ^ j) * (1 - (X : ℤ⟮X⟯) ^ (n - j))) =
      algebraMap ℤ[X] ℤ⟮X⟯ 1 /
        algebraMap ℤ[X] ℤ⟮X⟯ ((1 - Polynomial.X ^ j) * (1 - Polynomial.X ^ (n - j))) := by
    simp [RatFunc.algebraMap_X]
  have hRHS : -((X : ℤ⟮X⟯) ^ j / (1 - (X : ℤ⟮X⟯) ^ j) ^ 2) =
      algebraMap ℤ[X] ℤ⟮X⟯ (-(Polynomial.X ^ j)) /
        algebraMap ℤ[X] ℤ⟮X⟯ ((1 - Polynomial.X ^ j) ^ 2) := by
    simp [RatFunc.algebraMap_X, neg_div]
  rw [hLHS, hRHS, qModEq_div_iff_dvd (mul_ne_zero hA hB) (pow_ne_zero 2 hA)
    (hrelA.mul_left hrelB) hrelA.pow_left]
  have hfac : (1 : ℤ[X]) * (1 - Polynomial.X ^ j) ^ 2 -
      -(Polynomial.X ^ j) * ((1 - Polynomial.X ^ j) * (1 - Polynomial.X ^ (n - j))) =
      (1 - Polynomial.X ^ j) * (1 - Polynomial.X ^ n) := by
    have hpow : (Polynomial.X : ℤ[X]) ^ j * (Polynomial.X : ℤ[X]) ^ (n - j) =
        (Polynomial.X : ℤ[X]) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjn)]
    linear_combination -(1 - (Polynomial.X : ℤ[X]) ^ j) * hpow
  rw [hfac]
  exact dvd_mul_of_dvd_right ((Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl) _

/-- Shi--Pan $q$-harmonic congruence modulo $\Phi_n(X)^2$: for every $n \ge 1$,
$\sum_{j = 1}^{n - 1} \frac{1}{1 - X^j} \equiv \frac{n - 1}{2} +
\frac{(n^2 - 1)(1 - X^n)}{24} \pmod{\Phi_n(X)^2}$ in $\mathbb{Z}(X)$. -/
theorem qModEq_sum_inv_one_sub_X_pow_cyclotomic_sq {n : ℕ} (hn : 0 < n) :
    QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (∑ j ∈ Finset.Icc 1 (n - 1), 1 / (1 - (X : ℤ⟮X⟯) ^ j))
      (((n : ℤ⟮X⟯) - 1) / 2 + (((n : ℤ⟮X⟯) ^ 2 - 1) * (1 - (X : ℤ⟮X⟯) ^ n)) / 24) := by
  let s := Finset.Icc 1 (n - 1)
  have hrev : ∑ j ∈ s, (1 : ℤ⟮X⟯) / (1 - (X : ℤ⟮X⟯) ^ (n - j)) =
      ∑ j ∈ s, 1 / (1 - (X : ℤ⟮X⟯) ^ j) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjn := (Finset.mem_Icc.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      have ha2 := (Finset.mem_Icc.mp ha).2
      have hb2 := (Finset.mem_Icc.mp hb).2
      omega
    · intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjn := (Finset.mem_Icc.mp hj).2
      exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hpair : 2 * ∑ j ∈ s, (1 : ℤ⟮X⟯) / (1 - (X : ℤ⟮X⟯) ^ j) =
      ((n : ℤ⟮X⟯) - 1) + (1 - (X : ℤ⟮X⟯) ^ n) *
        ∑ j ∈ s, 1 / ((1 - (X : ℤ⟮X⟯) ^ j) * (1 - (X : ℤ⟮X⟯) ^ (n - j))) := by
    have htwo : 2 * ∑ j ∈ s, (1 : ℤ⟮X⟯) / (1 - (X : ℤ⟮X⟯) ^ j) =
        ∑ j ∈ s, (1 / (1 - (X : ℤ⟮X⟯) ^ j) + 1 / (1 - (X : ℤ⟮X⟯) ^ (n - j))) := by
      rw [Finset.sum_add_distrib, hrev, two_mul]
    rw [htwo, Finset.mul_sum, show ((n : ℤ⟮X⟯) - 1) = ∑ _ ∈ s, (1 : ℤ⟮X⟯) by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
        Nat.cast_sub hn, Nat.cast_one], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j < n := by have := (Finset.mem_Icc.mp hj).2; omega
    have h1 : 1 - (X : ℤ⟮X⟯) ^ j ≠ 0 := one_sub_X_pow_ratFunc_ne_zero hj1
    have h2 : 1 - (X : ℤ⟮X⟯) ^ (n - j) ≠ 0 := one_sub_X_pow_ratFunc_ne_zero (by omega)
    have hpow : (X : ℤ⟮X⟯) ^ j * (X : ℤ⟮X⟯) ^ (n - j) = (X : ℤ⟮X⟯) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjn)]
    field_simp [h1, h2]
    linear_combination -hpow
  have hsumPair : QModEq (Polynomial.cyclotomic n ℤ)
      (∑ j ∈ s, 1 / ((1 - (X : ℤ⟮X⟯) ^ j) * (1 - (X : ℤ⟮X⟯) ^ (n - j))))
      (((n : ℤ⟮X⟯) ^ 2 - 1) / 12) := by
    have hstep1 : QModEq (Polynomial.cyclotomic n ℤ)
        (∑ j ∈ s, 1 / ((1 - (X : ℤ⟮X⟯) ^ j) * (1 - (X : ℤ⟮X⟯) ^ (n - j))))
        (-∑ j ∈ s, (X : ℤ⟮X⟯) ^ j / (1 - (X : ℤ⟮X⟯) ^ j) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine QModEq.sum s fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j < n := by have := (Finset.mem_Icc.mp hj).2; omega
      exact qModEq_one_div_pair_cyclotomic hn hj1 hjn
    have hstep2 : QModEq (Polynomial.cyclotomic n ℤ)
        (-∑ j ∈ s, (X : ℤ⟮X⟯) ^ j / (1 - (X : ℤ⟮X⟯) ^ j) ^ 2)
        (((n : ℤ⟮X⟯) ^ 2 - 1) / 12) := by
      simpa [neg_neg] using (qModEq_sum_X_pow_div_one_sub_X_pow_sq hn).neg
    exact hstep1.trans hstep2
  have hlift : QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      ((1 - (X : ℤ⟮X⟯) ^ n) *
        ∑ j ∈ s, 1 / ((1 - (X : ℤ⟮X⟯) ^ j) * (1 - (X : ℤ⟮X⟯) ^ (n - j))))
      ((1 - (X : ℤ⟮X⟯) ^ n) * (((n : ℤ⟮X⟯) ^ 2 - 1) / 12)) :=
    hsumPair.mul_of_isQCongruentZero (isQCongruentZero_one_sub_X_pow_cyclotomic hn)
  have h2x : QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (2 * ∑ j ∈ s, (1 : ℤ⟮X⟯) / (1 - (X : ℤ⟮X⟯) ^ j))
      (((n : ℤ⟮X⟯) - 1) + (1 - (X : ℤ⟮X⟯) ^ n) * (((n : ℤ⟮X⟯) ^ 2 - 1) / 12)) := by
    rw [hpair]
    exact (qModEq_refl _ _).add hlift
  have hdiv2 := h2x.mul_left (isQLocalAt_inv_two_cyclotomic_pow hn (by decide : 1 ≤ 2))
  have h2 : (2 : ℤ⟮X⟯) ≠ 0 := by simpa using ratFunc_ofNat_ne_zero (m := 2) (by decide)
  have h12 : (12 : ℤ⟮X⟯) ≠ 0 := by simpa using ratFunc_ofNat_ne_zero (m := 12) (by decide)
  have h24 : (24 : ℤ⟮X⟯) ≠ 0 := by simpa using ratFunc_ofNat_ne_zero (m := 24) (by decide)
  have hL : (1 : ℤ⟮X⟯) / 2 * (2 * ∑ j ∈ s, 1 / (1 - (X : ℤ⟮X⟯) ^ j)) =
      ∑ j ∈ s, 1 / (1 - (X : ℤ⟮X⟯) ^ j) := by
    field_simp [h2]
  have hR : (1 : ℤ⟮X⟯) / 2 * (((n : ℤ⟮X⟯) - 1) +
        (1 - (X : ℤ⟮X⟯) ^ n) * (((n : ℤ⟮X⟯) ^ 2 - 1) / 12)) =
      ((n : ℤ⟮X⟯) - 1) / 2 + (((n : ℤ⟮X⟯) ^ 2 - 1) * (1 - (X : ℤ⟮X⟯) ^ n)) / 24 := by
    field_simp [h2, h12, h24]
    ring
  exact hdiv2.congr hL hR

/-- First-order reduction of the Shi--Pan $q$-harmonic congruence modulo $\Phi_n(X)$: for every
$n \ge 1$, $\sum_{j = 1}^{n - 1} \frac{1}{1 - X^j} \equiv \frac{n - 1}{2} \pmod{\Phi_n(X)}$. -/
theorem qModEq_sum_inv_one_sub_X_pow_cyclotomic {n : ℕ} (hn : 0 < n) :
    QModEq (Polynomial.cyclotomic n ℤ)
      (∑ j ∈ Finset.Icc 1 (n - 1), 1 / (1 - (X : ℤ⟮X⟯) ^ j))
      (((n : ℤ⟮X⟯) - 1) / 2) := by
  have h1 := (qModEq_sum_inv_one_sub_X_pow_cyclotomic_sq hn).of_dvd
    (dvd_pow_self (Polynomial.cyclotomic n ℤ) (by decide : 2 ≠ 0))
  have hloc : IsQLocalAt (Polynomial.cyclotomic n ℤ) (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) :=
    ⟨(n : ℤ[X]) ^ 2 - 1, Polynomial.C 24, Polynomial.C_ne_zero.mpr (by decide),
      by simp [map_ofNat], Polynomial.isRelPrime_C_cyclotomic hn (by decide)⟩
  have hzero : IsQCongruentZero (Polynomial.cyclotomic n ℤ)
      ((((n : ℤ⟮X⟯) ^ 2 - 1) * (1 - (X : ℤ⟮X⟯) ^ n)) / 24) := by
    rw [show (((n : ℤ⟮X⟯) ^ 2 - 1) * (1 - (X : ℤ⟮X⟯) ^ n)) / 24 =
        (((n : ℤ⟮X⟯) ^ 2 - 1) / 24) * (1 - (X : ℤ⟮X⟯) ^ n) by ring]
    exact (isQCongruentZero_one_sub_X_pow_cyclotomic hn).mul_left hloc
  have hdrop : QModEq (Polynomial.cyclotomic n ℤ)
      (((n : ℤ⟮X⟯) - 1) / 2 + (((n : ℤ⟮X⟯) ^ 2 - 1) * (1 - (X : ℤ⟮X⟯) ^ n)) / 24)
      (((n : ℤ⟮X⟯) - 1) / 2) := by
    rw [qModEq_def, add_sub_cancel_left]
    exact hzero
  exact h1.trans hdrop

/-- Second Shi--Pan $q$-harmonic congruence modulo $\Phi_n(X)$: for every $n \ge 1$,
$\sum_{j = 1}^{n - 1} \frac{1}{(1 - X^j)^2} \equiv -\frac{(n - 1)(n - 5)}{12} \pmod{\Phi_n(X)}$
in $\mathbb{Z}(X)$. -/
theorem qModEq_sum_inv_one_sub_X_pow_sq_cyclotomic {n : ℕ} (hn : 0 < n) :
    QModEq (Polynomial.cyclotomic n ℤ)
      (∑ j ∈ Finset.Icc 1 (n - 1), 1 / (1 - (X : ℤ⟮X⟯) ^ j) ^ 2)
      (-(((n : ℤ⟮X⟯) - 1) * ((n : ℤ⟮X⟯) - 5)) / 12) := by
  have hsplit : ∑ j ∈ Finset.Icc 1 (n - 1), (1 : ℤ⟮X⟯) / (1 - (X : ℤ⟮X⟯) ^ j) ^ 2 =
      (∑ j ∈ Finset.Icc 1 (n - 1), 1 / (1 - (X : ℤ⟮X⟯) ^ j)) +
        ∑ j ∈ Finset.Icc 1 (n - 1), (X : ℤ⟮X⟯) ^ j / (1 - (X : ℤ⟮X⟯) ^ j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hne : 1 - (X : ℤ⟮X⟯) ^ j ≠ 0 := one_sub_X_pow_ratFunc_ne_zero hj1
    field_simp [hne]
    ring
  rw [hsplit]
  refine ((qModEq_sum_inv_one_sub_X_pow_cyclotomic hn).add
    (qModEq_sum_X_pow_div_one_sub_X_pow_sq hn)).congr rfl ?_
  have h2 : (2 : ℤ⟮X⟯) ≠ 0 := by simpa using ratFunc_ofNat_ne_zero (m := 2) (by decide)
  have h12 : (12 : ℤ⟮X⟯) ≠ 0 := by simpa using ratFunc_ofNat_ne_zero (m := 12) (by decide)
  field_simp [h2, h12]
  ring

end ShiPanHarmonic

section CyclotomicTaylor
open scoped _root_.Polynomial _root_.RatFunc
open _root_.RatFunc

private lemma isQCongruentZero_one_sub_X_pow_cube {n : ℕ} (hn : 0 < n) :
    IsQCongruentZero ((Polynomial.cyclotomic n ℤ) ^ 3) ((1 - (X : ℤ⟮X⟯) ^ n) ^ 3) := by
  have hdvd : (Polynomial.cyclotomic n ℤ) ^ 3 ∣ (1 - (Polynomial.X : ℤ[X]) ^ n) ^ 3 :=
    pow_dvd_pow_of_dvd ((Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl) 3
  rw [← isQCongruentZero_algebraMap_iff] at hdvd
  simpa [map_pow, map_sub, map_one, RatFunc.algebraMap_X] using hdvd

private lemma isQLocalAt_one_sub_X_pow_cyclotomic_pow (n k : ℕ) :
    IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ k) (1 - (X : ℤ⟮X⟯) ^ n) := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
  exact isQLocalAt_algebraMap _ _

private lemma qModEq_one_sub_pow_nat_cube {n : ℕ} (hn : 0 < n) (m : ℕ) :
    QModEq ((Polynomial.cyclotomic n ℤ) ^ 3) ((X : ℤ⟮X⟯) ^ (m * n))
      (1 - (m : ℤ⟮X⟯) * (1 - (X : ℤ⟮X⟯) ^ n) +
        (m : ℤ⟮X⟯) * ((m : ℤ⟮X⟯) - 1) / 2 * (1 - (X : ℤ⟮X⟯) ^ n) ^ 2) := by
  set t : ℤ⟮X⟯ := 1 - (X : ℤ⟮X⟯) ^ n
  have h2 : (2 : ℤ⟮X⟯) ≠ 0 := by simpa using ratFunc_ofNat_ne_zero (m := 2) (by decide)
  have hlocHalf : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3) ((1 : ℤ⟮X⟯) / 2) :=
    isQLocalAt_inv_two_cyclotomic_pow hn (by decide)
  have ht3 : IsQCongruentZero ((Polynomial.cyclotomic n ℤ) ^ 3) (t ^ 3) :=
    isQCongruentZero_one_sub_X_pow_cube hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hXloc : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3) ((X : ℤ⟮X⟯) ^ n) := by
      simpa using isQLocalAt_X_zpow_cyclotomic_pow hn (n : ℤ) 3
    have hstep := ih.mul_left hXloc
    have hL : (X : ℤ⟮X⟯) ^ n * (X : ℤ⟮X⟯) ^ (m * n) = (X : ℤ⟮X⟯) ^ ((m + 1) * n) := by
      rw [← pow_add, Nat.succ_mul, add_comm]
    have hdiff : (X : ℤ⟮X⟯) ^ n * (1 - (m : ℤ⟮X⟯) * t + (m : ℤ⟮X⟯) * ((m : ℤ⟮X⟯) - 1) / 2 * t ^ 2) -
        (1 - (((m + 1 : ℕ) : ℤ⟮X⟯)) * t +
          (((m + 1 : ℕ) : ℤ⟮X⟯)) * ((((m + 1 : ℕ) : ℤ⟮X⟯)) - 1) / 2 * t ^ 2) =
        -(((m : ℤ⟮X⟯) * ((m : ℤ⟮X⟯) - 1)) * ((1 : ℤ⟮X⟯) / 2)) * t ^ 3 := by
      have hXn : (X : ℤ⟮X⟯) ^ n = 1 - t := by simp [t]
      rw [hXn]
      push_cast
      field_simp [h2]
      ring
    have hcoeffLoc : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3)
        (-(((m : ℤ⟮X⟯) * ((m : ℤ⟮X⟯) - 1)) * ((1 : ℤ⟮X⟯) / 2))) :=
      (((isQLocalAt_natCast _ m).mul ((isQLocalAt_natCast _ m).sub (isQLocalAt_one _))).mul
        hlocHalf).neg
    have htail : QModEq ((Polynomial.cyclotomic n ℤ) ^ 3)
        ((X : ℤ⟮X⟯) ^ n * (1 - (m : ℤ⟮X⟯) * t + (m : ℤ⟮X⟯) * ((m : ℤ⟮X⟯) - 1) / 2 * t ^ 2))
        (1 - (((m + 1 : ℕ) : ℤ⟮X⟯)) * t +
          (((m + 1 : ℕ) : ℤ⟮X⟯)) * ((((m + 1 : ℕ) : ℤ⟮X⟯)) - 1) / 2 * t ^ 2) := by
      rw [qModEq_def, hdiff]
      exact ht3.mul_left hcoeffLoc
    exact (hstep.congr hL rfl).trans htail

/-- Third-order cyclotomic Taylor expansion of $X^{s n}$ modulo $\Phi_n(X)^3$: for every
$n \ge 1$ and every $s \in \mathbb{Z}$,
$X^{s n} \equiv 1 - s(1 - X^n) + \frac{s(s - 1)}{2}(1 - X^n)^2 \pmod{\Phi_n(X)^3}$. -/
theorem qModEq_X_zpow_mul_cyclotomic_cube {n : ℕ} (hn : 0 < n) (s : ℤ) :
    QModEq ((Polynomial.cyclotomic n ℤ) ^ 3) ((X : ℤ⟮X⟯) ^ (s * (n : ℤ)))
      (1 - (s : ℤ⟮X⟯) * (1 - (X : ℤ⟮X⟯) ^ n) +
        (s : ℤ⟮X⟯) * ((s : ℤ⟮X⟯) - 1) / 2 * (1 - (X : ℤ⟮X⟯) ^ n) ^ 2) := by
  have hX0 : (X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have h2 : (2 : ℤ⟮X⟯) ≠ 0 := by simpa using ratFunc_ofNat_ne_zero (m := 2) (by decide)
  cases s with
  | ofNat m =>
    have hpow : (X : ℤ⟮X⟯) ^ (Int.ofNat m * (n : ℤ)) = (X : ℤ⟮X⟯) ^ (m * n) := by
      rw [Int.ofNat_eq_natCast, ← Nat.cast_mul, zpow_natCast]
    rw [hpow, Int.ofNat_eq_natCast, Int.cast_natCast]
    exact qModEq_one_sub_pow_nat_cube hn m
  | negSucc m =>
    set t : ℤ⟮X⟯ := 1 - (X : ℤ⟮X⟯) ^ n
    let k : ℕ := m + 1
    have hs : (Int.negSucc m : ℤ) = -(k : ℤ) := rfl
    have hpos := qModEq_one_sub_pow_nat_cube hn k
    have hinvLoc : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3)
        ((X : ℤ⟮X⟯) ^ (-(k : ℤ) * (n : ℤ))) :=
      isQLocalAt_X_zpow_cyclotomic_pow hn (-(k : ℤ) * (n : ℤ)) 3
    have hlocT : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3) t :=
      isQLocalAt_one_sub_X_pow_cyclotomic_pow n 3
    have hlocHalf : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3) ((1 : ℤ⟮X⟯) / 2) :=
      isQLocalAt_inv_two_cyclotomic_pow hn (by decide)
    have ht3 : IsQCongruentZero ((Polynomial.cyclotomic n ℤ) ^ 3) (t ^ 3) :=
      isQCongruentZero_one_sub_X_pow_cube hn
    set Q : ℤ⟮X⟯ := 1 + (k : ℤ⟮X⟯) * t + (k : ℤ⟮X⟯) * ((k : ℤ⟮X⟯) + 1) / 2 * t ^ 2
    have hQLoc : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3) Q := by
      have hkLoc : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3) (k : ℤ⟮X⟯) :=
        isQLocalAt_natCast _ k
      have hterm2 : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3)
          ((k : ℤ⟮X⟯) * ((k : ℤ⟮X⟯) + 1) / 2 * t ^ 2) := by
        rw [show (k : ℤ⟮X⟯) * ((k : ℤ⟮X⟯) + 1) / 2 * t ^ 2 =
            ((k : ℤ⟮X⟯) * ((k : ℤ⟮X⟯) + 1) * ((1 : ℤ⟮X⟯) / 2)) * t ^ 2 by ring]
        exact ((hkLoc.mul (hkLoc.add (isQLocalAt_one _))).mul hlocHalf).mul (hlocT.pow 2)
      exact ((isQLocalAt_one _).add (hkLoc.mul hlocT)).add hterm2
    have hprod : QModEq ((Polynomial.cyclotomic n ℤ) ^ 3)
        (Q * (X : ℤ⟮X⟯) ^ (k * n))
        (Q * (1 - (k : ℤ⟮X⟯) * t + (k : ℤ⟮X⟯) * ((k : ℤ⟮X⟯) - 1) / 2 * t ^ 2)) :=
      hpos.mul_left hQLoc
    have hQdiff : Q * (1 - (k : ℤ⟮X⟯) * t + (k : ℤ⟮X⟯) * ((k : ℤ⟮X⟯) - 1) / 2 * t ^ 2) - 1 =
        (-((k : ℤ⟮X⟯) ^ 2) +
          (k : ℤ⟮X⟯) ^ 2 * ((k : ℤ⟮X⟯) ^ 2 - 1) * (((1 : ℤ⟮X⟯) / 2) ^ 2) * t) * t ^ 3 := by
      dsimp only [Q]
      field_simp [h2]
      ring
    have hcoefLoc : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3)
        (-((k : ℤ⟮X⟯) ^ 2) +
          (k : ℤ⟮X⟯) ^ 2 * ((k : ℤ⟮X⟯) ^ 2 - 1) * (((1 : ℤ⟮X⟯) / 2) ^ 2) * t) := by
      have hkLoc : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3) (k : ℤ⟮X⟯) :=
        isQLocalAt_natCast _ k
      have hk2 : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 3) ((k : ℤ⟮X⟯) ^ 2 - 1) :=
        (hkLoc.pow 2).sub (isQLocalAt_one _)
      exact (hkLoc.pow 2).neg.add
        ((((hkLoc.pow 2).mul hk2).mul (hlocHalf.pow 2)).mul hlocT)
    have hQ1 : QModEq ((Polynomial.cyclotomic n ℤ) ^ 3) (Q * (X : ℤ⟮X⟯) ^ (k * n)) 1 := by
      refine hprod.trans ?_
      rw [qModEq_def, hQdiff]
      exact ht3.mul_left hcoefLoc
    have hmul := hQ1.symm.mul_left hinvLoc
    have hcancel : (X : ℤ⟮X⟯) ^ (-(k : ℤ) * (n : ℤ)) * (Q * (X : ℤ⟮X⟯) ^ (k * n)) = Q := by
      have hxp : (X : ℤ⟮X⟯) ^ (-(k : ℤ) * (n : ℤ)) * (X : ℤ⟮X⟯) ^ (k * n) = 1 := by
        rw [← zpow_natCast (X : ℤ⟮X⟯) (k * n), ← zpow_add₀ hX0]
        have he : -(k : ℤ) * (n : ℤ) + ((k * n : ℕ) : ℤ) = 0 := by push_cast; ring
        rw [he, zpow_zero]
      calc (X : ℤ⟮X⟯) ^ (-(k : ℤ) * (n : ℤ)) * (Q * (X : ℤ⟮X⟯) ^ (k * n))
          = Q * ((X : ℤ⟮X⟯) ^ (-(k : ℤ) * (n : ℤ)) * (X : ℤ⟮X⟯) ^ (k * n)) := by ring
        _ = Q := by rw [hxp, mul_one]
    have hQeq : Q = 1 - ((Int.negSucc m : ℤ) : ℤ⟮X⟯) * t +
        ((Int.negSucc m : ℤ) : ℤ⟮X⟯) * (((Int.negSucc m : ℤ) : ℤ⟮X⟯) - 1) / 2 * t ^ 2 := by
      rw [hs]
      dsimp only [Q]
      push_cast
      ring
    rw [hs]
    exact hmul.congr (mul_one _) (hcancel.trans hQeq)

/-- Second-order cyclotomic Taylor expansion of $X^{s n}$ modulo $\Phi_n(X)^2$: for every
$n \ge 1$ and every $s \in \mathbb{Z}$,
$X^{s n} \equiv 1 - s(1 - X^n) \pmod{\Phi_n(X)^2}$. -/
theorem qModEq_X_zpow_mul_cyclotomic_sq {n : ℕ} (hn : 0 < n) (s : ℤ) :
    QModEq ((Polynomial.cyclotomic n ℤ) ^ 2) ((X : ℤ⟮X⟯) ^ (s * (n : ℤ)))
      (1 - (s : ℤ⟮X⟯) * (1 - (X : ℤ⟮X⟯) ^ n)) := by
  have h3 := (qModEq_X_zpow_mul_cyclotomic_cube hn s).of_dvd
    (pow_dvd_pow (Polynomial.cyclotomic n ℤ) (by decide : 2 ≤ 3))
  have hsq : IsQCongruentZero ((Polynomial.cyclotomic n ℤ) ^ 2) ((1 - (X : ℤ⟮X⟯) ^ n) ^ 2) := by
    have hdvd : (Polynomial.cyclotomic n ℤ) ^ 2 ∣ (1 - (Polynomial.X : ℤ[X]) ^ n) ^ 2 :=
      pow_dvd_pow_of_dvd ((Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl) 2
    rw [← isQCongruentZero_algebraMap_iff] at hdvd
    simpa [map_pow, map_sub, map_one, RatFunc.algebraMap_X] using hdvd
  have hloc : IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 2)
      ((s : ℤ⟮X⟯) * ((s : ℤ⟮X⟯) - 1) / 2) := by
    rw [show (s : ℤ⟮X⟯) * ((s : ℤ⟮X⟯) - 1) / 2 =
        (s : ℤ⟮X⟯) * ((s : ℤ⟮X⟯) - 1) * ((1 : ℤ⟮X⟯) / 2) by ring]
    exact ((isQLocalAt_intCast _ s).mul ((isQLocalAt_intCast _ s).sub (isQLocalAt_one _))).mul
      (isQLocalAt_inv_two_cyclotomic_pow hn (by decide))
  refine h3.trans ?_
  rw [qModEq_def, add_sub_cancel_left]
  exact hsq.mul_left hloc

end CyclotomicTaylor

end PaperLib.RatFunc

namespace PaperLib.QAnalogue

section FullQLucas
open scoped _root_.Polynomial _root_.RatFunc
open _root_.QAnalogue

private lemma cyclotomic_dvd_polyQBinom_of_pos_of_lt {d i : ℕ} (hi1 : 1 ≤ i) (hid : i < d) :
    Polynomial.cyclotomic d ℤ ∣ polyQBinom ℤ d i := by
  have hd : 0 < d := by omega
  have h1 : d = (d - 1) + 1 := by omega
  have h2 : i = (i - 1) + 1 := by omega
  have hmul : polyQBinom ℤ d i * polyQInt ℤ i = polyQInt ℤ d * polyQBinom ℤ (d - 1) (i - 1) := by
    rw [polyQBinom_def, polyQInt_def, polyQInt_def, polyQBinom_def]
    conv_lhs => rw [h1, h2]
    rw [qBinom_succ_mul_qInt, ← h1]
  have hdvd : Polynomial.cyclotomic d ℤ ∣ polyQBinom ℤ d i * polyQInt ℤ i := by
    rw [hmul]
    exact dvd_mul_of_dvd_left (cyclotomic_dvd_polyQInt ℤ dvd_rfl (by omega)) _
  exact (isRelPrime_polyQInt_cyclotomic hd hi1
    (Nat.not_dvd_of_pos_of_lt hi1 hid)).symm.dvd_of_dvd_mul_right hdvd

/-- Divisibility of off-multiple $q$-binomial coefficients by $\Phi_d(X)$: for every $d, a, j
\in \mathbb{N}$ with $d \nmid j$, $\Phi_d(X) \mid \binom{a d}{j}_X$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_dvd_polyQBinom_of_not_dvd {d : ℕ} (a : ℕ) :
    ∀ {j : ℕ}, ¬ d ∣ j → Polynomial.cyclotomic d ℤ ∣ polyQBinom ℤ (a * d) j := by
  induction a with
  | zero =>
    intro j hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hj (h0 ▸ dvd_zero d)
    rw [zero_mul, polyQBinom_def, qBinom_eq_zero_of_lt _ hj0]
    exact dvd_zero _
  | succ a ih =>
    intro j hj
    rw [polyQBinom_def, show (a + 1) * d = d + a * d by ring, qBinom_add]
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0
      simpa only [← polyQBinom_def, Nat.sub_zero, qBinom_zero_right, mul_one] using
        dvd_mul_of_dvd_right (ih hj) _
    · rcases lt_trichotomy i d with hid | hid_eq | hdi
      · have hdvd := cyclotomic_dvd_polyQBinom_of_pos_of_lt (Nat.pos_of_ne_zero hi0) hid
        rw [← polyQBinom_def]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _
      · rw [hid_eq] at hij ⊢
        have hnot : ¬ d ∣ j - d := by
          intro hsub
          have := dvd_add hsub dvd_rfl
          rw [Nat.sub_add_cancel hij] at this
          exact hj this
        simpa only [← polyQBinom_def] using dvd_mul_of_dvd_right (ih hnot) _
      · rw [qBinom_eq_zero_of_lt _ hdi, mul_zero, zero_mul]
        exact dvd_zero _

/-- Full $q$-Lucas theorem in $\mathbb{Z}[X]$: for every $d > 0$ and $a, b, c, e \in \mathbb{N}$
with $b < d$ and $e < d$,
$\Phi_d(X) \mid \binom{a d + b}{c d + e}_X - \binom{a}{c} \binom{b}{e}_X$. -/
theorem cyclotomic_dvd_polyQBinom_add_sub_choose_mul {d : ℕ} (hd : 0 < d) (a b c e : ℕ)
    (hb : b < d) (he : e < d) :
    Polynomial.cyclotomic d ℤ ∣
      polyQBinom ℤ (a * d + b) (c * d + e) - (Nat.choose a c : ℤ[X]) * polyQBinom ℤ b e := by
  have hcv : polyQBinom ℤ (a * d + b) (c * d + e) =
      ∑ j ∈ Finset.range (c * d + e + 1),
        (Polynomial.X : ℤ[X]) ^ ((a * d - j) * (c * d + e - j)) *
          polyQBinom ℤ (a * d) j * polyQBinom ℤ b (c * d + e - j) := by
    simp only [polyQBinom_def]
    exact qBinom_add (Polynomial.X : ℤ[X]) (a * d) b (c * d + e)
  have hmem : c * d ∈ Finset.range (c * d + e + 1) := Finset.mem_range.mpr (by omega)
  rw [hcv, ← Finset.add_sum_erase _ _ hmem,
    show c * d + e - c * d = e by omega, add_sub_right_comm]
  refine dvd_add ?_ ?_
  · have hterm :
        (Polynomial.X : ℤ[X]) ^ ((a * d - c * d) * e) * polyQBinom ℤ (a * d) (c * d) *
            polyQBinom ℤ b e - (Nat.choose a c : ℤ[X]) * polyQBinom ℤ b e =
          (((Polynomial.X : ℤ[X]) ^ ((a * d - c * d) * e) - 1) * polyQBinom ℤ (a * d) (c * d) +
            (polyQBinom ℤ (a * d) (c * d) - (Nat.choose a c : ℤ[X]))) * polyQBinom ℤ b e := by
      ring
    rw [hterm]
    refine dvd_mul_of_dvd_left (dvd_add ?_ (cyclotomic_dvd_polyQBinom_mul_sub_choose hd a c)) _
    have hexp : (a * d - c * d) * e = ((a - c) * e) * d := by
      rw [← Nat.sub_mul]
      ring
    rw [hexp]
    refine dvd_mul_of_dvd_left ?_ _
    rcases eq_or_ne ((a - c) * e) 0 with h0 | hne
    · simp [h0]
    · have hpos : 1 ≤ ((a - c) * e) * d := Nat.mul_pos (Nat.pos_of_ne_zero hne) hd
      have hdiv := (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hd hpos).mpr (dvd_mul_left d _)
      simpa [neg_sub] using hdiv.neg_right
  · refine Finset.dvd_sum fun j hj ↦ ?_
    have hjne : j ≠ c * d := (Finset.mem_erase.mp hj).1
    have hjle : j ≤ c * d + e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
    by_cases hlt : b < c * d + e - j
    · rw [polyQBinom_def ℤ b, qBinom_eq_zero_of_lt _ hlt, mul_zero]
      exact dvd_zero _
    · have hnotdvd : ¬ d ∣ j := by
        intro hdvd
        obtain ⟨k, rfl⟩ := hdvd
        have h1 : c * d + e ≤ d * k + b := by omega
        have _h2 : d * k ≤ c * d + e := hjle
        have hk_le : k ≤ c := by nlinarith
        have hc_le : c ≤ k := by nlinarith
        have hkc : k = c := le_antisymm hk_le hc_le
        exact hjne (by rw [hkc, mul_comm])
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (cyclotomic_dvd_polyQBinom_of_not_dvd a hnotdvd) _) _

/-- Rational form of the full $q$-Lucas theorem modulo $\Phi_d(X)$ in $\mathbb{Z}(X)$: for every
$d > 0$ and $a, b, c, e \in \mathbb{N}$ with $b < d$ and $e < d$,
$\binom{a d + b}{c d + e}_X \equiv \binom{a}{c} \binom{b}{e}_X \pmod{\Phi_d(X)}$. -/
theorem qModEq_polyQBinom_add_cyclotomic {d : ℕ} (hd : 0 < d) (a b c e : ℕ)
    (hb : b < d) (he : e < d) :
    RatFunc.QModEq (Polynomial.cyclotomic d ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (a * d + b) (c * d + e)))
      ((Nat.choose a c : ℤ⟮X⟯) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ b e)) := by
  have hdvd := cyclotomic_dvd_polyQBinom_add_sub_choose_mul hd a b c e hb he
  rw [← RatFunc.qModEq_algebraMap_iff] at hdvd
  simpa [map_mul, map_natCast] using hdvd

end FullQLucas

end PaperLib.QAnalogue
