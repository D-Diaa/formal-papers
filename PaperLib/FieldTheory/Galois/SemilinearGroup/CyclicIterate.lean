/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Galois.SemilinearGroup.Defs

/-!
# Cyclic Semilinear Iterates and Geometric-Sum Congruences

This module establishes the cocycle iterate formulas for $1$-dimensional semilinear automorphisms
`PaperLib.SemilinearGroup.semilinearAddAut` over commutative rings, Frobenius-type power
specializations over arbitrary rings, the prime-order dichotomy into the Singer multiplication
subgroup $\Gamma_0(R)$ for cyclic semilinear iterates, normal-form exponent divisibility for group
elements of order $|q_0^n - 1|$, and the Euclidean greatest-common-divisor and modular
solution-counting identities for integer geometric sums $\sum_{k=0}^{r-1} a^k$ governing
fixed-point and power exponents in $1$-dimensional semilinear groups. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.SemilinearGroup.semilinearAddAut_pow`,
  `PaperLib.SemilinearGroup.semilinearAddAut_pow_apply`,
  `PaperLib.SemilinearGroup.ringAutToMulAut_pow_apply_of_zpow`,
  `PaperLib.SemilinearGroup.semilinearAddAut_pow_of_zpow`: $r$-th power cocycle product formulas
  over commutative rings and Frobenius-power iterate formulas over arbitrary rings.
- `PaperLib.SemilinearGroup.dvd_or_mem_semilinearMulSubgroup_of_pow_eq_one`,
  `PaperLib.SemilinearGroup.exists_zpow_eq_of_zpow_geom_sum_eq_one`: prime-order dichotomy into the
  multiplication subgroup $\Gamma_0(R)$ and normal-form factorization for group elements under
  decimated geometric-sum exponents.
- `PaperLib.SemilinearGroup.gcd_geom_sum_sub_one_eq_gcd`,
  `PaperLib.SemilinearGroup.sum_pow_mul_mod_eq_geom_sum`,
  `PaperLib.SemilinearGroup.pow_sub_one_dvd_geom_sum_mul_sub_geom_sum`,
  `PaperLib.SemilinearGroup.pow_sub_one_dvd_mul_geom_sum_iff_sub_one_dvd`,
  `PaperLib.SemilinearGroup.pow_sub_one_dvd_mul_geom_sum_div_iff_exists_mul`: modular permutation
  and divisibility equivalences for decimated integer geometric sums.
- `PaperLib.SemilinearGroup.gcd_geom_sum_eq_natAbs_geom_sum_gcd`,
  `PaperLib.SemilinearGroup.gcd_geom_sum_eq_one_of_coprime`,
  `PaperLib.SemilinearGroup.gcd_pow_sub_one_div_eq_one_of_coprime`,
  `PaperLib.SemilinearGroup.pow_sub_one_dvd_mul_pow_sub_one_add_iff`,
  `PaperLib.SemilinearGroup.dvd_sub_of_pow_sub_one_dvd_mul_pow_sub_one_add`,
  `PaperLib.SemilinearGroup.card_filter_pow_sub_one_dvd_mul_pow_sub_one_add`: Euclidean GCD law for
  integer geometric sums, coprimality of geometric quotients, uniqueness modulo
  $\sum_{k=0}^{r-1} a^k$, and exact solution counts for fixed-point exponent congruences.

## References

* [B. Huppert, *Endliche Gruppen I*][huppert_1967_endliche_gruppen_i] (1967), Springer,
  doi:10.1007/978-3-642-64981-3.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), 2nd ed., Graduate Texts in Mathematics, vol. 84, Springer-Verlag, New York,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.

## Tags

semilinear group, Frobenius map, geometric sum, Euclidean GCD, congruence
-/

public section

namespace PaperLib.SemilinearGroup

section SemilinearIterates

/-- Over a commutative ring $R$, the $r$-th power of `PaperLib.SemilinearGroup.semilinearAddAut` at
$(a, \sigma)$ equals `PaperLib.SemilinearGroup.semilinearAddAut` with unit factor
$\prod_{k=0}^{r-1} \sigma^k(a)$ and automorphism factor $\sigma^r$. -/
theorem semilinearAddAut_pow {R : Type*} [CommRing R] (a : Rˣ) (σ : RingAut R) (r : ℕ) :
    semilinearAddAut a σ ^ r =
      semilinearAddAut (∏ k ∈ Finset.range r, ringAutToMulAut R (σ ^ k) a) (σ ^ r) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [pow_succ, ih, semilinearAddAut_mul, Finset.prod_range_succ, pow_succ]

/-- Applying the $r$-th power of `PaperLib.SemilinearGroup.semilinearAddAut` at $(a, \sigma)$ over a
commutative ring $R$ to $x \in R$ multiplies $\sigma^r(x)$ by
$\prod_{k=0}^{r-1} \sigma^k(a)$. -/
@[simp, grind =] theorem semilinearAddAut_pow_apply {R : Type*} [CommRing R] (a : Rˣ)
    (σ : RingAut R) (r : ℕ) (x : R) :
    (semilinearAddAut a σ ^ r) x =
      ((∏ k ∈ Finset.range r, ringAutToMulAut R (σ ^ k) a : Rˣ) : R) * (σ ^ r) x := by
  rw [semilinearAddAut_pow, semilinearAddAut_apply]

/-- Over any ring $R$, if $\varphi \in \mathrm{RingAut}(R)$ acts on $R^\times$ by raising every unit
to the integer power $q_0 \in \mathbb{Z}$, then $\varphi^m$ acts on $a \in R^\times$ by raising $a$
to the power $q_0^m$. -/
theorem ringAutToMulAut_pow_apply_of_zpow {R : Type*} [Ring R] {φ : RingAut R} {q₀ : ℤ}
    (hφ : ∀ x : Rˣ, ringAutToMulAut R φ x = x ^ q₀) (a : Rˣ) (m : ℕ) :
    ringAutToMulAut R (φ ^ m) a = a ^ (q₀ ^ m) := by
  induction m generalizing a with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', map_mul, MulAut.mul_apply, hφ, ih, ← zpow_mul, ← pow_succ]

/-- Over any ring $R$, if $\varphi \in \mathrm{RingAut}(R)$ acts on $R^\times$ by
$x \mapsto x^{q_0}$, then the $r$-th power of `PaperLib.SemilinearGroup.semilinearAddAut` at
$(a, \varphi^m)$ has unit factor $a^{\sum_{k=0}^{r-1} q_0^{m k}}$ and automorphism factor
$\varphi^{m r}$. -/
theorem semilinearAddAut_pow_of_zpow {R : Type*} [Ring R] {φ : RingAut R} {q₀ : ℤ}
    (hφ : ∀ x : Rˣ, ringAutToMulAut R φ x = x ^ q₀) (a : Rˣ) (m r : ℕ) :
    semilinearAddAut a (φ ^ m) ^ r =
      semilinearAddAut (a ^ (∑ k ∈ Finset.range r, q₀ ^ (m * k))) (φ ^ (m * r)) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [pow_succ, ih, semilinearAddAut_mul, ringAutToMulAut_pow_apply_of_zpow hφ, ← zpow_add,
      ← Finset.sum_range_succ, ← pow_add, ← Nat.mul_succ]

/-- Over any ring $R$, if $\varphi \in \mathrm{RingAut}(R)$ has multiplicative order $n$ and
$y = (a, \varphi^j)$ in $\Gamma(R)$ satisfies $y^r = 1$ for a prime $r$, then either $r \mid n$ or
$y$ belongs to the multiplication subgroup $\Gamma_0(R)$. -/
theorem dvd_or_mem_semilinearMulSubgroup_of_pow_eq_one {R : Type*} [Ring R] {a : Rˣ}
    {φ : RingAut R} {n j r : ℕ} (hφ : orderOf φ = n) (hr : r.Prime)
    (hyr : semilinearAddAut a (φ ^ j) ^ r = 1) :
    r ∣ n ∨ semilinearAddAut a (φ ^ j) ∈ semilinearMulSubgroup R := by
  have hproj : semilinearProjRingAut R
      (⟨semilinearAddAut a (φ ^ j), semilinearAddAut_mem_semilinearGroup a (φ ^ j)⟩ ^ r) = 1 := by
    have h1 : (⟨semilinearAddAut a (φ ^ j), semilinearAddAut_mem_semilinearGroup a (φ ^ j)⟩ ^ r :
        semilinearGroup R) = 1 := Subtype.ext hyr
    rw [h1, map_one]
  rw [map_pow, semilinearProjRingAut_semilinearAddAut, ← pow_mul] at hproj
  have hdvd : n ∣ j * r := hφ ▸ orderOf_dvd_iff_pow_eq_one.mpr hproj
  by_cases hrn : r ∣ n
  · exact Or.inl hrn
  · right
    have hcop : r.Coprime n := hr.coprime_iff_not_dvd.mpr hrn
    have hnj : n ∣ j := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hφj : φ ^ j = 1 := orderOf_dvd_iff_pow_eq_one.mp (hφ.symm ▸ hnj)
    rw [hφj, ← semilinearMulHom_def]
    exact semilinearMulHom_mem_semilinearMulSubgroup a

end SemilinearIterates

section DecimatedGeomSum

private lemma sub_one_dvd_pow_sub_one_int (a : ℤ) (k : ℕ) : (a - 1) ∣ a ^ k - 1 := by
  simpa using sub_dvd_pow_sub_pow a 1 k

private lemma sub_one_dvd_geom_sum_sub_natCast (a : ℤ) (m r : ℕ) :
    (a - 1) ∣ (∑ k ∈ Finset.range r, a ^ (m * k)) - (r : ℤ) := by
  have hsum : (∑ k ∈ Finset.range r, a ^ (m * k)) - (r : ℤ) =
      ∑ k ∈ Finset.range r, (a ^ (m * k) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
  rw [hsum]
  exact Finset.dvd_sum fun k _ ↦ sub_one_dvd_pow_sub_one_int a (m * k)

/-- For any integer $a \in \mathbb{Z}$ and $m, r \in \mathbb{N}$, the greatest common divisor of
$\sum_{k=0}^{r-1} a^{m k}$ and $a - 1$ equals $\gcd(r, a - 1)$. -/
theorem gcd_geom_sum_sub_one_eq_gcd (a : ℤ) (m r : ℕ) :
    Int.gcd (∑ k ∈ Finset.range r, a ^ (m * k)) (a - 1) = Int.gcd (r : ℤ) (a - 1) := by
  obtain ⟨c, hc⟩ := sub_one_dvd_geom_sum_sub_natCast a m r
  have h : ∑ k ∈ Finset.range r, a ^ (m * k) = (r : ℤ) + c * (a - 1) := by linarith
  rw [h, Int.gcd_add_mul_right_left]

private lemma sub_one_mul_geom_sum_int (a : ℤ) (r : ℕ) :
    (a - 1) * (∑ k ∈ Finset.range r, a ^ k) = a ^ r - 1 := by
  rw [mul_comm, geom_sum_mul]

private lemma pow_sub_one_dvd_pow_mul_sub_pow_mod (a : ℤ) (r m k : ℕ) :
    (a ^ r - 1) ∣ a ^ (m * k) - a ^ (m * k % r) := by
  have hdiv : m * k = r * (m * k / r) + m * k % r := (Nat.div_add_mod (m * k) r).symm
  have hrew : a ^ (m * k) - a ^ (m * k % r) =
      a ^ (m * k % r) * ((a ^ r) ^ (m * k / r) - 1) := by
    calc a ^ (m * k) - a ^ (m * k % r)
        = a ^ (r * (m * k / r) + m * k % r) - a ^ (m * k % r) := by rw [← hdiv]
      _ = a ^ (m * k % r) * ((a ^ r) ^ (m * k / r) - 1) := by
        rw [pow_add, pow_mul]
        ring
  rw [hrew]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one_int (a ^ r) (m * k / r)) _

/-- When $m$ and $r$ are coprime, reducing the exponents $m k \bmod r$ permutes
$\{0, 1, \ldots, r - 1\}$, so $\sum_{k=0}^{r-1} a^{m k \bmod r} = \sum_{k=0}^{r-1} a^k$. -/
theorem sum_pow_mul_mod_eq_geom_sum {r m : ℕ} (hcop : Nat.Coprime m r) (a : ℤ) :
    ∑ k ∈ Finset.range r, a ^ (m * k % r) = ∑ k ∈ Finset.range r, a ^ k := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hr : 0 < r := Nat.pos_of_ne_zero hr0
    have hinj : ∀ k₁ k₂, k₁ ∈ Finset.range r → k₂ ∈ Finset.range r →
        m * k₁ % r = m * k₂ % r → k₁ = k₂ := fun k₁ k₂ hk₁ hk₂ h ↦ by
      have hmod : m * k₁ ≡ m * k₂ [MOD r] := h
      exact (hmod.cancel_left_of_coprime hcop.symm).eq_of_lt_of_lt
        (Finset.mem_range.mp hk₁) (Finset.mem_range.mp hk₂)
    have hmaps : ∀ k ∈ Finset.range r, m * k % r ∈ Finset.range r :=
      fun k _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hr)
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (fun k _ ↦ m * k % r) hmaps hinj le_rfl
    exact Finset.sum_bij (fun k _ ↦ m * k % r) hmaps
      (fun k₁ hk₁ k₂ hk₂ h ↦ hinj k₁ k₂ hk₁ hk₂ h)
      (fun b hb ↦ by
        obtain ⟨k, hk, hkb⟩ := hsurj b hb
        exact ⟨k, hk, hkb.symm⟩)
      (fun _ _ ↦ rfl)

/-- When $\gcd(m, r) = 1$, $a^r - 1$ divides the difference between $\sum_{k=0}^{r-1} a^{m k}$ and
$\sum_{k=0}^{r-1} a^k$. -/
theorem pow_sub_one_dvd_geom_sum_mul_sub_geom_sum {r m : ℕ} (hcop : Nat.Coprime m r) (a : ℤ) :
    (a ^ r - 1) ∣ (∑ k ∈ Finset.range r, a ^ (m * k)) - ∑ k ∈ Finset.range r, a ^ k := by
  rw [← sum_pow_mul_mod_eq_geom_sum hcop a, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ ↦ pow_sub_one_dvd_pow_mul_sub_pow_mod a r m k

/-- For coprime $m, r \in \mathbb{N}$ and $a, t \in \mathbb{Z}$ with
$\sum_{k=0}^{r-1} a^k \ne 0$, $a^r - 1$ divides $t \sum_{k=0}^{r-1} a^{m k}$ if and only if
$a - 1$ divides $t$. -/
theorem pow_sub_one_dvd_mul_geom_sum_iff_sub_one_dvd {r m : ℕ} (hcop : Nat.Coprime m r)
    {a : ℤ} (hΦ : ∑ k ∈ Finset.range r, a ^ k ≠ 0) (t : ℤ) :
    (a ^ r - 1) ∣ t * (∑ k ∈ Finset.range r, a ^ (m * k)) ↔ (a - 1) ∣ t := by
  have hdvd : (a ^ r - 1) ∣
      t * (∑ k ∈ Finset.range r, a ^ (m * k)) - t * (∑ k ∈ Finset.range r, a ^ k) := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (pow_sub_one_dvd_geom_sum_mul_sub_geom_sum hcop a) t
  have hiff : (a ^ r - 1) ∣ t * (∑ k ∈ Finset.range r, a ^ (m * k)) ↔
      (a ^ r - 1) ∣ t * (∑ k ∈ Finset.range r, a ^ k) :=
    ⟨fun h ↦ by simpa using dvd_sub h hdvd, fun h ↦ by simpa using dvd_add hdvd h⟩
  rw [hiff, ← sub_one_mul_geom_sum_int a r, mul_dvd_mul_iff_right hΦ]

/-- When $r \mid n$, $\gcd(m, r) = 1$, and $\sum_{k=0}^{r-1} (q_0^{n/r})^k \ne 0$, $q_0^n - 1$
divides $t \sum_{k=0}^{r-1} q_0^{n m k / r}$ if and only if $t = j_1 (q_0^{n/r} - 1)$ for some
$j_1 \in \mathbb{Z}$. -/
theorem pow_sub_one_dvd_mul_geom_sum_div_iff_exists_mul {n r m : ℕ} (hrn : r ∣ n)
    (hcop : Nat.Coprime m r) {q₀ : ℤ} (hΦ : ∑ k ∈ Finset.range r, (q₀ ^ (n / r)) ^ k ≠ 0)
    (t : ℤ) :
    (q₀ ^ n - 1) ∣ t * (∑ k ∈ Finset.range r, q₀ ^ (n * m * k / r)) ↔
      ∃ j₁ : ℤ, t = j₁ * (q₀ ^ (n / r) - 1) := by
  have hn : (n / r) * r = n := Nat.div_mul_cancel hrn
  have hsum : (∑ k ∈ Finset.range r, q₀ ^ (n * m * k / r)) =
      ∑ k ∈ Finset.range r, (q₀ ^ (n / r)) ^ (m * k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiv : n * m * k / r = (n / r) * (m * k) := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · have h1 : n * m * k = r * ((n / r) * (m * k)) := by
          calc n * m * k = ((n / r) * r) * m * k := by rw [hn]
            _ = r * ((n / r) * (m * k)) := by ring
        rw [h1, Nat.mul_div_right _ (Nat.pos_of_ne_zero hr0)]
    rw [hdiv, pow_mul]
  have hpow : (q₀ ^ (n / r)) ^ r = q₀ ^ n := by rw [← pow_mul, hn]
  rw [hsum, ← hpow, pow_sub_one_dvd_mul_geom_sum_iff_sub_one_dvd hcop hΦ t]
  exact ⟨fun ⟨j₁, hj₁⟩ ↦ ⟨j₁, by linarith⟩, fun ⟨j₁, hj₁⟩ ↦ ⟨j₁, by linarith⟩⟩

/-- Normal-form exponent factorization in a group $G$: if $\theta \in G$ has multiplicative order
$|q_0^n - 1|$, $r \mid n$, $\gcd(m, r) = 1$, $\sum_{k=0}^{r-1} (q_0^{n/r})^k \ne 0$, and
$(\theta^t)^{\sum_{k=0}^{r-1} q_0^{n m k / r}} = 1$, then $t = j_1 (q_0^{n/r} - 1)$ and
$\theta^t = \theta^{j_1 (q_0^{n/r} - 1)}$ for some $j_1 \in \mathbb{Z}$. -/
theorem exists_zpow_eq_of_zpow_geom_sum_eq_one {G : Type*} [Group G] {θ : G} {n r m : ℕ}
    {q₀ t : ℤ} (hrn : r ∣ n) (hcop : Nat.Coprime m r)
    (hΦ : ∑ k ∈ Finset.range r, (q₀ ^ (n / r)) ^ k ≠ 0)
    (hθ : orderOf θ = (q₀ ^ n - 1).natAbs)
    (hpow : (θ ^ t) ^ (∑ k ∈ Finset.range r, q₀ ^ (n * m * k / r)) = 1) :
    ∃ j₁ : ℤ, t = j₁ * (q₀ ^ (n / r) - 1) ∧ θ ^ t = θ ^ (j₁ * (q₀ ^ (n / r) - 1)) := by
  rw [← zpow_mul] at hpow
  have hdvd_nat :
      ((q₀ ^ n - 1).natAbs : ℤ) ∣ t * (∑ k ∈ Finset.range r, q₀ ^ (n * m * k / r)) := by
    rw [← hθ]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hpow
  have hdvd : (q₀ ^ n - 1) ∣ t * (∑ k ∈ Finset.range r, q₀ ^ (n * m * k / r)) :=
    Int.natAbs_dvd.mp hdvd_nat
  obtain ⟨j₁, hj₁⟩ := (pow_sub_one_dvd_mul_geom_sum_div_iff_exists_mul hrn hcop hΦ t).mp hdvd
  exact ⟨j₁, hj₁, congrArg (θ ^ ·) hj₁⟩

end DecimatedGeomSum

section EuclideanGeomSumGcd

private lemma geom_sum_add_int (a : ℤ) (u v : ℕ) :
    (∑ k ∈ Finset.range (u + v), a ^ k) =
      (∑ k ∈ Finset.range u, a ^ k) + a ^ u * (∑ k ∈ Finset.range v, a ^ k) := by
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ pow_add a u k

private lemma geom_sum_dvd_geom_sum_mul_int (a : ℤ) (r q : ℕ) :
    (∑ k ∈ Finset.range r, a ^ k) ∣ (∑ k ∈ Finset.range (r * q), a ^ k) := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rw [Nat.mul_succ, geom_sum_add_int]
    exact dvd_add ih (dvd_mul_left _ _)

private lemma geom_sum_dvd_pow_mul_sub_one_int (a : ℤ) (r q : ℕ) :
    (∑ k ∈ Finset.range r, a ^ k) ∣ a ^ (r * q) - 1 := by
  have h1 : (∑ k ∈ Finset.range r, a ^ k) ∣ (a - 1) * (∑ k ∈ Finset.range r, a ^ k) :=
    dvd_mul_left _ _
  rw [sub_one_mul_geom_sum_int] at h1
  have h2 : (a ^ r - 1) ∣ (a ^ r) ^ q - 1 := sub_one_dvd_pow_sub_one_int (a ^ r) q
  rw [← pow_mul] at h2
  exact h1.trans h2

private lemma gcd_pow_mul_geom_sum_eq_one (a : ℤ) (r q : ℕ) :
    Int.gcd (a ^ (r * q)) (∑ k ∈ Finset.range r, a ^ k) = 1 := by
  obtain ⟨c, hc⟩ := geom_sum_dvd_pow_mul_sub_one_int a r q
  have h : a ^ (r * q) = 1 + c * (∑ k ∈ Finset.range r, a ^ k) := by linarith
  rw [h, Int.gcd_add_mul_right_left, Int.gcd_one_left]

private lemma gcd_geom_sum_mod_int (a : ℤ) (j₂ r : ℕ) :
    Int.gcd (∑ k ∈ Finset.range j₂, a ^ k) (∑ k ∈ Finset.range r, a ^ k) =
      Int.gcd (∑ k ∈ Finset.range (j₂ % r), a ^ k) (∑ k ∈ Finset.range r, a ^ k) := by
  have hdiv : j₂ = r * (j₂ / r) + j₂ % r := (Nat.div_add_mod j₂ r).symm
  obtain ⟨c, hc⟩ := geom_sum_dvd_geom_sum_mul_int a r (j₂ / r)
  have hsum : (∑ k ∈ Finset.range j₂, a ^ k) =
      a ^ (r * (j₂ / r)) * (∑ k ∈ Finset.range (j₂ % r), a ^ k) +
        c * (∑ k ∈ Finset.range r, a ^ k) := by
    calc (∑ k ∈ Finset.range j₂, a ^ k)
        = (∑ k ∈ Finset.range (r * (j₂ / r) + j₂ % r), a ^ k) := by rw [← hdiv]
      _ = (∑ k ∈ Finset.range (r * (j₂ / r)), a ^ k) +
            a ^ (r * (j₂ / r)) * (∑ k ∈ Finset.range (j₂ % r), a ^ k) :=
          geom_sum_add_int a (r * (j₂ / r)) (j₂ % r)
      _ = a ^ (r * (j₂ / r)) * (∑ k ∈ Finset.range (j₂ % r), a ^ k) +
            c * (∑ k ∈ Finset.range r, a ^ k) := by
          rw [hc]
          ring
  rw [hsum, Int.gcd_add_mul_right_left]
  set S₁ : ℤ := ∑ k ∈ Finset.range (j₂ % r), a ^ k
  set S₂ : ℤ := ∑ k ∈ Finset.range r, a ^ k
  set P : ℤ := a ^ (r * (j₂ / r))
  set g₁ : ℕ := Int.gcd (P * S₁) S₂
  refine Nat.dvd_antisymm ?_ ?_
  · have hd1 : (g₁ : ℤ) ∣ S₁ * P := by
      rw [mul_comm]
      exact Int.gcd_dvd_left (P * S₁) S₂
    have hd2 : (g₁ : ℤ) ∣ S₂ := Int.gcd_dvd_right (P * S₁) S₂
    have hcop : Int.gcd (g₁ : ℤ) P = 1 := by
      have hdiv_gcd : Int.gcd (g₁ : ℤ) P ∣ Int.gcd P S₂ :=
        Int.dvd_gcd (Int.gcd_dvd_right (g₁ : ℤ) P) ((Int.gcd_dvd_left (g₁ : ℤ) P).trans hd2)
      rw [gcd_pow_mul_geom_sum_eq_one] at hdiv_gcd
      exact Nat.eq_one_of_dvd_one hdiv_gcd
    exact Int.dvd_gcd (Int.dvd_of_dvd_mul_left_of_gcd_one hd1 hcop) hd2
  · exact Int.dvd_gcd (dvd_mul_of_dvd_right (Int.gcd_dvd_left S₁ S₂) P) (Int.gcd_dvd_right S₁ S₂)

/-- Euclidean GCD identity for geometric sums: for any $a \in \mathbb{Z}$ and
$j_2, r \in \mathbb{N}$,
$\gcd(\sum_{k=0}^{j_2-1} a^k, \sum_{k=0}^{r-1} a^k) = |\sum_{k=0}^{\gcd(j_2, r)-1} a^k|$. -/
theorem gcd_geom_sum_eq_natAbs_geom_sum_gcd (a : ℤ) (j₂ r : ℕ) :
    Int.gcd (∑ k ∈ Finset.range j₂, a ^ k) (∑ k ∈ Finset.range r, a ^ k) =
      (∑ k ∈ Finset.range (Nat.gcd j₂ r), a ^ k).natAbs := by
  induction j₂, r using Nat.gcd.induction with
  | H0 r =>
    simp
  | H1 j₂ r _ ih =>
    rw [Int.gcd_comm, gcd_geom_sum_mod_int a r j₂, ih, ← Nat.gcd_rec]

/-- When $\gcd(j_2, r) = 1$, the geometric sums $\sum_{k=0}^{j_2-1} a^k$ and $\sum_{k=0}^{r-1} a^k$
are coprime for every integer $a \in \mathbb{Z}$. -/
theorem gcd_geom_sum_eq_one_of_coprime {j₂ r : ℕ} (hcop : Nat.Coprime j₂ r) (a : ℤ) :
    Int.gcd (∑ k ∈ Finset.range j₂, a ^ k) (∑ k ∈ Finset.range r, a ^ k) = 1 := by
  rw [gcd_geom_sum_eq_natAbs_geom_sum_gcd, hcop.gcd_eq_one]
  simp

private lemma pow_sub_one_div_sub_one_eq_geom_sum {a : ℤ} (ha : a ≠ 1) (m : ℕ) :
    (a ^ m - 1) / (a - 1) = ∑ k ∈ Finset.range m, a ^ k := by
  have hne : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  rw [← geom_sum_mul, Int.mul_ediv_cancel _ hne]

/-- Euclidean GCD identity for geometric quotients: for $a \in \mathbb{Z}$ with $a \ne 1$ and
coprime $j_2, r \in \mathbb{N}$, $\gcd((a^{j_2} - 1)/(a - 1), (a^r - 1)/(a - 1)) = 1$. -/
theorem gcd_pow_sub_one_div_eq_one_of_coprime {j₂ r : ℕ} (hcop : Nat.Coprime j₂ r)
    {a : ℤ} (ha : a ≠ 1) :
    Int.gcd ((a ^ j₂ - 1) / (a - 1)) ((a ^ r - 1) / (a - 1)) = 1 := by
  rw [pow_sub_one_div_sub_one_eq_geom_sum ha j₂, pow_sub_one_div_sub_one_eq_geom_sum ha r]
  exact gcd_geom_sum_eq_one_of_coprime hcop a

/-- Equivalence between the fixed-point exponent congruence
$i (a^{j_2} - 1) \equiv -j_1 (a - 1) \pmod{a^r - 1}$ and the reduced congruence
$i \sum_{k=0}^{j_2-1} a^k \equiv -j_1 \pmod{\sum_{k=0}^{r-1} a^k}$ for $a \ne 1$. -/
theorem pow_sub_one_dvd_mul_pow_sub_one_add_iff {a : ℤ} (ha : a ≠ 1) (r j₂ : ℕ) (i j₁ : ℤ) :
    (a ^ r - 1) ∣ i * (a ^ j₂ - 1) + j₁ * (a - 1) ↔
      (∑ k ∈ Finset.range r, a ^ k) ∣ i * (∑ k ∈ Finset.range j₂, a ^ k) + j₁ := by
  have hne : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hlhs : a ^ r - 1 = (a - 1) * (∑ k ∈ Finset.range r, a ^ k) :=
    (sub_one_mul_geom_sum_int a r).symm
  have hrhs : i * (a ^ j₂ - 1) + j₁ * (a - 1) =
      (a - 1) * (i * (∑ k ∈ Finset.range j₂, a ^ k) + j₁) := by
    rw [← sub_one_mul_geom_sum_int a j₂]
    ring
  rw [hlhs, hrhs, mul_dvd_mul_iff_left hne]

/-- Uniqueness modulo $\sum_{k=0}^{r-1} a^k$ of solutions to
$i (a^{j_2} - 1) \equiv -j_1 (a - 1) \pmod{a^r - 1}$ when $\gcd(j_2, r) = 1$ and $a \ne 1$. -/
theorem dvd_sub_of_pow_sub_one_dvd_mul_pow_sub_one_add {j₂ r : ℕ} (hcop : Nat.Coprime j₂ r)
    {a : ℤ} (ha : a ≠ 1) {i₁ i₂ j₁ : ℤ}
    (h₁ : (a ^ r - 1) ∣ i₁ * (a ^ j₂ - 1) + j₁ * (a - 1))
    (h₂ : (a ^ r - 1) ∣ i₂ * (a ^ j₂ - 1) + j₁ * (a - 1)) :
    (∑ k ∈ Finset.range r, a ^ k) ∣ i₁ - i₂ := by
  rw [pow_sub_one_dvd_mul_pow_sub_one_add_iff ha] at h₁ h₂
  have hsub : (∑ k ∈ Finset.range r, a ^ k) ∣
      (i₁ * (∑ k ∈ Finset.range j₂, a ^ k) + j₁) -
        (i₂ * (∑ k ∈ Finset.range j₂, a ^ k) + j₁) := dvd_sub h₁ h₂
  have hrew : (i₁ * (∑ k ∈ Finset.range j₂, a ^ k) + j₁) -
      (i₂ * (∑ k ∈ Finset.range j₂, a ^ k) + j₁) =
      (i₁ - i₂) * (∑ k ∈ Finset.range j₂, a ^ k) := by ring
  rw [hrew] at hsub
  have hgcd : Int.gcd (∑ k ∈ Finset.range r, a ^ k) (∑ k ∈ Finset.range j₂, a ^ k) = 1 := by
    rw [Int.gcd_comm]
    exact gcd_geom_sum_eq_one_of_coprime hcop a
  exact Int.dvd_of_dvd_mul_left_of_gcd_one hsub hgcd

/-- For $a \ge 2$, $r \ge 1$, $\gcd(j_2, r) = 1$, and any $j_1 \in \mathbb{Z}$, the congruence
$i (a^{j_2} - 1) \equiv -j_1 (a - 1) \pmod{a^r - 1}$ has exactly $a - 1$ solutions
$i \in \{0, 1, \ldots, a^r - 2\}$. -/
theorem card_filter_pow_sub_one_dvd_mul_pow_sub_one_add {a r j₂ : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r)
    (hcop : Nat.Coprime j₂ r) (j₁ : ℤ) :
    ((Finset.range (a ^ r - 1)).filter (fun i : ℕ ↦
      ((a : ℤ) ^ r - 1) ∣ (i : ℤ) * ((a : ℤ) ^ j₂ - 1) + j₁ * ((a : ℤ) - 1))).card =
      a - 1 := by
  set Φ : ℕ := ∑ k ∈ Finset.range r, a ^ k
  have hΦ_pos : 0 < Φ := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
    have hΦ_eq : Φ = ∑ k ∈ Finset.range (r' + 1), a ^ k := rfl
    rw [hΦ_eq, Finset.sum_range_succ']
    positivity
  have : NeZero Φ := ⟨Nat.ne_of_gt hΦ_pos⟩
  have hΦ_int : (Φ : ℤ) = ∑ k ∈ Finset.range r, (a : ℤ) ^ k := by
    simp [Φ]
  have ha1 : (a : ℤ) ≠ 1 := by omega
  have hN : a ^ r - 1 = (a - 1) * Φ := by
    have h1 := sub_one_mul_geom_sum_int (a : ℤ) r
    have ha_pow : 1 ≤ a ^ r := Nat.one_le_pow r a (by omega)
    zify [ha_pow, (by omega : 1 ≤ a)]
    simpa [hΦ_int] using h1.symm
  let Φ₂ : ℕ := ∑ k ∈ Finset.range j₂, a ^ k
  have hΦ₂_int : (Φ₂ : ℤ) = ∑ k ∈ Finset.range j₂, (a : ℤ) ^ k := by
    simp [Φ₂]
  have hcop_Φ : Nat.Coprime Φ₂ Φ := by
    have h := gcd_geom_sum_eq_one_of_coprime hcop (a : ℤ)
    rwa [← hΦ₂_int, ← hΦ_int, Int.gcd_natCast_natCast] at h
  let u : (ZMod Φ)ˣ := ZMod.unitOfCoprime Φ₂ hcop_Φ
  let s₀ : ℕ := (u⁻¹ * (-(j₁ : ZMod Φ))).val
  have hs₀ : s₀ < Φ := ZMod.val_lt _
  have hiff_s₀ : ∀ i : ℕ,
      (((a : ℤ) ^ r - 1) ∣ (i : ℤ) * ((a : ℤ) ^ j₂ - 1) + j₁ * ((a : ℤ) - 1)) ↔
        i % Φ = s₀ := by
    intro i
    rw [pow_sub_one_dvd_mul_pow_sub_one_add_iff ha1, ← hΦ_int, ← hΦ₂_int,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hu : (Φ₂ : ZMod Φ) = (u : ZMod Φ) := rfl
    rw [hu, add_eq_zero_iff_eq_neg]
    constructor
    · intro hi
      have hi' : (i : ZMod Φ) = (u⁻¹ : (ZMod Φ)ˣ) * (-(j₁ : ZMod Φ)) := by
        calc (i : ZMod Φ) = (u⁻¹ : (ZMod Φ)ˣ) * ((i : ZMod Φ) * (u : ZMod Φ)) := by
              rw [mul_comm (i : ZMod Φ), ← mul_assoc, Units.inv_mul, one_mul]
          _ = (u⁻¹ : (ZMod Φ)ˣ) * (-(j₁ : ZMod Φ)) := by rw [hi]
      simpa [ZMod.val_natCast, s₀] using congrArg ZMod.val hi'
    · intro hmod
      have hi' : (i : ZMod Φ) = (u⁻¹ : (ZMod Φ)ˣ) * (-(j₁ : ZMod Φ)) := by
        rw [← ZMod.natCast_mod i Φ, hmod]
        exact ZMod.natCast_zmod_val _
      rw [hi', mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
  rw [← Finset.card_range (a - 1)]
  refine Finset.card_bij (fun i _ ↦ i / Φ)
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hdiv ↦ ?_) (fun q hq ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range, hN] at hi
    rw [Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (by linarith [hi.1])
  · rw [Finset.mem_filter, hiff_s₀] at hi₁ hi₂
    rw [← Nat.div_add_mod i₁ Φ, ← Nat.div_add_mod i₂ Φ, hdiv, hi₁.2, hi₂.2]
  · rw [Finset.mem_range] at hq
    refine ⟨Φ * q + s₀, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range, hN, hiff_s₀]
      refine ⟨by nlinarith, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs₀]
    · rw [Nat.mul_add_div hΦ_pos, Nat.div_eq_of_lt hs₀, add_zero]

end EuclideanGeomSumGcd

end PaperLib.SemilinearGroup
