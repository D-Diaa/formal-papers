module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.Multiplicity

/-!
# Modular Multiplicative-Order and Geometric-Orbit Period Stabilization

This module develops reusable theory for geometric orbits $\{a q^k \bmod m : k \in \mathbb{N}\}$
in $\mathbb{Z}/m\mathbb{Z}$ (`ZMod.mulOrbitCard`), multiplicative-order decomposition via the
Chinese remainder theorem, lifting-the-exponent (LTE) stabilization of multiplicative orders modulo
prime powers $\ell^k$ (for both odd primes $\ell$ and $\ell = 2$), and eventual geometric-orbit
period stabilization modulo $p^n$ for arbitrary integers $p > 1$ (including composite bases $p$ and
multipliers $a \ge 1$ not coprime to $p$).

## Main declarations

- `ZMod.mulOrbitCard`, `ZMod.mulOrbitCard_def`, `ZMod.mulOrbitCard_mod_one`,
  `ZMod.mulOrbitCard_zero_left`, `ZMod.mulOrbitCard_one_right`: cardinality of the geometric orbit
  of $a q^k$ in $\mathbb{Z}/m\mathbb{Z}$ and boundary evaluations.
- `ZMod.natCast_mul_pow_eq_iff_pow_eq`, `ZMod.mulOrbitCard_eq_orderOf`,
  `ZMod.mulOrbitCard_pos`, `ZMod.natCast_mul_pow_mulOrbitCard`,
  `ZMod.natCast_mul_pow_add_mulOrbitCard`, `ZMod.natCast_mul_pow_mod_mulOrbitCard`,
  `ZMod.natCast_mul_pow_eq_iff_modEq`, `ZMod.natCast_mul_pow_ne_of_lt_mulOrbitCard`:
  exact reduction of geometric-orbit congruences modulo $M$ to multiplicative orders modulo
  $M / \gcd(a, M)$, orbit cardinality identity $T = \mathrm{ord}_{M / \gcd(a, M)}(q)$, pure
  periodicity, and strict distinctness on $[0, T)$.
- `ZMod.orderOf_natCast_mul_eq_lcm`, `ZMod.orderOf_natCast_prod_eq_lcm`,
  `ZMod.orderOf_natCast_eq_lcm_primeFactors`: Chinese remainder decomposition of multiplicative
  orders across coprime factors and prime-power factorizations.
- `ZMod.orderOf_natCast_prime_pow_of_le`, `ZMod.orderOf_natCast_prime_pow_of_odd`,
  `ZMod.orderOf_natCast_two_pow_of_mod_four_eq_one_le`,
  `ZMod.orderOf_natCast_two_pow_of_mod_four_eq_one`,
  `ZMod.orderOf_natCast_two_pow_of_mod_four_eq_three_le`,
  `ZMod.orderOf_natCast_two_pow_of_mod_four_eq_three`,
  `ZMod.exists_orderOf_natCast_prime_pow_eq_mul_pow`: exact LTE evaluation and stabilization of
  $\mathrm{ord}_{\ell^k}(q)$ for every prime $\ell$ and $q > 1$ coprime to $\ell$.
- `Nat.gcd_pow_eq_of_le`, `ZMod.exists_mulOrbitCard_pow_eq_mul_pow`,
  `ZMod.exists_const_mul_pow_eq_mulOrbitCard`, `ZMod.exists_const_mul_pow_eq_mulOrbitCard_real`:
  stabilization of $\gcd(a, p^n)$ and eventual geometric-orbit period stabilization
  $T(a, q, p^n) = C_1 p^n$ over $\mathbb{N}$, $\mathbb{Q}$, and $\mathbb{R}$, with pure
  periodicity and injectivity on $[0, T_n)$.
- `ZMod.mulOrbitCard_one_three_two_pow`, `ZMod.mulOrbitCard_two_five_six_pow`: concrete
  non-vacuity and sharpness witnesses at $(p, q, a) = (2, 3, 1)$ (showing $T_3 \ne 2 T_2$) and
  composite base $(p, q, a) = (6, 5, 2)$ (showing delayed stabilization $T_4 \ne 6 T_3$ and
  $T_n = \frac{1}{24} \cdot 6^n$ for $n \ge 4$).
-/

public section

namespace ZMod

/-! ### 1. Geometric Orbits and Modular Cancellation -/

/-- The cardinality of the geometric orbit `{(a * q ^ k : ZMod m) | k : ℕ}` in `ZMod m`. -/
@[expose]
noncomputable def mulOrbitCard (a q m : ℕ) : ℕ :=
  Nat.card (Set.range (fun k : ℕ ↦ ((a * q ^ k : ℕ) : ZMod m)))

/-- Definitional equality for `ZMod.mulOrbitCard`. -/
lemma mulOrbitCard_def (a q m : ℕ) :
    mulOrbitCard a q m = Nat.card (Set.range (fun k : ℕ ↦ ((a * q ^ k : ℕ) : ZMod m))) :=
  rfl

/-- Modulo `1`, every geometric orbit is a singleton. -/
@[simp]
theorem mulOrbitCard_mod_one (a q : ℕ) : mulOrbitCard a q 1 = 1 := by
  rw [mulOrbitCard_def]
  have hrange : Set.range (fun k : ℕ ↦ ((a * q ^ k : ℕ) : ZMod 1)) = {(0 : ZMod 1)} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun hx ↦ ⟨0, by rw [hx]; exact Subsingleton.elim _ _⟩⟩
  rw [hrange]
  simp

/-- When the multiplier `a = 0`, every geometric orbit is a singleton. -/
@[simp]
theorem mulOrbitCard_zero_left (q m : ℕ) : mulOrbitCard 0 q m = 1 := by
  rw [mulOrbitCard_def]
  have hrange : Set.range (fun k : ℕ ↦ ((0 * q ^ k : ℕ) : ZMod m)) = {(0 : ZMod m)} := by
    ext x
    simp
  rw [hrange]
  simp

/-- When the ratio `q = 1`, every geometric orbit is a singleton. -/
@[simp]
theorem mulOrbitCard_one_right (a m : ℕ) : mulOrbitCard a 1 m = 1 := by
  rw [mulOrbitCard_def]
  have hrange : Set.range (fun k : ℕ ↦ ((a * 1 ^ k : ℕ) : ZMod m)) = {(a : ZMod m)} := by
    ext x
    simp
  rw [hrange]
  simp

/-- Cancellation of a positive multiplier `a` modulo `M`: for `1 ≤ a`, two geometric-orbit terms
`a * q ^ k` and `a * q ^ l` agree in `ZMod M` if and only if `q ^ k` and `q ^ l` agree in
`ZMod (M / Nat.gcd a M)`. -/
theorem natCast_mul_pow_eq_iff_pow_eq {a : ℕ} (ha : 1 ≤ a) (M q k l : ℕ) :
    ((a * q ^ k : ℕ) : ZMod M) = ((a * q ^ l : ℕ) : ZMod M) ↔
      ((q ^ k : ℕ) : ZMod (M / Nat.gcd a M)) = ((q ^ l : ℕ) : ZMod (M / Nat.gcd a M)) := by
  set g := Nat.gcd a M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M ha
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  set a' := a / g
  set m := M / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a M)).symm
  have hM_eq : M = g * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a M)).symm
  have hcop : IsCoprime (a' : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hg_pos)
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff,
    ← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hsub : ((a * q ^ l : ℕ) : ℤ) - ((a * q ^ k : ℕ) : ℤ) =
      (g : ℤ) * ((a' : ℤ) * (((q ^ l : ℕ) : ℤ) - ((q ^ k : ℕ) : ℤ))) := by
    conv_lhs => rw [ha_eq]
    push_cast
    ring
  rw [hM_eq, Nat.cast_mul, hsub, Int.mul_dvd_mul_iff_left hg_ne]
  exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h (a' : ℤ)⟩

private lemma orbit_modEq_iff_of_coprime {a M q k l : ℕ} (ha : 1 ≤ a) (hM : 0 < M)
    (hMq : M.Coprime q) :
    ((a * q ^ k : ℕ) : ZMod M) = ((a * q ^ l : ℕ) : ZMod M) ↔
      k % orderOf (q : ZMod (M / Nat.gcd a M)) = l % orderOf (q : ZMod (M / Nat.gcd a M)) := by
  set m := M / Nat.gcd a M
  have hm_dvd : m ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a M)
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hM
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hqm : q.Coprime m := (hMq.coprime_dvd_left hm_dvd).symm
  let u : (ZMod m)ˣ := unitOfCoprime q hqm
  have hu_ord : orderOf u = orderOf (q : ZMod m) := by
    rw [← orderOf_units, coe_unitOfCoprime]
  rw [natCast_mul_pow_eq_iff_pow_eq ha M q k l]
  have hcoe : ∀ r : ℕ, ((q ^ r : ℕ) : ZMod m) = (((u ^ r : (ZMod m)ˣ) : ZMod m)) := by
    intro r
    rw [Units.val_pow_eq_pow_val, coe_unitOfCoprime, Nat.cast_pow]
  rw [hcoe k, hcoe l, Units.val_inj, pow_inj_mod, hu_ord]

/-- For `1 ≤ a`, `0 < M`, and `M.Coprime q`, the geometric-orbit cardinality `mulOrbitCard a q M`
equals the multiplicative order of `q` modulo `M / Nat.gcd a M`. -/
theorem mulOrbitCard_eq_orderOf {a M q : ℕ} (ha : 1 ≤ a) (hM : 0 < M) (hMq : M.Coprime q) :
    mulOrbitCard a q M = orderOf (q : ZMod (M / Nat.gcd a M)) := by
  set m := M / Nat.gcd a M
  set T := orderOf (q : ZMod m)
  have hm_dvd : m ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a M)
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hM
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hqm : q.Coprime m := (hMq.coprime_dvd_left hm_dvd).symm
  have hT_pos : 0 < T := by
    change 0 < orderOf (q : ZMod m)
    rw [← coe_unitOfCoprime q hqm, orderOf_units]
    exact orderOf_pos _
  let f : ℕ → ZMod M := fun k ↦ ((a * q ^ k : ℕ) : ZMod M)
  have hiff : ∀ k l : ℕ, f k = f l ↔ k % T = l % T :=
    fun k l ↦ orbit_modEq_iff_of_coprime ha hM hMq
  let φ : Fin T → Set.range f := fun i ↦ ⟨f i.val, i.val, rfl⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨y, k, hk⟩ ↦ ?_⟩
    · have hmod := (hiff i.val j.val).mp (congrArg Subtype.val hij)
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
      exact Fin.ext hmod
    · refine ⟨⟨k % T, Nat.mod_lt k hT_pos⟩, Subtype.ext ?_⟩
      dsimp only [φ]
      rw [← hk, hiff, Nat.mod_mod]
  rw [mulOrbitCard_def, ← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_fin]

/-- For `1 ≤ a`, `0 < M`, and `M.Coprime q`, the geometric-orbit cardinality is strictly
positive. -/
theorem mulOrbitCard_pos {a M q : ℕ} (ha : 1 ≤ a) (hM : 0 < M) (hMq : M.Coprime q) :
    0 < mulOrbitCard a q M := by
  rw [mulOrbitCard_eq_orderOf ha hM hMq]
  set m := M / Nat.gcd a M
  have hm_dvd : m ∣ M := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a M)
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hM
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hqm : q.Coprime m := (hMq.coprime_dvd_left hm_dvd).symm
  rw [← coe_unitOfCoprime q hqm, orderOf_units]
  exact orderOf_pos _

/-- Pure periodicity of the geometric orbit at period `mulOrbitCard a q M`. -/
theorem natCast_mul_pow_mulOrbitCard {a M q : ℕ} (ha : 1 ≤ a) (hM : 0 < M)
    (hMq : M.Coprime q) :
    ((a * q ^ mulOrbitCard a q M : ℕ) : ZMod M) = ((a : ℕ) : ZMod M) := by
  have h := (orbit_modEq_iff_of_coprime ha hM hMq
    (k := mulOrbitCard a q M) (l := 0)).mpr
    (by rw [mulOrbitCard_eq_orderOf ha hM hMq, Nat.mod_self, Nat.zero_mod])
  simpa using h

/-- Shift periodicity of the geometric orbit by `mulOrbitCard a q M`. -/
theorem natCast_mul_pow_add_mulOrbitCard {a M q : ℕ} (ha : 1 ≤ a) (hM : 0 < M)
    (hMq : M.Coprime q) (k : ℕ) :
    ((a * q ^ (k + mulOrbitCard a q M) : ℕ) : ZMod M) = ((a * q ^ k : ℕ) : ZMod M) := by
  rw [orbit_modEq_iff_of_coprime ha hM hMq, mulOrbitCard_eq_orderOf ha hM hMq,
    Nat.add_mod_right]

/-- Modulo reduction of exponents in the geometric orbit by `mulOrbitCard a q M`. -/
theorem natCast_mul_pow_mod_mulOrbitCard {a M q : ℕ} (ha : 1 ≤ a) (hM : 0 < M)
    (hMq : M.Coprime q) (k : ℕ) :
    ((a * q ^ (k % mulOrbitCard a q M) : ℕ) : ZMod M) = ((a * q ^ k : ℕ) : ZMod M) := by
  rw [orbit_modEq_iff_of_coprime ha hM hMq, mulOrbitCard_eq_orderOf ha hM hMq, Nat.mod_mod]

/-- Exact congruence criterion for geometric-orbit terms modulo `M`. -/
theorem natCast_mul_pow_eq_iff_modEq {a M q : ℕ} (ha : 1 ≤ a) (hM : 0 < M)
    (hMq : M.Coprime q) (k l : ℕ) :
    ((a * q ^ k : ℕ) : ZMod M) = ((a * q ^ l : ℕ) : ZMod M) ↔
      k % mulOrbitCard a q M = l % mulOrbitCard a q M := by
  rw [orbit_modEq_iff_of_coprime ha hM hMq, mulOrbitCard_eq_orderOf ha hM hMq]

/-- Distinctness of the first `mulOrbitCard a q M` geometric-orbit terms in `ZMod M`. -/
theorem natCast_mul_pow_ne_of_lt_mulOrbitCard {a M q : ℕ} (ha : 1 ≤ a) (hM : 0 < M)
    (hMq : M.Coprime q) {k l : ℕ} (hk : k < mulOrbitCard a q M)
    (hl : l < mulOrbitCard a q M) (hkl : k ≠ l) :
    ((a * q ^ k : ℕ) : ZMod M) ≠ ((a * q ^ l : ℕ) : ZMod M) := by
  intro heq
  rw [natCast_mul_pow_eq_iff_modEq ha hM hMq, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hl] at heq
  exact hkl heq

/-! ### 2. Chinese Remainder Decomposition of Multiplicative Orders -/

/-- Multiplicative order modulo a coprime product `a * b` equals the least common multiple of the
multiplicative orders modulo `a` and `b`. -/
theorem orderOf_natCast_mul_eq_lcm {a b : ℕ} (hab : a.Coprime b) (q : ℕ) :
    orderOf (q : ZMod (a * b)) = Nat.lcm (orderOf (q : ZMod a)) (orderOf (q : ZMod b)) := by
  let e : ZMod (a * b) ≃* ZMod a × ZMod b := (ZMod.chineseRemainder hab).toMulEquiv
  have he : e (q : ZMod (a * b)) = ((q : ZMod a), (q : ZMod b)) := by
    exact map_natCast (ZMod.chineseRemainder hab) q
  rw [← e.orderOf_eq (q : ZMod (a * b)), he, Prod.orderOf_mk]

/-- Multiplicative order modulo a finite product of pairwise coprime moduli equals the `Finset.lcm`
of the multiplicative orders modulo each factor. -/
theorem orderOf_natCast_prod_eq_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : (s : Set ι).Pairwise fun i j ↦ (f i).Coprime (f j)) (q : ℕ) :
    orderOf (q : ZMod (∏ i ∈ s, f i)) = s.lcm fun i ↦ orderOf (q : ZMod (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.lcm_empty]
    exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ 1)
  | @insert x s hx ih =>
    have hf_s : (s : Set ι).Pairwise fun i j ↦ (f i).Coprime (f j) :=
      hf.mono (Finset.coe_subset.mpr (Finset.subset_insert x s))
    have hcop : (f x).Coprime (∏ i ∈ s, f i) := Nat.Coprime.prod_right fun i hi ↦
      hf (Finset.mem_insert_self x s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi hx).symm
    rw [Finset.prod_insert hx, orderOf_natCast_mul_eq_lcm hcop q, ih hf_s, Finset.lcm_insert]
    rfl

/-- Prime-power CRT decomposition of multiplicative order modulo any nonzero `m : ℕ`. -/
theorem orderOf_natCast_eq_lcm_primeFactors {m : ℕ} (hm : m ≠ 0) (q : ℕ) :
    orderOf (q : ZMod m) =
      m.primeFactors.lcm fun ℓ ↦ orderOf (q : ZMod (ℓ ^ m.factorization ℓ)) := by
  have hprod : ∏ ℓ ∈ m.primeFactors, ℓ ^ m.factorization ℓ = m := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm
  have hpair : (m.primeFactors : Set ℕ).Pairwise
      fun ℓ₁ ℓ₂ ↦ (ℓ₁ ^ m.factorization ℓ₁).Coprime (ℓ₂ ^ m.factorization ℓ₂) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hℓ₁)
      (Nat.prime_of_mem_primeFactors hℓ₂)).mpr hne).pow _ _
  conv_lhs => rw [← hprod]
  exact orderOf_natCast_prod_eq_lcm m.primeFactors (fun ℓ ↦ ℓ ^ m.factorization ℓ) hpair q

/-! ### 3. Lifting-the-Exponent Prime-Power Order Stabilization -/

private lemma orderOf_natCast_prime_pos {ℓ q : ℕ} (hℓ : ℓ.Prime) (hcop : ℓ.Coprime q) :
    0 < orderOf (q : ZMod ℓ) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [← coe_unitOfCoprime q hcop.symm, orderOf_units]
  exact orderOf_pos _

private lemma orderOf_natCast_primePow_pos {ℓ q k : ℕ} (hℓ : ℓ.Prime) (hcop : ℓ.Coprime q) :
    0 < orderOf (q : ZMod (ℓ ^ k)) := by
  have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.ne_zero⟩
  rw [← coe_unitOfCoprime q (hcop.symm.pow_right k), orderOf_units]
  exact orderOf_pos _

private lemma orderOf_natCast_primePow_dvd_iff_pos {ℓ q k n : ℕ} (hℓ : ℓ.Prime) (hq : 1 < q)
    (hn : 1 ≤ n) :
    orderOf (q : ZMod (ℓ ^ k)) ∣ n ↔ k ≤ multiplicity ℓ (q ^ n - 1) := by
  have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.ne_zero⟩
  have hqn_gt1 : 1 < q ^ n := Nat.one_lt_pow (by omega) hq
  have hqn_ne : q ^ n - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hqn_gt1
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow]
  have hiff : ((q ^ n : ℕ) : ZMod (ℓ ^ k)) = 1 ↔ ℓ ^ k ∣ q ^ n - 1 := by
    rw [← Nat.cast_one (R := ZMod (ℓ ^ k)), ← sub_eq_zero, ← Nat.cast_sub hqn_gt1.le,
      ZMod.natCast_eq_zero_iff]
  rw [hiff, Nat.pow_dvd_iff_le_multiplicity hℓ.ne_one hqn_ne]

private lemma orderOf_natCast_prime_dvd_orderOf_primePow {ℓ q k : ℕ} (hℓ : ℓ.Prime) (hq : 1 < q)
    (hcop : ℓ.Coprime q) (hk : 1 ≤ k) :
    orderOf (q : ZMod ℓ) ∣ orderOf (q : ZMod (ℓ ^ k)) := by
  have hpos : 1 ≤ orderOf (q : ZMod (ℓ ^ k)) := orderOf_natCast_primePow_pos hℓ hcop
  have hk_le := (orderOf_natCast_primePow_dvd_iff_pos hℓ hq hpos).mp dvd_rfl
  have h1_le : 1 ≤ multiplicity ℓ (q ^ orderOf (q : ZMod (ℓ ^ k)) - 1) := hk.trans hk_le
  have hpow1 := (orderOf_natCast_primePow_dvd_iff_pos hℓ hq hpos).mpr h1_le
  rwa [pow_one] at hpow1

private lemma one_le_multiplicity_pow_orderOf_sub_one {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : 1 < q)
    (hcop : ℓ.Coprime q) :
    1 ≤ multiplicity ℓ (q ^ orderOf (q : ZMod ℓ) - 1) := by
  have hpos : 1 ≤ orderOf (q : ZMod ℓ) := orderOf_natCast_prime_pos hℓ hcop
  have hdvd1 : orderOf (q : ZMod (ℓ ^ 1)) ∣ orderOf (q : ZMod ℓ) := by rw [pow_one]
  exact (orderOf_natCast_primePow_dvd_iff_pos hℓ hq hpos).mp hdvd1

private lemma multiplicity_pow_sub_one_pow_of_odd {ℓ q d m : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hq : 1 < q) (hcop : ℓ.Coprime q) (hd : 0 < d) (hm : m ≠ 0) (hdvd : ℓ ∣ q ^ d - 1) :
    multiplicity ℓ (q ^ (d * m) - 1) = multiplicity ℓ (q ^ d - 1) + multiplicity ℓ m := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hqd_gt1 : 1 < q ^ d := Nat.one_lt_pow hd.ne' hq
  have hnotdvd : ¬ ℓ ∣ q ^ d := fun h ↦ by
    have hp : ℓ ∣ q := hℓ.dvd_of_dvd_pow h
    exact (Nat.Prime.dvd_iff_not_coprime hℓ).mp hp hcop
  have heq : q ^ (d * m) - 1 = (q ^ d) ^ m - 1 ^ m := by rw [← pow_mul, one_pow]
  rw [heq]
  exact Nat.multiplicity_pow_sub_pow hodd hqd_gt1 hdvd hnotdvd hm

/-- Below the lifting-the-exponent threshold $v_\ell(q^{\mathrm{ord}_\ell(q)} - 1)$, the
multiplicative order of $q$ modulo $\ell^k$ for a prime $\ell$ remains constant at
$\mathrm{ord}_\ell(q)$. -/
theorem orderOf_natCast_prime_pow_of_le {ℓ q k : ℕ} (hℓ : ℓ.Prime)
    (hq : 1 < q) (hcop : ℓ.Coprime q) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ multiplicity ℓ (q ^ orderOf (q : ZMod ℓ) - 1)) :
    orderOf (q : ZMod (ℓ ^ k)) = orderOf (q : ZMod ℓ) := by
  have hd_pos : 1 ≤ orderOf (q : ZMod ℓ) := orderOf_natCast_prime_pos hℓ hcop
  refine Nat.dvd_antisymm ?_ (orderOf_natCast_prime_dvd_orderOf_primePow hℓ hq hcop hk₁)
  exact (orderOf_natCast_primePow_dvd_iff_pos hℓ hq hd_pos).mpr hk₂

/-- Above the lifting-the-exponent threshold $v_\ell(q^{\mathrm{ord}_\ell(q)} - 1)$, the
multiplicative order of $q$ modulo $\ell^k$ for an odd prime $\ell$ scales by $\ell^{k - v}$. -/
theorem orderOf_natCast_prime_pow_of_odd {ℓ q k : ℕ} (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hq : 1 < q) (hcop : ℓ.Coprime q)
    (hk : multiplicity ℓ (q ^ orderOf (q : ZMod ℓ) - 1) ≤ k) :
    orderOf (q : ZMod (ℓ ^ k)) =
      orderOf (q : ZMod ℓ) * ℓ ^ (k - multiplicity ℓ (q ^ orderOf (q : ZMod ℓ) - 1)) := by
  set d := orderOf (q : ZMod ℓ)
  set v := multiplicity ℓ (q ^ d - 1)
  have hd_pos : 1 ≤ d := orderOf_natCast_prime_pos hℓ hcop
  have hd_ne : d ≠ 0 := by omega
  have hv_pos : 1 ≤ v := one_le_multiplicity_pow_orderOf_sub_one hℓ hq hcop
  have hk_pos : 1 ≤ k := hv_pos.trans hk
  have hdvd_d : ℓ ∣ q ^ d - 1 := by
    rw [← pow_one ℓ]
    exact (Nat.pow_dvd_iff_le_multiplicity hℓ.ne_one
      (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hd_ne hq))).mpr hv_pos
  refine Nat.dvd_antisymm ?_ ?_
  · have hm_ne : ℓ ^ (k - v) ≠ 0 := pow_ne_zero _ hℓ.ne_zero
    have hn_pos : 1 ≤ d * ℓ ^ (k - v) := Nat.mul_pos hd_pos (Nat.one_le_pow _ _ hℓ.pos)
    rw [orderOf_natCast_primePow_dvd_iff_pos hℓ hq hn_pos,
      multiplicity_pow_sub_one_pow_of_odd hℓ hodd hq hcop hd_pos hm_ne hdvd_d,
      multiplicity_pow_self hℓ.ne_zero (Prime.not_isUnit hℓ.prime)]
    omega
  · set n := orderOf (q : ZMod (ℓ ^ k))
    have hn_pos : 1 ≤ n := orderOf_natCast_primePow_pos hℓ hcop
    obtain ⟨m, hm_eq⟩ := orderOf_natCast_prime_dvd_orderOf_primePow hℓ hq hcop hk_pos
    have hm_ne : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hm_eq
      change n = 0 at hm_eq
      omega
    have hk_le : k ≤ multiplicity ℓ (q ^ n - 1) :=
      (orderOf_natCast_primePow_dvd_iff_pos hℓ hq hn_pos).mp dvd_rfl
    have hn_dm : n = d * m := hm_eq
    rw [hn_dm, multiplicity_pow_sub_one_pow_of_odd hℓ hodd hq hcop hd_pos hm_ne hdvd_d] at hk_le
    have hkv_le : k - v ≤ multiplicity ℓ m := by omega
    have hpow_dvd : ℓ ^ (k - v) ∣ m :=
      (Nat.pow_dvd_iff_le_multiplicity hℓ.ne_one hm_ne).mpr hkv_le
    rw [hn_dm]
    exact Nat.mul_dvd_mul_left d hpow_dvd

private lemma multiplicity_eq_zero_of_not_dvd {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 0) (h : ¬ a ∣ b) :
    multiplicity a b = 0 := by
  by_contra hne
  have h1 : 1 ≤ multiplicity a b := Nat.one_le_iff_ne_zero.mpr hne
  exact h (pow_one a ▸ (Nat.pow_dvd_iff_le_multiplicity ha hb).mpr h1)

private lemma multiplicity_mul_of_prime {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity p (a * b) = multiplicity p a + multiplicity p b :=
  multiplicity_mul hp.prime
    (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.pos_of_ne_zero (mul_ne_zero ha hb)⟩)

private lemma geom_sum_mul_sub_one (q n : ℕ) :
    (∑ i ∈ Finset.range n, q ^ i) * (q - 1) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    rcases eq_or_ne q 0 with rfl | hq
    · cases k <;> simp
    · have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q (Nat.pos_of_ne_zero hq)
      have h2 : q ^ k ≤ q ^ k * q := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hq)
      zify [h1, h2, (by omega : 1 ≤ q)]
      rw [Nat.cast_sub (by nlinarith : 1 ≤ q ^ k * q)]
      push_cast
      ring

private lemma multiplicity_two_pow_sub_one_of_odd {q n : ℕ} (hq : 1 < q)
    (hcop : (2 : ℕ).Coprime q) (hn : Odd n) :
    multiplicity 2 (q ^ n - 1) = multiplicity 2 (q - 1) := by
  have hq_odd : Odd q := Nat.coprime_two_left.mp hcop
  have hgeom : (∑ i ∈ Finset.range n, q ^ i) * (q - 1) = q ^ n - 1 :=
    geom_sum_mul_sub_one q n
  have hsum_odd : Odd (∑ i ∈ Finset.range n, q ^ i) := by
    rw [Nat.odd_iff, Finset.sum_nat_mod]
    have h1 : ∀ i ∈ Finset.range n, q ^ i % 2 = 1 := fun i _ ↦ by
      rw [Nat.pow_mod, Nat.odd_iff.mp hq_odd, one_pow, Nat.one_mod]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Nat.odd_iff.mp hn]
  have hsum_mod : (∑ i ∈ Finset.range n, q ^ i) % 2 = 1 := Nat.odd_iff.mp hsum_odd
  have hsum_ne : ∑ i ∈ Finset.range n, q ^ i ≠ 0 := by omega
  have hsum_not_dvd : ¬ 2 ∣ ∑ i ∈ Finset.range n, q ^ i := by omega
  rw [← hgeom, multiplicity_mul_of_prime Nat.prime_two hsum_ne (by omega),
    multiplicity_eq_zero_of_not_dvd (by decide) hsum_ne hsum_not_dvd, zero_add]

private lemma multiplicity_two_add_one_of_mod_four_eq_one {q : ℕ} (hmod : q % 4 = 1) :
    multiplicity 2 (q + 1) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Nat.le_of_not_lt fun hlt ↦ ?_
    have hdvd4 : 2 ^ 2 ∣ q + 1 :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr hlt
    omega
  · rw [← pow_one 2]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by omega)

private lemma two_le_multiplicity_two_sub_one_of_mod_four_eq_one {q : ℕ} (hq : 1 < q)
    (hmod : q % 4 = 1) :
    2 ≤ multiplicity 2 (q - 1) := by
  have hdvd : 2 ^ 2 ∣ q - 1 := by omega
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd

private lemma multiplicity_two_pow_sub_one_of_mod_four_eq_one {q n : ℕ} (hq : 1 < q)
    (hmod : q % 4 = 1) (hn : 1 ≤ n) :
    multiplicity 2 (q ^ n - 1) = multiplicity 2 (q - 1) + multiplicity 2 n := by
  have hcop : (2 : ℕ).Coprime q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hnot2 : ¬ 2 ∣ q := by omega
  rcases Nat.even_or_odd n with heven | hodd
  · have h := Nat.multiplicity_pow_two_sub_one hq hnot2 (by omega) heven
    rw [multiplicity_two_add_one_of_mod_four_eq_one hmod] at h
    omega
  · have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
    have hn_not_dvd : ¬ 2 ∣ n := by omega
    rw [multiplicity_two_pow_sub_one_of_odd hq hcop hodd,
      multiplicity_eq_zero_of_not_dvd (by decide) (by omega) hn_not_dvd, add_zero]

/-- Below the 2-adic threshold $v_2(q - 1)$ when $q \equiv 1 \pmod 4$, the multiplicative order
of $q$ modulo $2^k$ is $1$. -/
theorem orderOf_natCast_two_pow_of_mod_four_eq_one_le {q k : ℕ} (hq : 1 < q) (hmod : q % 4 = 1)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ multiplicity 2 (q - 1)) :
    orderOf (q : ZMod (2 ^ k)) = 1 := by
  have h2k_gt1 : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
  have : NeZero (2 ^ k) := ⟨by omega⟩
  rw [orderOf_eq_one_iff, ← Nat.cast_one (R := ZMod (2 ^ k)), ← sub_eq_zero,
    ← Nat.cast_sub hq.le, ZMod.natCast_eq_zero_iff]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr hk₂

/-- Above the 2-adic threshold $v_2(q - 1)$ when $q \equiv 1 \pmod 4$, the multiplicative order
of $q$ modulo $2^k$ equals $2^{k - v_2(q - 1)}$. -/
theorem orderOf_natCast_two_pow_of_mod_four_eq_one {q k : ℕ} (hq : 1 < q) (hmod : q % 4 = 1)
    (hk : multiplicity 2 (q - 1) ≤ k) :
    orderOf (q : ZMod (2 ^ k)) = 2 ^ (k - multiplicity 2 (q - 1)) := by
  set v := multiplicity 2 (q - 1)
  have hv : 2 ≤ v := two_le_multiplicity_two_sub_one_of_mod_four_eq_one hq hmod
  have hk_pos : 1 ≤ k := by omega
  have hcop : (2 : ℕ).Coprime q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  refine Nat.dvd_antisymm ?_ ?_
  · have hn_pos : 1 ≤ 2 ^ (k - v) := Nat.one_le_pow _ _ (by decide)
    rw [orderOf_natCast_primePow_dvd_iff_pos Nat.prime_two hq hn_pos,
      multiplicity_two_pow_sub_one_of_mod_four_eq_one hq hmod hn_pos,
      multiplicity_pow_self (by decide) (Prime.not_isUnit Nat.prime_two.prime)]
    omega
  · set n := orderOf (q : ZMod (2 ^ k))
    have hn_pos : 1 ≤ n := orderOf_natCast_primePow_pos Nat.prime_two hcop
    have hk_le : k ≤ multiplicity 2 (q ^ n - 1) :=
      (orderOf_natCast_primePow_dvd_iff_pos Nat.prime_two hq hn_pos).mp dvd_rfl
    rw [multiplicity_two_pow_sub_one_of_mod_four_eq_one hq hmod hn_pos] at hk_le
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr (by omega)

private lemma multiplicity_two_sub_one_of_mod_four_eq_three {q : ℕ} (hq : 1 < q)
    (hmod : q % 4 = 3) :
    multiplicity 2 (q - 1) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Nat.le_of_not_lt fun hlt ↦ ?_
    have hdvd4 : 2 ^ 2 ∣ q - 1 :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr hlt
    omega
  · rw [← pow_one 2]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp (by omega)

private lemma two_le_multiplicity_two_add_one_of_mod_four_eq_three {q : ℕ} (hmod : q % 4 = 3) :
    2 ≤ multiplicity 2 (q + 1) := by
  have hdvd : 2 ^ 2 ∣ q + 1 := by omega
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd

private lemma even_of_two_pow_dvd_sub_one_of_mod_four_eq_three {q k n : ℕ} (hq : 1 < q)
    (hmod : q % 4 = 3) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hdvd : orderOf (q : ZMod (2 ^ k)) ∣ n) :
    Even n := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact heven
  · exfalso
    have hcop : (2 : ℕ).Coprime q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    have hk_le : k ≤ multiplicity 2 (q ^ n - 1) :=
      (orderOf_natCast_primePow_dvd_iff_pos Nat.prime_two hq hn).mp hdvd
    rw [multiplicity_two_pow_sub_one_of_odd hq hcop hodd,
      multiplicity_two_sub_one_of_mod_four_eq_three hq hmod] at hk_le
    omega

/-- Below the 2-adic threshold $v_2(q + 1) + 1$ when $q \equiv 3 \pmod 4$ and $2 \le k$, the
multiplicative order of $q$ modulo $2^k$ is $2$. -/
theorem orderOf_natCast_two_pow_of_mod_four_eq_three_le {q k : ℕ} (hq : 1 < q) (hmod : q % 4 = 3)
    (hk₁ : 2 ≤ k) (hk₂ : k ≤ multiplicity 2 (q + 1) + 1) :
    orderOf (q : ZMod (2 ^ k)) = 2 := by
  have hcop : (2 : ℕ).Coprime q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hnot2 : ¬ 2 ∣ q := by omega
  set n := orderOf (q : ZMod (2 ^ k))
  have hn_pos : 1 ≤ n := orderOf_natCast_primePow_pos Nat.prime_two hcop
  have hn_even : Even n :=
    even_of_two_pow_dvd_sub_one_of_mod_four_eq_three hq hmod hk₁ hn_pos dvd_rfl
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp hn_even
  have hn_dvd_2 : n ∣ 2 := by
    rw [orderOf_natCast_primePow_dvd_iff_pos Nat.prime_two hq (by decide)]
    have h := Nat.multiplicity_pow_two_sub_one hq hnot2 (by decide) even_two
    rw [multiplicity_two_sub_one_of_mod_four_eq_three hq hmod] at h
    have hm2 : multiplicity 2 2 = 1 :=
      multiplicity_pow_self (n := 1) (by decide) (Prime.not_isUnit Nat.prime_two.prime)
    omega
  exact Nat.dvd_antisymm hn_dvd_2 h2_dvd_n

/-- Above the 2-adic threshold $v_2(q + 1) + 1$ when $q \equiv 3 \pmod 4$, the multiplicative order
of $q$ modulo $2^k$ equals $2^{k - v_2(q + 1)}$. -/
theorem orderOf_natCast_two_pow_of_mod_four_eq_three {q k : ℕ} (hq : 1 < q) (hmod : q % 4 = 3)
    (hk : multiplicity 2 (q + 1) + 1 ≤ k) :
    orderOf (q : ZMod (2 ^ k)) = 2 ^ (k - multiplicity 2 (q + 1)) := by
  set v := multiplicity 2 (q + 1)
  have hv : 2 ≤ v := two_le_multiplicity_two_add_one_of_mod_four_eq_three hmod
  have hk_ge3 : 3 ≤ k := by omega
  have hcop : (2 : ℕ).Coprime q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hnot2 : ¬ 2 ∣ q := by omega
  refine Nat.dvd_antisymm ?_ ?_
  · have hkv_pos : 1 ≤ k - v := by omega
    have hn_pos : 1 ≤ 2 ^ (k - v) := Nat.one_le_pow _ _ (by decide)
    have hn_even : Even (2 ^ (k - v)) := Even.pow_of_ne_zero even_two (by omega)
    rw [orderOf_natCast_primePow_dvd_iff_pos Nat.prime_two hq hn_pos]
    have h := Nat.multiplicity_pow_two_sub_one hq hnot2 (by omega) hn_even
    rw [multiplicity_two_sub_one_of_mod_four_eq_three hq hmod,
      multiplicity_pow_self (by decide) (Prime.not_isUnit Nat.prime_two.prime)] at h
    omega
  · set n := orderOf (q : ZMod (2 ^ k))
    have hn_pos : 1 ≤ n := orderOf_natCast_primePow_pos Nat.prime_two hcop
    have hn_even : Even n :=
      even_of_two_pow_dvd_sub_one_of_mod_four_eq_three hq hmod (by omega) hn_pos dvd_rfl
    have hk_le : k ≤ multiplicity 2 (q ^ n - 1) :=
      (orderOf_natCast_primePow_dvd_iff_pos Nat.prime_two hq hn_pos).mp dvd_rfl
    have h := Nat.multiplicity_pow_two_sub_one hq hnot2 (by omega) hn_even
    rw [multiplicity_two_sub_one_of_mod_four_eq_three hq hmod] at h
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mpr (by omega)

/-- Unified prime-power multiplicative order stabilization: for every prime $\ell$ and integer
$q > 1$ coprime to $\ell$, there exist $k_0 \ge 1$ and $c \ge 1$ such that
$\mathrm{ord}_{\ell^k}(q) = c \cdot \ell^{k - k_0}$ for all $k \ge k_0$. -/
theorem exists_orderOf_natCast_prime_pow_eq_mul_pow {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : 1 < q)
    (hcop : ℓ.Coprime q) :
    ∃ k₀ c : ℕ, 1 ≤ k₀ ∧ 1 ≤ c ∧ ∀ k ≥ k₀, orderOf (q : ZMod (ℓ ^ k)) = c * ℓ ^ (k - k₀) := by
  rcases Nat.even_or_odd ℓ with heven | hodd
  · have hℓ2 : ℓ = 2 := (Nat.Prime.even_iff hℓ).mp heven
    subst hℓ2
    have hodd_q : q % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_left.mp hcop)
    have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · refine ⟨multiplicity 2 (q - 1), 1, ?_, le_rfl, fun k hk ↦ ?_⟩
      · have := two_le_multiplicity_two_sub_one_of_mod_four_eq_one hq h1
        omega
      · rw [one_mul]
        exact orderOf_natCast_two_pow_of_mod_four_eq_one hq h1 hk
    · refine ⟨multiplicity 2 (q + 1) + 1, 2, by omega, by decide, fun k hk ↦ ?_⟩
      rw [orderOf_natCast_two_pow_of_mod_four_eq_three hq h3 hk, ← pow_succ']
      congr 1
      omega
  · set d := orderOf (q : ZMod ℓ)
    set v := multiplicity ℓ (q ^ d - 1)
    exact ⟨v, d, one_le_multiplicity_pow_orderOf_sub_one hℓ hq hcop,
      orderOf_natCast_prime_pos hℓ hcop,
      fun k hk ↦ orderOf_natCast_prime_pow_of_odd hℓ hodd hq hcop hk⟩

end ZMod

/-! ### 4. Eventual Geometric-Orbit Period Stabilization and Witnesses -/

namespace Nat

/-- Stabilization of $\gcd(a, p^n)$ for $n \ge a \ge 1$. -/
theorem gcd_pow_eq_of_le {a p n : ℕ} (ha : 1 ≤ a) (hn : a ≤ n) :
    Nat.gcd a (p ^ n) = Nat.gcd a (p ^ a) := by
  rcases eq_or_ne p 0 with rfl | hp
  · have ha0 : a ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    rw [zero_pow hn0, zero_pow ha0]
  · refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left (by omega))
      (Nat.gcd_ne_zero_left (by omega)) fun ℓ ↦ ?_
    rw [Nat.factorization_gcd (by omega) (pow_ne_zero n hp),
      Nat.factorization_gcd (by omega) (pow_ne_zero a hp),
      Finsupp.inf_apply, Finsupp.inf_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases eq_or_ne (p.factorization ℓ) 0 with h0 | hpos
    · simp [h0]
    · have hℓ_dvd_p : ℓ ∣ p := Nat.dvd_of_factorization_pos hpos
      have hℓ_prime : ℓ.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpos)
      have hpf : 1 ≤ p.factorization ℓ := Nat.one_le_iff_ne_zero.mpr hpos
      have hpow_le : ℓ ^ a.factorization ℓ ≤ a :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a ℓ)
      have ha_le : a.factorization ℓ ≤ a := by
        have h1 : a.factorization ℓ < 2 ^ a.factorization ℓ := Nat.lt_two_pow_self
        have h2 : 2 ^ a.factorization ℓ ≤ ℓ ^ a.factorization ℓ :=
          Nat.pow_le_pow_left hℓ_prime.two_le _
        omega
      have h1 : a.factorization ℓ ≤ n * p.factorization ℓ := by nlinarith
      have h2 : a.factorization ℓ ≤ a * p.factorization ℓ := by nlinarith
      simp [min_eq_left h1, min_eq_left h2]

end Nat

namespace ZMod

private lemma factorization_lcm_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (ℓ : ℕ) :
    (s.lcm f).factorization ℓ = s.sup fun i ↦ (f i).factorization ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hfx : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hlcm_ne : s.lcm f ≠ 0 := by
      rw [ne_eq, Finset.lcm_eq_zero_iff]
      rintro ⟨i, hi, hfi⟩
      exact hfs i hi hfi
    rw [Finset.lcm_insert, Finset.sup_insert, lcm_eq_nat_lcm,
      Nat.factorization_lcm hfx hlcm_ne, Finsupp.sup_apply,
      ih hfs]

private lemma lcm_finset_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) : s.lcm f ≠ 0 := by
  rw [ne_eq, Finset.lcm_eq_zero_iff]
  rintro ⟨i, hi, hfi⟩
  exact hf i hi hfi

/-- Eventual multiplicative scaling $T_{n+1} = p T_n$ and $T_{n_0 + m} = p^m T_{n_0}$ of the
geometric-orbit cardinality $T_n = \mathrm{mulOrbitCard}(a, q, p^n)$ for coprime $p > 1, q > 1$
and $a \ge 1$. -/
theorem exists_mulOrbitCard_pow_eq_mul_pow {p q a : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hpq : p.Coprime q) (ha : 1 ≤ a) :
    ∃ n₀ : ℕ, a ≤ n₀ ∧
      (∀ n ≥ n₀, mulOrbitCard a q (p ^ (n + 1)) = p * mulOrbitCard a q (p ^ n)) ∧
      (∀ m : ℕ, mulOrbitCard a q (p ^ (n₀ + m)) = p ^ m * mulOrbitCard a q (p ^ n₀)) := by
  have hp_ne : p ≠ 0 := by omega
  set g₀ := Nat.gcd a (p ^ a)
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ ha
  have hg₀_dvd : g₀ ∣ p ^ a := Nat.gcd_dvd_right a (p ^ a)
  let M : ℕ → ℕ := fun n ↦ p ^ n / g₀
  have hM_eq : ∀ n ≥ a, p ^ n / Nat.gcd a (p ^ n) = M n := fun n hn ↦ by
    rw [Nat.gcd_pow_eq_of_le ha hn]
  have hM_mul : ∀ n ≥ a, g₀ * M n = p ^ n := fun n hn ↦
    Nat.mul_div_cancel' (hg₀_dvd.trans (Nat.pow_dvd_pow p hn))
  have hM_pos : ∀ n ≥ a, 0 < M n := fun n hn ↦ by
    have hpn_pos : 0 < p ^ n := pow_pos (by omega) n
    have := hM_mul n hn
    nlinarith
  have hM_succ : ∀ n ≥ a, M (n + 1) = p * M n := fun n hn ↦ by
    apply Nat.eq_of_mul_eq_mul_left hg₀_pos
    calc g₀ * M (n + 1) = p ^ (n + 1) := hM_mul (n + 1) (by omega)
      _ = p * p ^ n := pow_succ' p n
      _ = p * (g₀ * M n) := by rw [hM_mul n hn]
      _ = g₀ * (p * M n) := by ring
  have hM_primeFactors : ∀ n ≥ a, (M n).primeFactors ⊆ p.primeFactors := fun n hn ℓ hℓ ↦ by
    have hℓ_dvd_M : ℓ ∣ M n := Nat.dvd_of_mem_primeFactors hℓ
    have hℓ_dvd_pn : ℓ ∣ p ^ n := hℓ_dvd_M.trans ⟨g₀, by rw [mul_comm, hM_mul n hn]⟩
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hℓ,
        (Nat.prime_of_mem_primeFactors hℓ).dvd_of_dvd_pow hℓ_dvd_pn, hp_ne⟩
  have hM_fact_succ : ∀ n ≥ a, ∀ ℓ ∈ p.primeFactors,
      (M (n + 1)).factorization ℓ = (M n).factorization ℓ + p.factorization ℓ :=
    fun n hn ℓ _ ↦ by
      rw [hM_succ n hn, Nat.factorization_mul hp_ne (hM_pos n hn).ne', Finsupp.add_apply,
        add_comm]
  have hM_fact_ge : ∀ n ≥ a, ∀ ℓ ∈ p.primeFactors,
      n - a ≤ (M n).factorization ℓ := fun n hn ℓ hℓ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hM_fact_succ (a + k) (by omega) ℓ hℓ]
      have hpf : 1 ≤ p.factorization ℓ :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hℓ) hp_ne
          (Nat.dvd_of_mem_primeFactors hℓ)
      have := ih (by omega)
      omega
  have hex_stab : ∀ ℓ ∈ p.primeFactors,
      ∃ k₀ c : ℕ, 1 ≤ k₀ ∧ 1 ≤ c ∧ ∀ k ≥ k₀, orderOf (q : ZMod (ℓ ^ k)) = c * ℓ ^ (k - k₀) :=
    fun ℓ hℓ ↦
      exists_orderOf_natCast_prime_pow_eq_mul_pow (Nat.prime_of_mem_primeFactors hℓ) hq
        (hpq.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hℓ))
  choose k₀ c hk₀_pos hc_pos hc_eq using hex_stab
  let innerB : ℕ → ℕ := fun ℓ₀ ↦ p.primeFactors.sup fun ℓ' ↦
    if hℓ' : ℓ' ∈ p.primeFactors then (c ℓ' hℓ').factorization ℓ₀ else 0
  let B : ℕ := p.primeFactors.sup fun ℓ₀ ↦
    if hℓ₀ : ℓ₀ ∈ p.primeFactors then k₀ ℓ₀ hℓ₀ + innerB ℓ₀ else 0
  have hinner_ge : ∀ ℓ (hℓ : ℓ ∈ p.primeFactors) (r : ℕ),
      (c ℓ hℓ).factorization r ≤ innerB r := fun ℓ hℓ r ↦ by
    have h1 := Finset.le_sup (f := fun ℓ' ↦
      if hℓ' : ℓ' ∈ p.primeFactors then (c ℓ' hℓ').factorization r else 0) hℓ
    dsimp only [innerB]
    simp only [hℓ, ↓reduceDIte] at h1
    exact h1
  have hB_ge : ∀ ℓ (hℓ : ℓ ∈ p.primeFactors), k₀ ℓ hℓ + innerB ℓ ≤ B := fun ℓ hℓ ↦ by
    have h1 := Finset.le_sup (f := fun ℓ₀ ↦
      if hℓ₀ : ℓ₀ ∈ p.primeFactors then k₀ ℓ₀ hℓ₀ + innerB ℓ₀ else 0) hℓ
    dsimp only [B]
    simp only [hℓ, ↓reduceDIte] at h1
    exact h1
  have hstep : ∀ n ≥ a + B, mulOrbitCard a q (p ^ (n + 1)) = p * mulOrbitCard a q (p ^ n) := by
    intro n hn
    have hna : a ≤ n := by omega
    have hna1 : a ≤ n + 1 := by omega
    have hMn_ne : M n ≠ 0 := (hM_pos n hna).ne'
    have hMn1_ne : M (n + 1) ≠ 0 := (hM_pos (n + 1) hna1).ne'
    rw [mulOrbitCard_eq_orderOf ha (pow_pos (by omega) (n + 1)) (hpq.pow_left (n + 1)),
      mulOrbitCard_eq_orderOf ha (pow_pos (by omega) n) (hpq.pow_left n),
      hM_eq (n + 1) hna1, hM_eq n hna,
      orderOf_natCast_eq_lcm_primeFactors hMn1_ne q,
      orderOf_natCast_eq_lcm_primeFactors hMn_ne q]
    have hlcm_eq_pf : ∀ m ≥ a,
        ((M m).primeFactors.lcm fun ℓ ↦ orderOf (q : ZMod (ℓ ^ (M m).factorization ℓ))) =
        p.primeFactors.lcm fun ℓ ↦ orderOf (q : ZMod (ℓ ^ (M m).factorization ℓ)) := by
      intro m hm
      refine Nat.dvd_antisymm ?_ ?_
      · refine Finset.lcm_dvd fun ℓ hℓ ↦ ?_
        exact Finset.dvd_lcm (hM_primeFactors m hm hℓ)
      · refine Finset.lcm_dvd fun ℓ hℓ ↦ ?_
        by_cases hℓM : ℓ ∈ (M m).primeFactors
        · exact Finset.dvd_lcm hℓM
        · have hf0 : (M m).factorization ℓ = 0 := Finsupp.notMem_support_iff.mp hℓM
          have hsub1 : ((q : ℕ) : ZMod (ℓ ^ (M m).factorization ℓ)) = 1 :=
            @Subsingleton.elim (ZMod (ℓ ^ (M m).factorization ℓ))
              (by rw [hf0, pow_zero]; infer_instance) _ 1
          simp [orderOf_eq_one_iff.mpr hsub1]
    rw [hlcm_eq_pf (n + 1) hna1, hlcm_eq_pf n hna]
    let f₁ : ℕ → ℕ := fun ℓ ↦ orderOf (q : ZMod (ℓ ^ (M (n + 1)).factorization ℓ))
    let f₀ : ℕ → ℕ := fun ℓ ↦ orderOf (q : ZMod (ℓ ^ (M n).factorization ℓ))
    have hf₀_ne : ∀ ℓ ∈ p.primeFactors, f₀ ℓ ≠ 0 := fun ℓ hℓ ↦
      (orderOf_natCast_primePow_pos (Nat.prime_of_mem_primeFactors hℓ)
        (hpq.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hℓ))).ne'
    have hf₁_ne : ∀ ℓ ∈ p.primeFactors, f₁ ℓ ≠ 0 := fun ℓ hℓ ↦
      (orderOf_natCast_primePow_pos (Nat.prime_of_mem_primeFactors hℓ)
        (hpq.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hℓ))).ne'
    have hlcm₀_ne : p.primeFactors.lcm f₀ ≠ 0 := lcm_finset_ne_zero _ _ hf₀_ne
    have hlcm₁_ne : p.primeFactors.lcm f₁ ≠ 0 := lcm_finset_ne_zero _ _ hf₁_ne
    refine Nat.eq_of_factorization_eq hlcm₁_ne (mul_ne_zero hp_ne hlcm₀_ne) fun r ↦ ?_
    rw [Nat.factorization_mul hp_ne hlcm₀_ne, Finsupp.add_apply,
      factorization_lcm_finset p.primeFactors f₁ hf₁_ne r,
      factorization_lcm_finset p.primeFactors f₀ hf₀_ne r]
    have hval_f : ∀ ℓ (hℓ : ℓ ∈ p.primeFactors),
        f₀ ℓ = c ℓ hℓ * ℓ ^ ((M n).factorization ℓ - k₀ ℓ hℓ) ∧
        f₁ ℓ = ℓ ^ p.factorization ℓ * f₀ ℓ := fun ℓ hℓ ↦ by
      have hgeB : B ≤ (M n).factorization ℓ :=
        le_trans (by omega : B ≤ n - a) (hM_fact_ge n hna ℓ hℓ)
      have hk₀_le : k₀ ℓ hℓ ≤ (M n).factorization ℓ :=
        le_trans (Nat.le_add_right _ _) ((hB_ge ℓ hℓ).trans hgeB)
      have h0 : f₀ ℓ = c ℓ hℓ * ℓ ^ ((M n).factorization ℓ - k₀ ℓ hℓ) :=
        hc_eq ℓ hℓ _ hk₀_le
      have h1 : f₁ ℓ = c ℓ hℓ * ℓ ^ ((M (n + 1)).factorization ℓ - k₀ ℓ hℓ) :=
        hc_eq ℓ hℓ _ (hk₀_le.trans (by rw [hM_fact_succ n hna ℓ hℓ]; omega))
      refine ⟨h0, ?_⟩
      rw [h1, h0, hM_fact_succ n hna ℓ hℓ,
        show (M n).factorization ℓ + p.factorization ℓ - k₀ ℓ hℓ =
          p.factorization ℓ + ((M n).factorization ℓ - k₀ ℓ hℓ) by omega,
        pow_add]
      ring
    by_cases hr : r ∈ p.primeFactors
    · have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hsup₀ : (p.primeFactors.sup fun ℓ ↦ (f₀ ℓ).factorization r) =
          (f₀ r).factorization r := by
        refine le_antisymm (Finset.sup_le fun ℓ hℓ ↦ ?_)
          (Finset.le_sup (f := fun ℓ ↦ (f₀ ℓ).factorization r) hr)
        rcases eq_or_ne ℓ r with rfl | hne
        · exact le_rfl
        · obtain ⟨h0ℓ, _⟩ := hval_f ℓ hℓ
          obtain ⟨h0r, _⟩ := hval_f r hr
          have hcℓ_ne : c ℓ hℓ ≠ 0 := by have := hc_pos ℓ hℓ; omega
          have hcr_ne : c r hr ≠ 0 := by have := hc_pos r hr; omega
          have hr_not_dvd : ¬ r ∣ ℓ := fun h ↦
            hne ((Nat.prime_dvd_prime_iff_eq hr_prime (Nat.prime_of_mem_primeFactors hℓ)).mp h).symm
          rw [h0ℓ, Nat.factorization_mul hcℓ_ne
            (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hℓ).ne_zero),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hr_not_dvd, mul_zero, add_zero]
          rw [h0r, Nat.factorization_mul hcr_ne (pow_ne_zero _ hr_prime.ne_zero),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization_self hr_prime, mul_one]
          have hgeB : B ≤ (M n).factorization r :=
            le_trans (by omega : B ≤ n - a) (hM_fact_ge n hna r hr)
          have h1 := hinner_ge ℓ hℓ r
          have h2 := hB_ge r hr
          omega
      have hsup₁ : (p.primeFactors.sup fun ℓ ↦ (f₁ ℓ).factorization r) =
          (f₁ r).factorization r := by
        refine le_antisymm (Finset.sup_le fun ℓ hℓ ↦ ?_)
          (Finset.le_sup (f := fun ℓ ↦ (f₁ ℓ).factorization r) hr)
        rcases eq_or_ne ℓ r with rfl | hne
        · exact le_rfl
        · obtain ⟨_, h1ℓ⟩ := hval_f ℓ hℓ
          obtain ⟨_, h1r⟩ := hval_f r hr
          have hr_not_dvd : ¬ r ∣ ℓ := fun h ↦
            hne ((Nat.prime_dvd_prime_iff_eq hr_prime (Nat.prime_of_mem_primeFactors hℓ)).mp h).symm
          rw [h1ℓ, Nat.factorization_mul
            (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hℓ).ne_zero) (hf₀_ne ℓ hℓ),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hr_not_dvd, mul_zero, zero_add]
          rw [h1r, Nat.factorization_mul (pow_ne_zero _ hr_prime.ne_zero) (hf₀_ne r hr),
            Finsupp.add_apply]
          have hle₀ : (f₀ ℓ).factorization r ≤ (f₀ r).factorization r := by
            rw [← hsup₀]
            exact Finset.le_sup (f := fun ℓ ↦ (f₀ ℓ).factorization r) hℓ
          omega
      rw [hsup₁, hsup₀, (hval_f r hr).2,
        Nat.factorization_mul (pow_ne_zero _ hr_prime.ne_zero) (hf₀_ne r hr),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self hr_prime, mul_one]
    · have hp_r : p.factorization r = 0 := Finsupp.notMem_support_iff.mp hr
      rw [hp_r, zero_add]
      congr 1
      ext ℓ
      by_cases hℓ : ℓ ∈ p.primeFactors
      · have hne : ℓ ≠ r := fun h ↦ hr (h ▸ hℓ)
        have hℓ_prime : Nat.Prime ℓ := Nat.prime_of_mem_primeFactors hℓ
        by_cases hr1 : r = 1
        · subst hr1
          simp
        · have hr_not_dvd : ¬ r ∣ ℓ := fun h ↦
            hne ((Nat.Prime.dvd_iff_eq (a := r) hℓ_prime hr1).mp h)
          rw [(hval_f ℓ hℓ).2,
            Nat.factorization_mul (pow_ne_zero _ hℓ_prime.ne_zero)
              (hf₀_ne ℓ hℓ),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd hr_not_dvd, mul_zero, zero_add]
      · have hℓ_zero : (M n).factorization ℓ = 0 := by
          by_contra hne0
          exact hℓ (hM_primeFactors n hna (Finsupp.mem_support_iff.mpr hne0))
        have hℓ_zero1 : (M (n + 1)).factorization ℓ = 0 := by
          by_contra hne0
          exact hℓ (hM_primeFactors (n + 1) hna1 (Finsupp.mem_support_iff.mpr hne0))
        have hf₀1 : f₀ ℓ = 1 := by
          dsimp only [f₀]
          rw [hℓ_zero, pow_zero]
          exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ 1)
        have hf₁1 : f₁ ℓ = 1 := by
          dsimp only [f₁]
          rw [hℓ_zero1, pow_zero]
          exact orderOf_eq_one_iff.mpr (Subsingleton.elim _ 1)
        rw [hf₁1, hf₀1]
  refine ⟨a + B, by omega, hstep, fun m ↦ ?_⟩
  induction m with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, hstep (a + B + k) (by omega), ih, pow_succ', mul_assoc]

/-- Rational constant-ratio stabilization $T_n = C_1 p^n$ ($C_1 \in \mathbb{Q}_{>0}$, $n \ge n_0$)
of the geometric-orbit cardinality $T_n = \mathrm{mulOrbitCard}(a, q, p^n)$. -/
theorem exists_const_mul_pow_eq_mulOrbitCard {p q a : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hpq : p.Coprime q) (ha : 1 ≤ a) :
    ∃ (C₁ : ℚ) (n₀ : ℕ), 0 < C₁ ∧ a ≤ n₀ ∧
      ∀ n ≥ n₀, (mulOrbitCard a q (p ^ n) : ℚ) = C₁ * (p : ℚ) ^ n := by
  obtain ⟨n₀, han₀, _, hpow⟩ := exists_mulOrbitCard_pow_eq_mul_pow hp hq hpq ha
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hT_pos : 0 < mulOrbitCard a q (p ^ n₀) :=
    mulOrbitCard_pos ha (pow_pos (by omega) n₀) (hpq.pow_left n₀)
  refine ⟨(mulOrbitCard a q (p ^ n₀) : ℚ) / (p : ℚ) ^ n₀, n₀, by positivity, han₀, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [hpow m, Nat.cast_mul, Nat.cast_pow, pow_add]
  field_simp

/-- Real constant-ratio stabilization $T_n = C_1 p^n$ ($C_1 \in \mathbb{R}_{>0}$, $n \ge n_0$)
of the geometric-orbit cardinality $T_n = \mathrm{mulOrbitCard}(a, q, p^n)$. -/
theorem exists_const_mul_pow_eq_mulOrbitCard_real {p q a : ℕ} (hp : 1 < p) (hq : 1 < q)
    (hpq : p.Coprime q) (ha : 1 ≤ a) :
    ∃ (C₁ : ℝ) (n₀ : ℕ), 0 < C₁ ∧ a ≤ n₀ ∧
      ∀ n ≥ n₀, (mulOrbitCard a q (p ^ n) : ℝ) = C₁ * (p : ℝ) ^ n := by
  obtain ⟨C₁, n₀, hC₁, han₀, hq_eq⟩ := exists_const_mul_pow_eq_mulOrbitCard hp hq hpq ha
  refine ⟨(C₁ : ℝ), n₀, by exact_mod_cast hC₁, han₀, fun n hn ↦ ?_⟩
  have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (hq_eq n hn)
  simpa using h

/-- Concrete witness at $(p, q, a) = (2, 3, 1)$: $T_1 = 1$, $T_2 = 2$, $T_3 = 2$ (showing
$T_3 \ne 2 T_2$ before the stabilization threshold $n_0 = 3$), and $T_n = \frac{1}{4} \cdot 2^n$
for all $n \ge 3$. -/
theorem mulOrbitCard_one_three_two_pow :
    mulOrbitCard 1 3 (2 ^ 1) = 1 ∧ mulOrbitCard 1 3 (2 ^ 2) = 2 ∧
      mulOrbitCard 1 3 (2 ^ 3) = 2 ∧
      ∀ n ≥ 3, (mulOrbitCard 1 3 (2 ^ n) : ℚ) = (1 / 4 : ℚ) * (2 : ℚ) ^ n := by
  have hcop : (2 : ℕ).Coprime 3 := by decide
  have hv : multiplicity 2 (3 + 1) = 2 := by
    have h4 : 3 + 1 = 2 ^ 2 := by norm_num
    rw [h4, multiplicity_pow_self (by decide) (Prime.not_isUnit Nat.prime_two.prime)]
  have h1 : mulOrbitCard 1 3 (2 ^ 1) = 1 := by
    rw [mulOrbitCard_eq_orderOf le_rfl (by decide) (hcop.pow_left 1), Nat.gcd_one_left,
      Nat.div_one, pow_one]
    have : NeZero (2 : ℕ) := ⟨by decide⟩
    exact orderOf_eq_one_iff.mpr (by decide)
  have h2 : mulOrbitCard 1 3 (2 ^ 2) = 2 := by
    rw [mulOrbitCard_eq_orderOf le_rfl (by decide) (hcop.pow_left 2), Nat.gcd_one_left,
      Nat.div_one]
    exact orderOf_natCast_two_pow_of_mod_four_eq_three_le (by decide) (by decide) le_rfl
      (by omega)
  have h3 : mulOrbitCard 1 3 (2 ^ 3) = 2 := by
    rw [mulOrbitCard_eq_orderOf le_rfl (by decide) (hcop.pow_left 3), Nat.gcd_one_left,
      Nat.div_one]
    exact orderOf_natCast_two_pow_of_mod_four_eq_three_le (by decide) (by decide) (by decide)
      (by omega)
  refine ⟨h1, h2, h3, fun n hn ↦ ?_⟩
  rw [mulOrbitCard_eq_orderOf le_rfl (pow_pos (by decide) n) (hcop.pow_left n),
    Nat.gcd_one_left, Nat.div_one,
    orderOf_natCast_two_pow_of_mod_four_eq_three (q := 3) (by decide) (by decide) (by omega), hv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + m - 2 = m + 1 by omega, pow_add, pow_succ]
  push_cast
  ring

/-- Composite-base witness at $(p, q, a) = (6, 5, 2)$: $T_1 = 2$, $T_2 = 6$, $T_3 = 18$,
$T_4 = 54$ (delayed stabilization at $n_0 = 4$ due to $\gcd(2, 6^n) = 2$ and $v_2(5 - 1) = 2$,
$v_3(5^2 - 1) = 1$), and $T_n = \frac{1}{24} \cdot 6^n$ for all $n \ge 4$. -/
theorem mulOrbitCard_two_five_six_pow :
    mulOrbitCard 2 5 (6 ^ 1) = 2 ∧ mulOrbitCard 2 5 (6 ^ 2) = 6 ∧
      mulOrbitCard 2 5 (6 ^ 3) = 18 ∧ mulOrbitCard 2 5 (6 ^ 4) = 54 ∧
      ∀ n ≥ 4, (mulOrbitCard 2 5 (6 ^ n) : ℚ) = (1 / 24 : ℚ) * (6 : ℚ) ^ n := by
  have hcop : (6 : ℕ).Coprime 5 := by decide
  have hv2 : multiplicity 2 (5 - 1) = 2 := by
    rw [show 5 - 1 = 2 ^ 2 by norm_num,
      multiplicity_pow_self (by decide) (Prime.not_isUnit Nat.prime_two.prime)]
  have hd3 : orderOf ((5 : ℕ) : ZMod 3) = 2 := by
    have h2' : ((5 : ℕ) : ZMod 3) ^ 2 = 1 := by decide
    exact orderOf_eq_prime (p := 2) h2' (by decide)
  have hv3 : multiplicity 3 (5 ^ orderOf ((5 : ℕ) : ZMod 3) - 1) = 1 := by
    rw [hd3, show 5 ^ 2 - 1 = 3 ^ 1 * 8 by norm_num,
      multiplicity_mul_of_prime Nat.prime_three (by decide) (by decide),
      multiplicity_pow_self (by decide) (Prime.not_isUnit Nat.prime_three.prime),
      multiplicity_eq_zero_of_not_dvd (by decide) (by decide) (by decide), add_zero]
  have hv3' : multiplicity 3 (5 ^ 2 - 1) = 1 := by rwa [hd3] at hv3
  have h1 : mulOrbitCard 2 5 (6 ^ 1) = 2 := by
    rw [mulOrbitCard_eq_orderOf (by decide) (by decide) (hcop.pow_left 1)]
    have hdiv : 6 ^ 1 / Nat.gcd 2 (6 ^ 1) = 3 := by norm_num
    rw [hdiv]
    exact hd3
  have h2 : mulOrbitCard 2 5 (6 ^ 2) = 6 := by
    rw [mulOrbitCard_eq_orderOf (by decide) (by decide) (hcop.pow_left 2)]
    have hdiv : 6 ^ 2 / Nat.gcd 2 (6 ^ 2) = 2 * 3 ^ 2 := by norm_num
    rw [hdiv, orderOf_natCast_mul_eq_lcm (by decide)]
    have ho2 : orderOf ((5 : ℕ) : ZMod 2) = 1 := orderOf_eq_one_iff.mpr (by decide)
    have ho3 : orderOf ((5 : ℕ) : ZMod (3 ^ 2)) = 6 := by
      have h := orderOf_natCast_prime_pow_of_odd (ℓ := 3) (q := 5) (k := 2)
        (by decide) (by decide) (by decide) (by decide) (by omega)
      rw [hd3, hv3'] at h
      exact h
    rw [ho2, ho3]
    decide
  have h3 : mulOrbitCard 2 5 (6 ^ 3) = 18 := by
    rw [mulOrbitCard_eq_orderOf (by decide) (by decide) (hcop.pow_left 3)]
    have hdiv : 6 ^ 3 / Nat.gcd 2 (6 ^ 3) = 2 ^ 2 * 3 ^ 3 := by norm_num
    rw [hdiv, orderOf_natCast_mul_eq_lcm (by decide)]
    have ho2 : orderOf ((5 : ℕ) : ZMod (2 ^ 2)) = 1 :=
      orderOf_natCast_two_pow_of_mod_four_eq_one_le (q := 5) (k := 2)
        (by decide) (by decide) (by decide) (by omega)
    have ho3 : orderOf ((5 : ℕ) : ZMod (3 ^ 3)) = 18 := by
      have h := orderOf_natCast_prime_pow_of_odd (ℓ := 3) (q := 5) (k := 3)
        (by decide) (by decide) (by decide) (by decide) (by omega)
      rw [hd3, hv3'] at h
      exact h
    rw [ho2, ho3]
    decide
  have h4 : mulOrbitCard 2 5 (6 ^ 4) = 54 := by
    rw [mulOrbitCard_eq_orderOf (by decide) (by decide) (hcop.pow_left 4)]
    have hdiv : 6 ^ 4 / Nat.gcd 2 (6 ^ 4) = 2 ^ 3 * 3 ^ 4 := by norm_num
    rw [hdiv, orderOf_natCast_mul_eq_lcm (by decide)]
    have ho2 : orderOf ((5 : ℕ) : ZMod (2 ^ 3)) = 2 := by
      have h := orderOf_natCast_two_pow_of_mod_four_eq_one (q := 5) (k := 3)
        (by decide) (by decide) (by omega)
      rw [hv2] at h
      exact h
    have ho3 : orderOf ((5 : ℕ) : ZMod (3 ^ 4)) = 54 := by
      have h := orderOf_natCast_prime_pow_of_odd (ℓ := 3) (q := 5) (k := 4)
        (by decide) (by decide) (by decide) (by decide) (by omega)
      rw [hd3, hv3'] at h
      exact h
    rw [ho2, ho3]
    decide
  refine ⟨h1, h2, h3, h4, fun n hn ↦ ?_⟩
  have hgcd : Nat.gcd 2 (6 ^ n) = 2 := by
    rw [Nat.gcd_pow_eq_of_le (by decide) (by omega)]
    decide
  rw [mulOrbitCard_eq_orderOf (by decide) (pow_pos (by decide) n) (hcop.pow_left n), hgcd]
  have hdiv : 6 ^ n / 2 = 2 ^ (n - 1) * 3 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 4 + m - 1 = 3 + m by omega, show (6 : ℕ) = 2 * 3 by norm_num, mul_pow,
      show 2 ^ (4 + m) = 2 * 2 ^ (3 + m) by rw [show 4 + m = (3 + m) + 1 by omega, pow_succ'],
      Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  rw [hdiv, orderOf_natCast_mul_eq_lcm ((Nat.coprime_primes (by decide) (by decide)).mpr
    (by decide) |>.pow _ _)]
  have ho2 : orderOf ((5 : ℕ) : ZMod (2 ^ (n - 1))) = 2 ^ (n - 3) := by
    have h := orderOf_natCast_two_pow_of_mod_four_eq_one (q := 5) (k := n - 1)
      (by decide) (by decide) (by omega)
    rw [hv2, show n - 1 - 2 = n - 3 by omega] at h
    exact h
  have ho3 : orderOf ((5 : ℕ) : ZMod (3 ^ n)) = 2 * 3 ^ (n - 1) := by
    have h := orderOf_natCast_prime_pow_of_odd (ℓ := 3) (q := 5) (k := n)
      (by decide) (by decide) (by decide) (by decide) (by omega)
    rw [hd3, hv3'] at h
    exact h
  rw [ho2, ho3]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4 + m - 3 = m + 1 by omega, show 4 + m - 1 = m + 3 by omega,
    show 2 * 3 ^ (m + 3) = 2 ^ 1 * 3 ^ (m + 3) by ring]
  have hlcm : Nat.lcm (2 ^ (m + 1)) (2 ^ 1 * 3 ^ (m + 3)) = 2 ^ (m + 1) * 3 ^ (m + 3) := by
    have hdvd2 : 2 ^ 1 ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hcop23 : (2 ^ (m + 1)).Coprime (3 ^ (m + 3)) :=
      ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)).pow _ _
    refine Nat.dvd_antisymm ?_ ?_
    · exact Nat.lcm_dvd (dvd_mul_right _ _) (Nat.mul_dvd_mul_right hdvd2 (3 ^ (m + 3)))
    · exact hcop23.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
        ((dvd_mul_left _ _).trans (Nat.dvd_lcm_right _ _))
  rw [hlcm]
  push_cast
  rw [show (6 : ℚ) = 2 * 3 by norm_num, mul_pow, pow_add, pow_add]
  ring

end ZMod
