module

public import PaperLib.Algebra.Field.Centralizer
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import PaperLib.Algebra.DivisionRing.HuaIdentity
import PaperLib.Algebra.DivisionRing.KaplanskyCentralPower
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.Tactic.NoncommRing

/-!
# Pointwise Torsion, Power-Map Additivity, and Frobenius Combinations on Division Rings

This module develops structural commutativity theorems, infinite-centralizer existence results, and
additive power-map characterizations on division rings of arbitrary and prime characteristic:
1. **Pointwise torsion and infinite-centralizer elements**: Jacobson's pointwise torsion theorem
   showing that a division ring in which every nonzero element has a positive power equal to $1$ is
   multiplicatively commutative (`DivisionRing.isMulCommutative_of_exists_pow_eq_one`), and the
   infinite-centralizer theorem producing for every element $x$ of a noncommutative division ring a
   nonzero commuting element $t$ of infinite multiplicative order
   (`DivisionRing.exists_commute_forall_pow_ne_one_of_not_isMulCommutative`).
2. **Power-map additivity and central polynomials**: commutativity of any division ring admitting an
   additive power map $x \mapsto x^q$ for $q \ge 2$ (`DivisionRing.isMulCommutative_of_pow_map_add`)
   via Hua's theorem and Kaplansky's central-power theorem on the image subfield, together with the
   central polynomial theorem showing that any nonconstant polynomial with central coefficients and
   nonzero leading coefficient taking only central values forces commutativity
   (`DivisionRing.isMulCommutative_of_sum_mul_pow_mem_center`).
3. **Commutator-symmetric additive maps and Frobenius combinations**: bilinear commutator identities
   for additive maps satisfying $[\varphi(x), y] = [x, \varphi(y)]$, Brešar's dichotomy for
   self-commuting additive maps $\varphi(z) z = z \varphi(z)$ on division rings
   (`DivisionRing.forall_mem_center_or_exists_sub_mul_mem_center_of_commute_self`), commutativity of
   division rings on which $z \mapsto a z^m + b z^n$ ($1 \le m < n$, $a, b \in Z(D)$, $b \ne 0$) or
   $z \mapsto a z^{p^i} + b z^{p^k}$ ($i < k$) is additive, and characteristic-$p$ equivalences for
   $z \mapsto z^{p^n}$ ($n \ge 1$) and $z \mapsto z^{p^i} \pm z^{p^k}$ ($i \ne k$).
4. **Non-vacuity and sharpness witnesses**: concrete commuting non-torsion and power non-additivity
   witnesses on `Quaternion ℝ` (characteristic $0$), paired with commutative sharpness witnesses on
   `RatFunc (ZMod 2)` and `ZMod 2`.

## Main declarations

- `DivisionRing.conjRingHom`, `DivisionRing.not_charZero_of_exists_pow_eq_one`,
  `DivisionRing.isMulCommutative_of_exists_pow_eq_one`,
  `DivisionRing.exists_ne_zero_forall_pow_ne_one_of_not_isMulCommutative`,
  `DivisionRing.exists_commute_forall_pow_ne_one_of_not_isMulCommutative`,
  `DivisionRing.infinite_centralizer_singleton_of_not_isMulCommutative`: Jacobson's pointwise
  torsion theorem and infinite-centralizer elements in noncommutative division rings.
- `DivisionRing.exists_pow_ringHom_of_pow_map_add`, `DivisionRing.isMulCommutative_of_pow_ringHom`,
  `DivisionRing.isMulCommutative_of_pow_map_add`,
  `DivisionRing.exists_add_pow_ne_of_not_isMulCommutative`: commutativity from additivity of
  $x \mapsto x^q$ ($q \ge 2$).
- `DivisionRing.isMulCommutative_of_sum_mul_pow_mem_center`,
  `DivisionRing.isMulCommutative_of_three_center_mul_pow_mem_center`,
  `DivisionRing.exists_sum_mul_pow_notMem_center_of_not_isMulCommutative`: central polynomial
  commutativity criteria on division rings.
- `DivisionRing.commutator_eq_of_commute_self`,
  `DivisionRing.commutator_map_mul_of_commutator_eq`,
  `DivisionRing.commutator_mul_add_eq_zero_of_commutator_eq`,
  `DivisionRing.forall_mem_center_or_exists_sub_mul_mem_center_of_commute_self`: commutator
  identities and Brešar's dichotomy for self-commuting additive maps.
- `DivisionRing.isMulCommutative_of_center_mul_pow_add_map_add`,
  `DivisionRing.isMulCommutative_of_center_mul_pow_char_pow_add_map_add`,
  `DivisionRing.isMulCommutative_of_pow_char_pow_add_map_add_of_lt`,
  `DivisionRing.isMulCommutative_of_pow_char_pow_sub_map_add_of_lt`,
  `DivisionRing.isMulCommutative_of_two_ne_zero_of_pow_char_pow_add_map_add`,
  `DivisionRing.isMulCommutative_iff_add_pow_char_pow`,
  `DivisionRing.isMulCommutative_iff_pow_char_pow_add_map_add_of_ne`: commutativity criteria and
  characteristic-$p$ equivalences for power-combination additivity.
- `DivisionRing.exists_commute_forall_pow_ne_one_quaternion_real`,
  `DivisionRing.add_sq_ratFunc_zmod_two`, `DivisionRing.exists_pow_eq_one_zmod_two`: characteristic
  $0$ and $2$ witnesses on `Quaternion ℝ`, `RatFunc (ZMod 2)`, and `ZMod 2`.
-/

@[expose] public section

section PointwiseTorsionAndInfiniteCentralizer

namespace DivisionRing

variable {D : Type*} [DivisionRing D]

/-- Inner conjugation ring endomorphism $x \mapsto u x u^{-1}$ of a division ring $D$ associated to
a nonzero element $u \in D$. -/
def conjRingHom {u : D} (hu : u ≠ 0) : D →+* D :=
  { toFun := fun x ↦ u * x * u⁻¹
    map_one' := by rw [mul_one, mul_inv_cancel₀ hu]
    map_mul' := fun x y ↦ by
      rw [mul_assoc (u * x) u⁻¹, mul_assoc u y u⁻¹, inv_mul_cancel_left₀ hu]; simp only [mul_assoc]
    map_zero' := by simp
    map_add' := fun x y ↦ by rw [mul_add, add_mul] }

/-- Definitional unfolding of `DivisionRing.conjRingHom`. -/
lemma conjRingHom_def {u : D} (hu : u ≠ 0) :
    conjRingHom hu =
      { toFun := fun x ↦ u * x * u⁻¹
        map_one' := by rw [mul_one, mul_inv_cancel₀ hu]
        map_mul' := fun x y ↦ by
          rw [mul_assoc (u * x) u⁻¹, mul_assoc u y u⁻¹, inv_mul_cancel_left₀ hu]
          simp only [mul_assoc]
        map_zero' := by simp
        map_add' := fun x y ↦ by rw [mul_add, add_mul] } := rfl

/-- Applying `DivisionRing.conjRingHom hu` to $x \in D$ evaluates to $u x u^{-1}$. -/
@[simp, defeq, grind =]
lemma conjRingHom_apply {u : D} (hu : u ≠ 0) (x : D) :
    conjRingHom hu x = u * x * u⁻¹ := rfl

/-- In a division ring $D$ of prime characteristic $p$, any element $a \in D$ satisfying $a^k = 1$
for some $k \ge 1$ generates a finite subring $\mathbb{Z}[a] \subseteq D$. -/
lemma finite_subringClosure_singleton_of_pow_eq_one (p : ℕ) [CharP D p] [Fact p.Prime]
    {a : D} {k : ℕ} (hk : 1 ≤ k) (ha : a ^ k = 1) :
    Finite (Subring.closure ({a} : Set D)) := by
  have ha0 : a ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega : k ≠ 0)] at ha; exact zero_ne_one ha
  have hbot_fin : Finite (⊥ : Subring D) := finite_bot_subring_of_charP p
  have hbot_conj : ∀ s ∈ (⊥ : Subring D), a * s * a⁻¹ ∈ (⊥ : Subring D) := by
    intro s hs
    rcases Subring.mem_bot.mp hs with ⟨n, rfl⟩
    exact Subring.mem_bot.mpr
      ⟨n, by rw [(Int.commute_cast a n).eq, mul_assoc, mul_inv_cancel₀ ha0, mul_one]⟩
  rcases exists_finite_subring_of_pow_eq_one (⊥ : Subring D) hk ha hbot_conj with
    ⟨K₀, hK₀_fin, _, haK₀⟩
  have hle : Subring.closure ({a} : Set D) ≤ K₀ :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr haK₀)
  exact Finite.of_injective (Subring.inclusion hle) (Subring.inclusion_injective hle)

/-- In a division ring $D$, if $u \ne 0$ satisfies $u a - a u = c u$ with $c$ in the subring
generated by $\{a\}$, then conjugation by $u$ maps the subring generated by $\{a\}$ into itself. -/
lemma conj_mem_subringClosure_of_commutator_eq_mul {a c u : D}
    (hc : c ∈ Subring.closure ({a} : Set D)) (hu0 : u ≠ 0) (hua : u * a - a * u = c * u) {s : D}
    (hs : s ∈ Subring.closure ({a} : Set D)) :
    u * s * u⁻¹ ∈ Subring.closure ({a} : Set D) := by
  let K : Subring D := Subring.closure ({a} : Set D)
  have hua_conj : a ∈ K.comap (conjRingHom hu0) := by
    have h1 := congrArg (· * u⁻¹) hua
    simp only [sub_mul, mul_assoc, mul_inv_cancel₀ hu0, mul_one] at h1
    rw [← mul_assoc u a u⁻¹] at h1
    rw [Subring.mem_comap, conjRingHom_apply, sub_eq_iff_eq_add'.mp h1]
    exact K.add_mem (Subring.subset_closure rfl) hc
  exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hua_conj) hs

/-- If $K$ is a finite subring of a division ring $D$ normalized by $u \ne 0$ and $u a - a u = c u$
for some $a \in K$ and $c \ne 0$, then $u^k \ne 1$ for every $k \ge 1$. -/
lemma pow_ne_one_of_commutator_eq_mul_of_finite (K : Subring D) [Finite K] {a c u : D}
    (haK : a ∈ K) (hc0 : c ≠ 0) (hu0 : u ≠ 0) (hua : u * a - a * u = c * u)
    (hK_conj : ∀ s ∈ K, u * s * u⁻¹ ∈ K) {k : ℕ} (hk : 1 ≤ k) : u ^ k ≠ 1 := by
  intro huk
  rcases exists_finite_subring_of_pow_eq_one K hk huk hK_conj with ⟨R, hR_fin, hKR, huR⟩
  have hu_comm : u * a = a * u := congrArg Subtype.val
    ((Finite.isDomain_to_isField R).mul_comm ⟨u, huR⟩ ⟨a, hKR haK⟩)
  rw [hu_comm, sub_self] at hua; exact mul_ne_zero hc0 hu0 hua.symm

/-- If $K$ is a finite subring of a division ring $D$ normalized under conjugation by a nonzero
element $u \in D$, then there exists $r \ge 1$ such that $u^r$ commutes with every element of
$K$. -/
theorem exists_pow_commute_of_finite_subring (K : Subring D) [Finite K] {u : D} (hu0 : u ≠ 0)
    (hK_conj : ∀ s ∈ K, u * s * u⁻¹ ∈ K) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ s ∈ K, Commute s (u ^ r) := by
  cases nonempty_fintype K
  let σ : K → K := fun s ↦ ⟨conjRingHom hu0 s.1, hK_conj s.1 s.2⟩
  have hσ_inj : Function.Injective σ := fun s₁ s₂ hs ↦
    Subtype.ext ((conjRingHom hu0).injective (congrArg Subtype.val hs))
  have hσ_iter : ∀ (n : ℕ) (s : K), ((σ^[n] s : K) : D) = u ^ n * s.1 * (u ^ n)⁻¹ := by
    intro n; induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s; rw [Function.iterate_succ_apply']; dsimp only [σ]
      rw [conjRingHom_apply, ih s, pow_succ' u n, mul_inv_rev]
      simp only [mul_assoc]
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ σ^[n])
  have hwlog : ∃ a b : ℕ, a < b ∧ σ^[a] = σ^[b] := by
    rcases hij_ne.lt_or_gt with hlt | hgt
    · exact ⟨i, j, hlt, hij_eq⟩
    · exact ⟨j, i, hgt, hij_eq.symm⟩
  rcases hwlog with ⟨a, b, hab, hab_eq⟩
  refine ⟨b - a, by omega, fun s hs ↦ ?_⟩
  have hiter_add : σ^[a] (σ^[b - a] ⟨s, hs⟩) = σ^[a] ⟨s, hs⟩ := by
    have hfun := (congrFun hab_eq ⟨s, hs⟩).symm
    rwa [← Nat.add_sub_of_le hab.le, Function.iterate_add, Function.comp_apply] at hfun
  have hfix : ((σ^[b - a] ⟨s, hs⟩ : K) : D) = s :=
    congrArg Subtype.val ((hσ_inj.iterate a) hiter_add)
  rw [hσ_iter (b - a) ⟨s, hs⟩] at hfix
  have hmul := congrArg (· * u ^ (b - a)) hfix
  dsimp only at hmul
  rw [mul_assoc (u ^ (b - a) * s), inv_mul_cancel₀ (pow_ne_zero (b - a) hu0), mul_one] at hmul
  exact Commute.symm hmul

/-- No division ring of characteristic zero can satisfy $\forall x \ne 0,\; \exists k \ge 1,\;
x^k = 1$. -/
theorem not_charZero_of_exists_pow_eq_one
    (h : ∀ x : D, x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1) : ¬ CharZero D := by
  intro _
  rcases h 2 two_ne_zero with ⟨k, hk, h2k⟩
  have heq : 2 ^ k = 1 := Nat.cast_injective (R := D) (by simpa using h2k)
  have hgt : 1 < 2 ^ k := one_lt_pow₀ one_lt_two (by omega); omega

/-- **Jacobson's pointwise torsion theorem**: if $D$ is a division ring in which every nonzero
element $x$ admits an integer $k \ge 1$ with $x^k = 1$, then $D$ is multiplicatively
commutative. -/
theorem isMulCommutative_of_exists_pow_eq_one
    (h : ∀ x : D, x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1) : IsMulCommutative D := by
  obtain ⟨p, hp⟩ := ExpChar.exists D
  rcases hp with _ | ⟨hp_prime, _⟩
  · exact False.elim (not_charZero_of_exists_pow_eq_one h inferInstance)
  · have : Fact p.Prime := ⟨hp_prime⟩
    by_contra hD
    have hZne : Subring.center D ≠ ⊤ := mt Subring.center_eq_top_iff_isMulCommutative.mp hD
    obtain ⟨a, haZ⟩ : ∃ a : D, a ∉ Subring.center D :=
      not_forall.mp (mt (Subring.eq_top_iff' _).mpr hZne)
    have ha0 : a ≠ 0 := fun h0 ↦ haZ (h0 ▸ Subring.zero_mem _)
    rcases h a ha0 with ⟨ka, hka, ha_pow⟩
    let K : Subring D := Subring.closure ({a} : Set D)
    have : Finite K := finite_subringClosure_singleton_of_pow_eq_one p hka ha_pow
    rcases exists_ne_zero_commutator_eq_mul_of_finite_subring p K (Subring.subset_closure rfl)
        haZ with ⟨c, hcK, hc0, u, hu0, hua⟩
    have hK_conj : ∀ s ∈ K, u * s * u⁻¹ ∈ K :=
      fun _ hs ↦ conj_mem_subringClosure_of_commutator_eq_mul hcK hu0 hua hs
    rcases h u hu0 with ⟨ku, hku, hu_pow⟩
    exact pow_ne_one_of_commutator_eq_mul_of_finite K (Subring.subset_closure rfl) hc0 hu0 hua
      hK_conj hku hu_pow

/-- If every nonzero element $x$ of a division ring $D$ satisfies $x^k = 1$ for some $k \ge 1$,
then the center subring of $D$ equals $\top$. -/
theorem center_eq_top_of_exists_pow_eq_one
    (h : ∀ x : D, x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1) : Subring.center D = ⊤ :=
  Subring.center_eq_top_iff_isMulCommutative.mpr (isMulCommutative_of_exists_pow_eq_one h)

/-- If every nonzero element $x$ of a division ring $D$ satisfies $x^k = 1$ for some $k \ge 1$,
then the center subfield of $D$ equals $\top$. -/
theorem subfieldCenter_eq_top_of_exists_pow_eq_one
    (h : ∀ x : D, x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1) : Subfield.center D = ⊤ :=
  Subfield.center_eq_top_iff_isMulCommutative.mpr (isMulCommutative_of_exists_pow_eq_one h)

/-- Every noncommutative division ring $D$ contains a nonzero element $t$ of infinite
multiplicative order ($\forall k \ge 1,\; t^k \ne 1$). -/
theorem exists_ne_zero_forall_pow_ne_one_of_not_isMulCommutative (hD : ¬ IsMulCommutative D) :
    ∃ t : D, t ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1 := by
  by_contra hall; push Not at hall
  exact hD (isMulCommutative_of_exists_pow_eq_one hall)

/-- **Infinite-centralizer theorem on noncommutative division rings**: for every element $x$ of a
noncommutative division ring $D$, there exists a nonzero element $t \in D$ commuting with $x$ such
that $t^k \ne 1$ for every $k \ge 1$. -/
theorem exists_commute_forall_pow_ne_one_of_not_isMulCommutative
    (hD : ¬ IsMulCommutative D) (x : D) :
    ∃ t : D, t ≠ 0 ∧ Commute x t ∧ ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1 := by
  obtain ⟨p, hp⟩ := ExpChar.exists D
  rcases hp with _ | ⟨hp_prime, _⟩
  · refine ⟨2, two_ne_zero, Commute.ofNat_right x 2, fun k hk h2k ↦ ?_⟩
    have heq : 2 ^ k = 1 := Nat.cast_injective (R := D) (by simpa using h2k)
    have hgt : 1 < 2 ^ k := one_lt_pow₀ one_lt_two (by omega); omega
  · have : Fact p.Prime := ⟨hp_prime⟩
    by_cases hxZ : x ∈ Subring.center D
    · rcases exists_ne_zero_forall_pow_ne_one_of_not_isMulCommutative hD with ⟨t₀, ht₀0, ht₀⟩
      exact ⟨t₀, ht₀0, (Subring.mem_center_iff.mp hxZ t₀).symm, ht₀⟩
    · by_cases htor : ∃ m : ℕ, 1 ≤ m ∧ x ^ m = 1
      · rcases htor with ⟨m, hm, hxm⟩
        let K : Subring D := Subring.closure ({x} : Set D)
        have : Finite K := finite_subringClosure_singleton_of_pow_eq_one p hm hxm
        rcases exists_ne_zero_commutator_eq_mul_of_finite_subring p K (Subring.subset_closure rfl)
            hxZ with ⟨c, hcK, hc0, u, hu0, hua⟩
        have hK_conj : ∀ s ∈ K, u * s * u⁻¹ ∈ K :=
          fun _ hs ↦ conj_mem_subringClosure_of_commutator_eq_mul hcK hu0 hua hs
        have hu_ord : ∀ k : ℕ, 1 ≤ k → u ^ k ≠ 1 := fun k hk ↦
          pow_ne_one_of_commutator_eq_mul_of_finite K (Subring.subset_closure rfl) hc0 hu0 hua
            hK_conj hk
        rcases exists_pow_commute_of_finite_subring K hu0 hK_conj with ⟨r, hr, hr_comm⟩
        refine ⟨u ^ r, pow_ne_zero r hu0, hr_comm x (Subring.subset_closure rfl), fun k hk ↦ ?_⟩
        rw [← pow_mul]; exact hu_ord (r * k) (Nat.mul_pos hr hk)
      · push Not at htor
        have hx0 : x ≠ 0 := fun h0 ↦ hxZ (h0 ▸ Subring.zero_mem _)
        exact ⟨x, hx0, Commute.refl x, htor⟩

/-- In any noncommutative division ring $D$, the centralizer of every singleton $\{x\}$ is
infinite. -/
theorem infinite_centralizer_singleton_of_not_isMulCommutative
    (hD : ¬ IsMulCommutative D) (x : D) : (Set.centralizer ({x} : Set D)).Infinite := by
  rcases exists_commute_forall_pow_ne_one_of_not_isMulCommutative hD x with ⟨t, ht0, hxt, ht⟩
  refine (infinite_range_pow_of_forall_pow_ne_one ht0 ht).mono ?_
  rintro _ ⟨m, rfl⟩ z hz; rw [Set.mem_singleton_iff.mp hz]; exact (hxt.pow_right m).eq

end DivisionRing

end PointwiseTorsionAndInfiniteCentralizer

section PowerMapAdditivityAndCentralPolynomials

namespace DivisionRing

/-- In any semiring $R$, for $m < N$ and $c, z \in R$,
$\sum_{j=0}^{N-1} \delta_{j,m} c z^j = c z^m$ holds over `Finset.range` $N$. -/
lemma sum_range_ite_eq_mul_pow {R : Type*} [Semiring R] {N m : ℕ} (hm : m < N) (c z : R) :
    ∑ j ∈ Finset.range N, (if j = m then c else 0) * z ^ j = c * z ^ m := by
  have hmem : m ∈ Finset.range N := Finset.mem_range.mpr hm
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hjm; simp [hjm]
  · intro hnot; exact False.elim (hnot hmem)

variable {D : Type*} [DivisionRing D]

/-- If $q \ge 2$ and the power map $x \mapsto x^q$ on a division ring $D$ satisfies
$(x + y)^q = x^q + y^q$ for all $x, y \in D$, then there exist $Q \ge 2$ and a ring endomorphism
$\tau : D \to+* D$ such that $\tau(x) = x^Q$ for all $x \in D$. -/
theorem exists_pow_ringHom_of_pow_map_add {q : ℕ} (hq : 2 ≤ q)
    (hadd : ∀ x y : D, (x + y) ^ q = x ^ q + y ^ q) :
    ∃ (Q : ℕ) (τ : D →+* D), 2 ≤ Q ∧ ∀ x : D, τ x = x ^ Q := by
  let σ : D →+ D :=
    { toFun := fun x ↦ x ^ q, map_zero' := zero_pow (by omega), map_add' := hadd }
  have h1 : σ 1 = 1 := one_pow q
  have hinv : ∀ x : D, x ≠ 0 → σ x⁻¹ = (σ x)⁻¹ := fun x _ ↦ inv_pow x q
  rcases hua_theorem h1 hinv with hmul | hrev
  · exact ⟨q, ringHomOfMapMul σ h1 hmul, hq, fun _ ↦ rfl⟩
  · simp only [σ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hrev
    refine ⟨q * q,
      { toFun := fun x ↦ x ^ (q * q)
        map_one' := one_pow (q * q)
        map_mul' := fun a b ↦ by rw [pow_mul, hrev a b, hrev (b ^ q) (a ^ q), ← pow_mul, ← pow_mul]
        map_zero' := zero_pow (by nlinarith)
        map_add' := fun a b ↦ by
          rw [pow_mul, hadd a b, hadd (a ^ q) (b ^ q), ← pow_mul, ← pow_mul] },
      by nlinarith, fun _ ↦ rfl⟩

/-- If $Q \ge 2$ and $\tau : D \to+* D$ is a ring endomorphism of a division ring $D$ given by
$\tau(x) = x^Q$, then $(b a)^{Q - 1} = a^{Q - 1} b^{Q - 1}$ for all $a, b \in D$. -/
theorem mul_pow_sub_one_of_pow_ringHom {Q : ℕ} (hQ : 2 ≤ Q) {τ : D →+* D}
    (hτ : ∀ x : D, τ x = x ^ Q) (a b : D) :
    (b * a) ^ (Q - 1) = a ^ (Q - 1) * b ^ (Q - 1) := by
  by_cases ha : a = 0
  · simp [ha, zero_pow (by omega : Q - 1 ≠ 0)]
  by_cases hb : b = 0
  · simp [hb, zero_pow (by omega : Q - 1 ≠ 0)]
  have hsemi : SemiconjBy a (b * a) (a * b) := (mul_assoc a b a).symm
  have hpow : a * (b * a) ^ (Q - 1) * b = (a * b) ^ Q := by
    rw [(hsemi.pow_right (Q - 1)).eq, mul_assoc, ← pow_succ (a * b) (Q - 1),
      Nat.sub_add_cancel (by omega : 1 ≤ Q)]
  have h1 : a * ((b * a) ^ (Q - 1) * b) = a * ((a ^ (Q - 1) * b ^ (Q - 1)) * b) := by
    calc a * ((b * a) ^ (Q - 1) * b)
      _ = a * (b * a) ^ (Q - 1) * b := (mul_assoc _ _ _).symm
      _ = (a * b) ^ Q := hpow
      _ = a ^ Q * b ^ Q := by rw [← hτ (a * b), map_mul, hτ a, hτ b]
      _ = (a * a ^ (Q - 1)) * (b ^ (Q - 1) * b) := by
        rw [← pow_succ' a (Q - 1), ← pow_succ b (Q - 1), Nat.sub_add_cancel (by omega : 1 ≤ Q)]
      _ = a * ((a ^ (Q - 1) * b ^ (Q - 1)) * b) := by simp only [mul_assoc]
  exact mul_right_cancel₀ hb (mul_left_cancel₀ ha h1)

/-- If $Q \ge 2$ and $\tau : D \to+* D$ satisfies $\tau(x) = x^Q$ on a division ring $D$, then
$b^{Q - 1}$ commutes with $\tau(a)$ for all $a, b \in D$. -/
theorem commute_pow_sub_one_apply_of_pow_ringHom {Q : ℕ} (hQ : 2 ≤ Q) {τ : D →+* D}
    (hτ : ∀ x : D, τ x = x ^ Q) (a b : D) : Commute (b ^ (Q - 1)) (τ a) := by
  by_cases hb : b = 0
  · rw [hb, zero_pow (by omega : Q - 1 ≠ 0)]; exact Commute.zero_left _
  have h2 : b * (b ^ (Q - 1) * a ^ Q) = b * (a ^ Q * b ^ (Q - 1)) := by
    calc b * (b ^ (Q - 1) * a ^ Q)
      _ = (b * b ^ (Q - 1)) * a ^ Q := (mul_assoc _ _ _).symm
      _ = b ^ Q * a ^ Q := by rw [← pow_succ' b (Q - 1), Nat.sub_add_cancel (by omega : 1 ≤ Q)]
      _ = (b * a) ^ Q := by rw [← hτ b, ← hτ a, ← map_mul, hτ (b * a)]
      _ = (b * a) * (b * a) ^ (Q - 1) := by
        rw [← pow_succ' (b * a) (Q - 1), Nat.sub_add_cancel (by omega : 1 ≤ Q)]
      _ = (b * a) * (a ^ (Q - 1) * b ^ (Q - 1)) := by
        rw [mul_pow_sub_one_of_pow_ringHom hQ hτ a b]
      _ = b * ((a * a ^ (Q - 1)) * b ^ (Q - 1)) := by simp only [mul_assoc]
      _ = b * (a ^ Q * b ^ (Q - 1)) := by
        rw [← pow_succ' a (Q - 1), Nat.sub_add_cancel (by omega : 1 ≤ Q)]
  rw [hτ a]; exact mul_left_cancel₀ hb h2

/-- If $Q \ge 2$ and $\tau : D \to+* D$ is a ring endomorphism of a division ring $D$ satisfying
$\tau(x) = x^Q$ for all $x \in D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_pow_ringHom {Q : ℕ} (hQ : 2 ≤ Q) {τ : D →+* D}
    (hτ : ∀ x : D, τ x = x ^ Q) : IsMulCommutative D := by
  have hE : IsMulCommutative ↥τ.fieldRange := by
    refine isMulCommutative_of_commute_pow (by omega : 1 ≤ Q - 1) fun z w ↦ Subtype.ext ?_
    rcases τ.mem_fieldRange.mp w.2 with ⟨a, ha⟩
    simpa only [Subfield.coe_mul, SubmonoidClass.coe_pow, ← ha] using
      (commute_pow_sub_one_apply_of_pow_ringHom hQ hτ a z.1).eq
  refine isMulCommutative_iff.mpr fun x y ↦ τ.injective ?_
  have hxy := congrArg Subtype.val (isMulCommutative_iff.mp hE
    ⟨τ x, τ.mem_fieldRange.mpr ⟨x, rfl⟩⟩ ⟨τ y, τ.mem_fieldRange.mpr ⟨y, rfl⟩⟩)
  simpa only [Subfield.coe_mul, ← map_mul] using hxy

/-- **Power-map additivity commutativity theorem**: if $D$ is a division ring and $q \ge 2$ is an
integer such that $(x + y)^q = x^q + y^q$ for all $x, y \in D$, then $D$ is multiplicatively
commutative. -/
theorem isMulCommutative_of_pow_map_add {q : ℕ} (hq : 2 ≤ q)
    (hadd : ∀ x y : D, (x + y) ^ q = x ^ q + y ^ q) : IsMulCommutative D := by
  rcases exists_pow_ringHom_of_pow_map_add hq hadd with ⟨Q, τ, hQ, hτ⟩
  exact isMulCommutative_of_pow_ringHom hQ hτ

/-- If $q \ge 2$ and $(x + y)^q = x^q + y^q$ holds for all $x, y$ in a division ring $D$, then the
center subring of $D$ equals $\top$. -/
theorem center_eq_top_of_pow_map_add {q : ℕ} (hq : 2 ≤ q)
    (hadd : ∀ x y : D, (x + y) ^ q = x ^ q + y ^ q) : Subring.center D = ⊤ :=
  Subring.center_eq_top_iff_isMulCommutative.mpr (isMulCommutative_of_pow_map_add hq hadd)

/-- Contrapositive of power-map additivity: on any noncommutative division ring $D$ and for every
$q \ge 2$, there exist $x, y \in D$ such that $(x + y)^q \ne x^q + y^q$. -/
theorem exists_add_pow_ne_of_not_isMulCommutative (hD : ¬ IsMulCommutative D) {q : ℕ}
    (hq : 2 ≤ q) : ∃ x y : D, (x + y) ^ q ≠ x ^ q + y ^ q := by
  by_contra hall; push Not at hall
  exact hD (isMulCommutative_of_pow_map_add hq hall)

/-- If $D$ is a division ring with infinite center and $\sum_{j=0}^{N-1} d_j z^j \in Z(D)$ for all
$z \in D$ with $N \ge 2$, $d_j \in Z(D)$ ($j < N$), and $d_{N-1} \ne 0$, then $D$ is
multiplicatively commutative. -/
theorem isMulCommutative_of_sum_mul_pow_mem_center_of_infinite_center
    [Infinite (Subring.center D)] {N : ℕ} (hN : 2 ≤ N) {d : ℕ → D}
    (hd_center : ∀ j < N, d j ∈ Subring.center D) (hd_top : d (N - 1) ≠ 0)
    (hmem : ∀ z : D, ∑ j ∈ Finset.range N, d j * z ^ j ∈ Subring.center D) :
    IsMulCommutative D := by
  refine isMulCommutative_of_pow_mem_center (by omega : 1 ≤ N - 1) fun z ↦ ?_
  rw [Subring.mem_center_iff]; intro b; let Z : Set D := Subring.center D
  have hZ_inf : Z.Infinite := Set.infinite_coe_iff.mp inferInstance
  let c : ℕ → D := fun j ↦ d j * (b * z ^ j - z ^ j * b)
  have hc_vanish : ∀ s ∈ Z, ∑ j ∈ Finset.range N, c j * s ^ j = 0 := fun s hs ↦ by
    have hcomm_b := sub_eq_zero.mpr (Subring.mem_center_iff.mp (hmem (s * z)) b)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at hcomm_b; rw [← hcomm_b]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsz : (s * z) ^ j = s ^ j * z ^ j :=
      Commute.mul_pow ((Subring.mem_center_iff.mp hs z).symm) j
    have hsj : ∀ w : D, w * s ^ j = s ^ j * w :=
      Subring.mem_center_iff.mp ((Subring.center D).pow_mem hs j)
    have hdj : ∀ w : D, w * d j = d j * w :=
      Subring.mem_center_iff.mp (hd_center j (Finset.mem_range.mp hj))
    simp only [c, hsz, mul_sub, sub_mul]
    congr 1
    · calc d j * (b * z ^ j) * s ^ j
        _ = d j * (b * (z ^ j * s ^ j)) := by simp only [mul_assoc]
        _ = d j * (b * (s ^ j * z ^ j)) := by rw [hsj (z ^ j)]
        _ = b * (d j * (s ^ j * z ^ j)) := by
          rw [← mul_assoc (d j) b, ← hdj b, mul_assoc b (d j)]
    · calc d j * (z ^ j * b) * s ^ j
        _ = d j * (z ^ j * (b * s ^ j)) := by simp only [mul_assoc]
        _ = d j * (z ^ j * (s ^ j * b)) := by rw [hsj b]
        _ = d j * (s ^ j * z ^ j) * b := by
          rw [← mul_assoc (z ^ j) (s ^ j) b, hsj (z ^ j), ← mul_assoc (d j) (s ^ j * z ^ j) b]
  have htop := eq_zero_of_sum_mul_pow_eq_zero_of_infinite hZ_inf
    (fun x hx y _ ↦ (Subring.mem_center_iff.mp hx y).symm) hc_vanish (by omega : N - 1 < N)
  exact sub_eq_zero.mp ((mul_eq_zero.mp htop).resolve_left hd_top)

/-- If $D$ is a division ring with finite center and $\sum_{j=0}^{N-1} d_j z^j \in Z(D)$ for all
$z \in D$ with $N \ge 2$ and $d_{N-1} \ne 0$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_sum_mul_pow_mem_center_of_finite_center
    [Finite (Subring.center D)] {N : ℕ} (hN : 2 ≤ N) {d : ℕ → D} (hd_top : d (N - 1) ≠ 0)
    (hmem : ∀ z : D, ∑ j ∈ Finset.range N, d j * z ^ j ∈ Subring.center D) :
    IsMulCommutative D := by
  by_contra hD; let Z : Set D := Subring.center D; have hZ_fin : Z.Finite := Set.toFinite Z
  rcases exists_ne_zero_forall_pow_ne_one_of_not_isMulCommutative hD with ⟨t, ht0, ht⟩
  let S : Set D := Set.range (fun m : ℕ ↦ t ^ m)
  have hS_inf : S.Infinite := infinite_range_pow_of_forall_pow_ne_one ht0 ht
  let P : D → D := fun z ↦ ∑ j ∈ Finset.range N, d j * z ^ j
  obtain ⟨w₀, _, hw₀_inf⟩ : ∃ w₀ ∈ Z, {s : D | s ∈ S ∧ P s = w₀}.Infinite := by
    by_contra hno; push Not at hno
    have hfin_union : (⋃ w₀ ∈ Z, {s : D | s ∈ S ∧ P s = w₀}).Finite := hZ_fin.biUnion hno
    have hsub : S ⊆ ⋃ w₀ ∈ Z, {s : D | s ∈ S ∧ P s = w₀} := fun s hs ↦
      Set.mem_biUnion (hmem s) ⟨hs, rfl⟩
    exact hS_inf (hfin_union.subset hsub)
  let d' : ℕ → D := fun j ↦ d j + (if j = 0 then -w₀ else 0)
  have hd'_vanish : ∀ s ∈ {s : D | s ∈ S ∧ P s = w₀},
      ∑ j ∈ Finset.range N, d' j * s ^ j = 0 := fun s hs ↦ by
    have hPs : ∑ j ∈ Finset.range N, d j * s ^ j = w₀ := hs.2
    simp only [d', add_mul, Finset.sum_add_distrib]
    rw [sum_range_ite_eq_mul_pow (by omega : 0 < N) (-w₀) s, pow_zero, mul_one, hPs,
      add_neg_cancel]
  have htop := eq_zero_of_sum_mul_pow_eq_zero_of_infinite hw₀_inf
    (fun _ ha _ hb ↦ commute_range_pow t ha.1 hb.1) hd'_vanish (by omega : N - 1 < N)
  have hne0 : N - 1 ≠ 0 := by omega
  simp only [d', hne0, ↓reduceIte, add_zero] at htop; exact hd_top htop

/-- **Central polynomial theorem on division rings**: let $D$ be a division ring, let $N \ge 2$,
and let $d_0, \dots, d_{N-1} \in Z(D)$ with $d_{N-1} \ne 0$. If
$\sum_{j=0}^{N-1} d_j z^j \in Z(D)$ for every $z \in D$, then $D$ is multiplicatively
commutative. -/
theorem isMulCommutative_of_sum_mul_pow_mem_center {N : ℕ} (hN : 2 ≤ N) {d : ℕ → D}
    (hd_center : ∀ j < N, d j ∈ Subring.center D) (hd_top : d (N - 1) ≠ 0)
    (hmem : ∀ z : D, ∑ j ∈ Finset.range N, d j * z ^ j ∈ Subring.center D) :
    IsMulCommutative D := by
  by_cases hfin : Finite (Subring.center D)
  · exact isMulCommutative_of_sum_mul_pow_mem_center_of_finite_center hN hd_top hmem
  · rw [← not_infinite_iff_finite, not_not] at hfin
    exact isMulCommutative_of_sum_mul_pow_mem_center_of_infinite_center hN hd_center hd_top hmem

/-- Contrapositive of the central polynomial theorem: in any noncommutative division ring $D$, for
every $N \ge 2$ and central coefficients $d_j \in Z(D)$ ($j < N$) with $d_{N-1} \ne 0$, there
exists $z \in D$ such that $\sum_{j=0}^{N-1} d_j z^j \notin Z(D)$. -/
theorem exists_sum_mul_pow_notMem_center_of_not_isMulCommutative (hD : ¬ IsMulCommutative D)
    {N : ℕ} (hN : 2 ≤ N) {d : ℕ → D} (hd_center : ∀ j < N, d j ∈ Subring.center D)
    (hd_top : d (N - 1) ≠ 0) :
    ∃ z : D, ∑ j ∈ Finset.range N, d j * z ^ j ∉ Subring.center D := by
  by_contra hall; push Not at hall
  exact hD (isMulCommutative_of_sum_mul_pow_mem_center hN hd_center hd_top hall)

/-- Sparse three-monomial central polynomial criterion: if $m_1 < m_3$, $m_2 < m_3$, and
$c_1, c_2, c_3 \in Z(D)$ with $c_3 \ne 0$ satisfy
$c_1 z^{m_1} + c_2 z^{m_2} + c_3 z^{m_3} \in Z(D)$ for all $z \in D$, then $D$ is multiplicatively
commutative. -/
theorem isMulCommutative_of_three_center_mul_pow_mem_center {m₁ m₂ m₃ : ℕ} (hm₁ : m₁ < m₃)
    (hm₂ : m₂ < m₃) {c₁ c₂ c₃ : D} (hc₁ : c₁ ∈ Subring.center D)
    (hc₂ : c₂ ∈ Subring.center D) (hc₃ : c₃ ∈ Subring.center D) (hc₃0 : c₃ ≠ 0)
    (hmem : ∀ z : D, c₁ * z ^ m₁ + c₂ * z ^ m₂ + c₃ * z ^ m₃ ∈ Subring.center D) :
    IsMulCommutative D := by
  let d : ℕ → D := fun j ↦
    (if j = m₁ then c₁ else 0) + (if j = m₂ then c₂ else 0) + (if j = m₃ then c₃ else 0)
  have hdZ : ∀ j < m₃ + 1, d j ∈ Subring.center D := fun j _ ↦ by
    refine (Subring.center D).add_mem ((Subring.center D).add_mem ?_ ?_) ?_
    · split_ifs <;> [exact hc₁; exact (Subring.center D).zero_mem]
    · split_ifs <;> [exact hc₂; exact (Subring.center D).zero_mem]
    · split_ifs <;> [exact hc₃; exact (Subring.center D).zero_mem]
  have hd_top : d (m₃ + 1 - 1) ≠ 0 := by
    simp only [d, add_tsub_cancel_right, Nat.ne_of_gt hm₁, Nat.ne_of_gt hm₂, ↓reduceIte, zero_add]
    exact hc₃0
  refine isMulCommutative_of_sum_mul_pow_mem_center (by omega : 2 ≤ m₃ + 1) hdZ hd_top fun z ↦ ?_
  have hsum : ∑ j ∈ Finset.range (m₃ + 1), d j * z ^ j =
      c₁ * z ^ m₁ + c₂ * z ^ m₂ + c₃ * z ^ m₃ := by
    simp only [d, add_mul, Finset.sum_add_distrib]
    rw [sum_range_ite_eq_mul_pow (by omega : m₁ < m₃ + 1),
      sum_range_ite_eq_mul_pow (by omega : m₂ < m₃ + 1),
      sum_range_ite_eq_mul_pow (Nat.lt_succ_self m₃)]
  rw [hsum]; exact hmem z

end DivisionRing

end PowerMapAdditivityAndCentralPolynomials

section CommutatorSymmetricAndFrobeniusAdditivity

namespace DivisionRing

/-- Linearization of self-commuting additive maps: in any associative ring $R$, if $\varphi : R \to+
R$ satisfies $\varphi(z) z = z \varphi(z)$ for all $z \in R$, then
$\varphi(x) y - y \varphi(x) = x \varphi(y) - \varphi(y) x$ for all $x, y \in R$. -/
theorem commutator_eq_of_commute_self {R : Type*} [Ring R] (φ : R →+ R)
    (hself : ∀ z : R, Commute (φ z) z) (x y : R) :
    φ x * y - y * φ x = x * φ y - φ y * x := by
  have hxy : φ (x + y) * (x + y) = (x + y) * φ (x + y) := (hself (x + y)).eq
  have hx : φ x * x = x * φ x := (hself x).eq
  have hy : φ y * y = y * φ y := (hself y).eq
  rw [map_add] at hxy
  linear_combination (norm := noncomm_ring) hxy - hx - hy

/-- Product commutator expansion for commutator-symmetric additive maps: in any associative ring
$R$, if $\varphi : R \to+ R$ satisfies $\varphi(x) y - y \varphi(x) = x \varphi(y) - \varphi(y) x$
for all $x, y \in R$, then
$[x, \varphi(y z)] = [x, \varphi(y)] z + y [x, \varphi(z)]$ for all $x, y, z \in R$. -/
theorem commutator_map_mul_of_commutator_eq {R : Type*} [Ring R] (φ : R →+ R)
    (hcomm_symm : ∀ x y : R, φ x * y - y * φ x = x * φ y - φ y * x) (x y z : R) :
    x * φ (y * z) - φ (y * z) * x =
      (x * φ y - φ y * x) * z + y * (x * φ z - φ z * x) := by
  have h1 := hcomm_symm x (y * z)
  have h2 := hcomm_symm x y
  have h3 := hcomm_symm x z
  linear_combination (norm := noncomm_ring) -h1 + h2 * z + y * h3

/-- Four-variable commutator-product identity: in any associative ring $R$, if $\varphi : R \to+ R$
satisfies $\varphi(x) y - y \varphi(x) = x \varphi(y) - \varphi(y) x$ for all $x, y \in R$, then
$(x_1 \varphi(y) - \varphi(y) x_1)(x_2 z - z x_2) +
(y x_1 - x_1 y)(x_2 \varphi(z) - \varphi(z) x_2) = 0$ for all $x_1, x_2, y, z \in R$. -/
theorem commutator_mul_add_eq_zero_of_commutator_eq {R : Type*} [Ring R] (φ : R →+ R)
    (hcomm_symm : ∀ x y : R, φ x * y - y * φ x = x * φ y - φ y * x) (x₁ x₂ y z : R) :
    (x₁ * φ y - φ y * x₁) * (x₂ * z - z * x₂) +
      (y * x₁ - x₁ * y) * (x₂ * φ z - φ z * x₂) = 0 := by
  have h12 := commutator_map_mul_of_commutator_eq φ hcomm_symm (x₁ * x₂) y z
  have h1 := commutator_map_mul_of_commutator_eq φ hcomm_symm x₁ y z
  have h2 := commutator_map_mul_of_commutator_eq φ hcomm_symm x₂ y z
  linear_combination (norm := noncomm_ring) -h12 + x₁ * h2 + h1 * x₂

/-- Balanced commutator-product equality: in any associative ring $R$, if $\varphi : R \to+ R$
satisfies $\varphi(x) y - y \varphi(x) = x \varphi(y) - \varphi(y) x$ for all $x, y \in R$, then
$[x_1, \varphi(y)][x_2, z] = [x_1, y][x_2, \varphi(z)]$ for all $x_1, x_2, y, z \in R$. -/
theorem commutator_mul_eq_of_commutator_eq {R : Type*} [Ring R] (φ : R →+ R)
    (hcomm_symm : ∀ x y : R, φ x * y - y * φ x = x * φ y - φ y * x) (x₁ x₂ y z : R) :
    (x₁ * φ y - φ y * x₁) * (x₂ * z - z * x₂) =
      (x₁ * y - y * x₁) * (x₂ * φ z - φ z * x₂) := by
  have h := commutator_mul_add_eq_zero_of_commutator_eq φ hcomm_symm x₁ x₂ y z
  linear_combination (norm := noncomm_ring) h

variable {D : Type*} [DivisionRing D]

/-- **Brešar's dichotomy for self-commuting additive maps on division rings**: let $D$ be a
division ring and let $\varphi : D \to+ D$ satisfy $\varphi(z) z = z \varphi(z)$ for every
$z \in D$. Then either $\varphi(z) \in Z(D)$ for all $z \in D$, or there exists a nonzero central
element $c \in Z(D)$ such that $z - c \varphi(z) \in Z(D)$ for all $z \in D$. -/
theorem forall_mem_center_or_exists_sub_mul_mem_center_of_commute_self
    (φ : D →+ D) (hself : ∀ z : D, Commute (φ z) z) :
    (∀ z : D, φ z ∈ Subring.center D) ∨
      ∃ c ∈ Subring.center D, c ≠ 0 ∧ ∀ z : D, z - c * φ z ∈ Subring.center D := by
  by_cases hcen : ∀ z : D, φ z ∈ Subring.center D
  · exact Or.inl hcen
  · refine Or.inr ?_
    push Not at hcen
    rcases hcen with ⟨y₀, hy₀⟩
    obtain ⟨x₁, hx₁_ne⟩ := not_forall.mp (mt Subring.mem_center_iff.mpr hy₀)
    let u₀ : D := x₁ * φ y₀ - φ y₀ * x₁
    have hu₀ : u₀ ≠ 0 := sub_ne_zero.mpr hx₁_ne
    let c : D := u₀⁻¹ * (x₁ * y₀ - y₀ * x₁)
    have hcomm_symm := commutator_eq_of_commute_self φ hself
    have hc_eq : ∀ x₂ z : D, x₂ * z - z * x₂ = c * (x₂ * φ z - φ z * x₂) := fun x₂ z ↦ by
      have hleft := congrArg (u₀⁻¹ * ·) (commutator_mul_eq_of_commutator_eq φ hcomm_symm x₁ x₂ y₀ z)
      dsimp only [u₀, c] at hleft ⊢
      rwa [← mul_assoc, inv_mul_cancel₀ hu₀, one_mul, ← mul_assoc] at hleft
    have hc0 : c ≠ 0 := fun hc0 ↦ hu₀ (by simpa [u₀, hc0] using hc_eq x₁ (φ y₀))
    have hcZ : c ∈ Subring.center D := Subring.mem_center_iff.mpr fun z ↦ by
      by_cases hz : z ∈ Subring.center D
      · exact (Subring.mem_center_iff.mp hz c).symm
      · obtain ⟨x₂, hx₂_ne⟩ := not_forall.mp (mt Subring.mem_center_iff.mpr hz)
        have hw : x₂ * φ z - φ z * x₂ ≠ 0 := fun hw0 ↦
          sub_ne_zero.mpr hx₂_ne (by rw [hc_eq x₂ z, hw0, mul_zero])
        have hzx := hc_eq (z * x₂) z
        have hlhs : z * x₂ * z - z * (z * x₂) = z * (x₂ * z - z * x₂) := by noncomm_ring
        have hrhs : z * x₂ * φ z - φ z * (z * x₂) = z * (x₂ * φ z - φ z * x₂) := by
          linear_combination (norm := noncomm_ring) -(hself z).eq * x₂
        rw [hlhs, hc_eq x₂ z, hrhs, ← mul_assoc z c, ← mul_assoc c z] at hzx
        exact mul_right_cancel₀ hw hzx
    refine ⟨c, hcZ, hc0, fun z ↦ Subring.mem_center_iff.mpr fun x₂ ↦ sub_eq_zero.mp ?_⟩
    linear_combination (norm := noncomm_ring) hc_eq x₂ z - (Subring.mem_center_iff.mp hcZ x₂) * φ z

/-- **Two-term power-combination additivity theorem**: let $D$ be a division ring, let
$a, b \in Z(D)$ with $b \ne 0$, and let $1 \le m < n$ be natural numbers. If
$z \mapsto a z^m + b z^n$ is additive on $D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_center_mul_pow_add_map_add {a b : D}
    (ha : a ∈ Subring.center D) (hb : b ∈ Subring.center D) (hb0 : b ≠ 0) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n)
    (hadd : ∀ x y : D, a * (x + y) ^ m + b * (x + y) ^ n =
      a * x ^ m + b * x ^ n + (a * y ^ m + b * y ^ n)) :
    IsMulCommutative D := by
  let φ : D →+ D :=
    { toFun := fun z ↦ a * z ^ m + b * z ^ n
      map_zero' := by simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : n ≠ 0)]
      map_add' := hadd }
  have hself : ∀ z : D, Commute (φ z) z := fun z ↦
    ((Commute.symm (Subring.mem_center_iff.mp ha z)).mul_left
      ((Commute.refl z).pow_left m)).add_left
      ((Commute.symm (Subring.mem_center_iff.mp hb z)).mul_left ((Commute.refl z).pow_left n))
  rcases forall_mem_center_or_exists_sub_mul_mem_center_of_commute_self φ hself with
    hcen | ⟨c, hcZ, hc0, hsubZ⟩
  · refine isMulCommutative_of_three_center_mul_pow_mem_center (m₁ := 0)
      (by omega : 0 < n) hmn (Subring.center D).zero_mem ha hb hb0 fun z ↦ ?_
    simpa only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_mul, zero_add] using hcen z
  · have hcaZ : -(c * a) ∈ Subring.center D :=
      (Subring.center D).neg_mem ((Subring.center D).mul_mem hcZ ha)
    have hcbZ : -(c * b) ∈ Subring.center D :=
      (Subring.center D).neg_mem ((Subring.center D).mul_mem hcZ hb)
    refine isMulCommutative_of_three_center_mul_pow_mem_center (m₁ := 1)
      (by omega : 1 < n) hmn (Subring.center D).one_mem hcaZ hcbZ
      (neg_ne_zero.mpr (mul_ne_zero hc0 hb0)) fun z ↦ ?_
    have heq : 1 * z ^ 1 + -(c * a) * z ^ m + -(c * b) * z ^ n = z - c * φ z := by
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; noncomm_ring
    rw [heq]; exact hsubZ z

/-- **Prime-power combination additivity theorem with central coefficients**: let $D$ be a division
ring, let $p$ be a prime, let $a, b \in Z(D)$ with $b \ne 0$, and let $i < k$. If
$z \mapsto a z^{p^i} + b z^{p^k}$ is additive on $D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_center_mul_pow_char_pow_add_map_add (p : ℕ) [Fact p.Prime]
    {a b : D} (ha : a ∈ Subring.center D) (hb : b ∈ Subring.center D) (hb0 : b ≠ 0) {i k : ℕ}
    (hik : i < k)
    (hadd : ∀ x y : D, a * (x + y) ^ p ^ i + b * (x + y) ^ p ^ k =
      a * x ^ p ^ i + b * x ^ p ^ k + (a * y ^ p ^ i + b * y ^ p ^ k)) :
    IsMulCommutative D :=
  isMulCommutative_of_center_mul_pow_add_map_add ha hb hb0 (Nat.pow_pos (Fact.out : p.Prime).pos)
    (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hik) hadd

/-- On any division ring $D$, if $p$ is prime, $i < k$, and $z \mapsto z^{p^i} + z^{p^k}$ is
additive on $D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_pow_char_pow_add_map_add_of_lt (p : ℕ) [Fact p.Prime]
    {i k : ℕ} (hik : i < k)
    (hadd : ∀ x y : D, (x + y) ^ p ^ i + (x + y) ^ p ^ k =
      x ^ p ^ i + x ^ p ^ k + (y ^ p ^ i + y ^ p ^ k)) :
    IsMulCommutative D :=
  isMulCommutative_of_center_mul_pow_char_pow_add_map_add p (Subring.center D).one_mem
    (Subring.center D).one_mem one_ne_zero hik fun x y ↦ by simpa only [one_mul] using hadd x y

/-- Symmetric distinct-exponent prime-power sum additivity theorem: on any division ring $D$, if $p$
is prime, $i \ne k$, and $z \mapsto z^{p^i} + z^{p^k}$ is additive on $D$, then $D$ is
multiplicatively commutative. -/
theorem isMulCommutative_of_pow_char_pow_add_map_add_of_ne (p : ℕ) [Fact p.Prime]
    {i k : ℕ} (hik : i ≠ k)
    (hadd : ∀ x y : D, (x + y) ^ p ^ i + (x + y) ^ p ^ k =
      x ^ p ^ i + x ^ p ^ k + (y ^ p ^ i + y ^ p ^ k)) :
    IsMulCommutative D := by
  rcases hik.lt_or_gt with hlt | hgt
  · exact isMulCommutative_of_pow_char_pow_add_map_add_of_lt p hlt hadd
  · refine isMulCommutative_of_pow_char_pow_add_map_add_of_lt p hgt fun x y ↦ ?_
    have hxy := hadd x y; linear_combination (norm := noncomm_ring) hxy

/-- On any division ring $D$, if $p$ is prime, $i < k$, and $z \mapsto z^{p^i} - z^{p^k}$ is
additive on $D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_pow_char_pow_sub_map_add_of_lt (p : ℕ) [Fact p.Prime]
    {i k : ℕ} (hik : i < k)
    (hadd : ∀ x y : D, (x + y) ^ p ^ i - (x + y) ^ p ^ k =
      x ^ p ^ i - x ^ p ^ k + (y ^ p ^ i - y ^ p ^ k)) :
    IsMulCommutative D :=
  isMulCommutative_of_center_mul_pow_char_pow_add_map_add p (Subring.center D).one_mem
    ((Subring.center D).neg_mem (Subring.center D).one_mem) (neg_ne_zero.mpr one_ne_zero) hik
    fun x y ↦ by
      have hxy := hadd x y; linear_combination (norm := noncomm_ring) hxy

/-- Symmetric distinct-exponent prime-power difference additivity theorem: on any division ring $D$,
if $p$ is prime, $i \ne k$, and $z \mapsto z^{p^i} - z^{p^k}$ is additive on $D$, then $D$ is
multiplicatively commutative. -/
theorem isMulCommutative_of_pow_char_pow_sub_map_add_of_ne (p : ℕ) [Fact p.Prime]
    {i k : ℕ} (hik : i ≠ k)
    (hadd : ∀ x y : D, (x + y) ^ p ^ i - (x + y) ^ p ^ k =
      x ^ p ^ i - x ^ p ^ k + (y ^ p ^ i - y ^ p ^ k)) :
    IsMulCommutative D := by
  rcases hik.lt_or_gt with hlt | hgt
  · exact isMulCommutative_of_pow_char_pow_sub_map_add_of_lt p hlt hadd
  · refine isMulCommutative_of_pow_char_pow_sub_map_add_of_lt p hgt fun x y ↦ ?_
    have hxy := hadd x y; linear_combination (norm := noncomm_ring) -hxy

/-- On any division ring $D$ with $2 \ne 0$, if $p$ is prime, $i \le k$, $1 \le k$, and
$z \mapsto z^{p^i} + z^{p^k}$ is additive on $D$, then $D$ is multiplicatively commutative. -/
theorem isMulCommutative_of_two_ne_zero_of_pow_char_pow_add_map_add (p : ℕ) [Fact p.Prime]
    (h2 : (2 : D) ≠ 0) {i k : ℕ} (hik : i ≤ k) (hk : 1 ≤ k)
    (hadd : ∀ x y : D, (x + y) ^ p ^ i + (x + y) ^ p ^ k =
      x ^ p ^ i + x ^ p ^ k + (y ^ p ^ i + y ^ p ^ k)) :
    IsMulCommutative D := by
  have hp : p.Prime := Fact.out
  rcases lt_or_eq_of_le hik with hlt | rfl
  · exact isMulCommutative_of_pow_char_pow_add_map_add_of_lt p hlt hadd
  · have hpi_ge : 2 ≤ p ^ i := by
      calc 2 ≤ p ^ 1 := by simpa using hp.two_le
        _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hk
    refine isMulCommutative_of_pow_map_add hpi_ge fun x y ↦ mul_left_cancel₀ h2 ?_
    have hxy := hadd x y; linear_combination (norm := noncomm_ring) hxy

/-- Contrapositive for prime-power sums: on any noncommutative division ring $D$, for every prime
$p$ and any $i \ne k$, there exist $x, y \in D$ with
$(x + y)^{p^i} + (x + y)^{p^k} \ne x^{p^i} + x^{p^k} + (y^{p^i} + y^{p^k})$. -/
theorem exists_pow_char_pow_add_ne_of_not_isMulCommutative (p : ℕ) [Fact p.Prime]
    (hD : ¬ IsMulCommutative D) {i k : ℕ} (hik : i ≠ k) :
    ∃ x y : D, (x + y) ^ p ^ i + (x + y) ^ p ^ k ≠
      x ^ p ^ i + x ^ p ^ k + (y ^ p ^ i + y ^ p ^ k) := by
  by_contra hall; push Not at hall
  exact hD (isMulCommutative_of_pow_char_pow_add_map_add_of_ne p hik hall)

/-- Contrapositive for prime-power differences: on any noncommutative division ring $D$, for every
prime $p$ and any $i \ne k$, there exist $x, y \in D$ with
$(x + y)^{p^i} - (x + y)^{p^k} \ne x^{p^i} - x^{p^k} + (y^{p^i} - y^{p^k})$. -/
theorem exists_pow_char_pow_sub_ne_of_not_isMulCommutative (p : ℕ) [Fact p.Prime]
    (hD : ¬ IsMulCommutative D) {i k : ℕ} (hik : i ≠ k) :
    ∃ x y : D, (x + y) ^ p ^ i - (x + y) ^ p ^ k ≠
      x ^ p ^ i - x ^ p ^ k + (y ^ p ^ i - y ^ p ^ k) := by
  by_contra hall; push Not at hall
  exact hD (isMulCommutative_of_pow_char_pow_sub_map_add_of_ne p hik hall)

/-- On a multiplicatively commutative division ring $D$ of prime characteristic $p$, every
prime-power Frobenius map $x \mapsto x^{p^n}$ is additive. -/
theorem add_pow_char_pow_of_isMulCommutative (p : ℕ) [CharP D p] [Fact p.Prime]
    (hD : IsMulCommutative D) (n : ℕ) (x y : D) :
    (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  have : CharP (Subring.center D) p :=
    ⟨fun m ↦ by rw [Subtype.ext_iff]; exact CharP.cast_eq_zero_iff D p m⟩
  have hZ : Subring.center D = ⊤ := Subring.center_eq_top_iff_isMulCommutative.mpr hD
  have hx : x ∈ Subring.center D := hZ ▸ Subring.mem_top x
  have hy : y ∈ Subring.center D := hZ ▸ Subring.mem_top y
  simpa only [Subring.coe_add, SubmonoidClass.coe_pow] using
    congrArg Subtype.val (add_pow_char_pow (⟨x, hx⟩ : Subring.center D) ⟨y, hy⟩ p n)

/-- In a division ring $D$ of prime characteristic $p$ and for any $n \ge 1$, $D$ is
multiplicatively commutative if and only if $(x + y)^{p^n} = x^{p^n} + y^{p^n}$ for all
$x, y \in D$. -/
theorem isMulCommutative_iff_add_pow_char_pow (p : ℕ) [CharP D p] [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) :
    IsMulCommutative D ↔ ∀ x y : D, (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  have hp : p.Prime := Fact.out
  refine ⟨fun hD x y ↦ add_pow_char_pow_of_isMulCommutative p hD n x y, fun hadd ↦ ?_⟩
  have hge : 2 ≤ p ^ n := by
    calc 2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  exact isMulCommutative_of_pow_map_add hge hadd

/-- In a division ring $D$ of prime characteristic $p$ and for any $i \ne k$, $D$ is
multiplicatively commutative if and only if $z \mapsto z^{p^i} + z^{p^k}$ is additive on $D$. -/
theorem isMulCommutative_iff_pow_char_pow_add_map_add_of_ne (p : ℕ) [CharP D p] [Fact p.Prime]
    {i k : ℕ} (hik : i ≠ k) :
    IsMulCommutative D ↔ ∀ x y : D, (x + y) ^ p ^ i + (x + y) ^ p ^ k =
      x ^ p ^ i + x ^ p ^ k + (y ^ p ^ i + y ^ p ^ k) := by
  refine ⟨fun hD x y ↦ ?_, isMulCommutative_of_pow_char_pow_add_map_add_of_ne p hik⟩
  rw [add_pow_char_pow_of_isMulCommutative p hD i, add_pow_char_pow_of_isMulCommutative p hD k]
  abel

/-- In a division ring $D$ of prime characteristic $p$ and for any $i \ne k$, $D$ is
multiplicatively commutative if and only if $z \mapsto z^{p^i} - z^{p^k}$ is additive on $D$. -/
theorem isMulCommutative_iff_pow_char_pow_sub_map_add_of_ne (p : ℕ) [CharP D p] [Fact p.Prime]
    {i k : ℕ} (hik : i ≠ k) :
    IsMulCommutative D ↔ ∀ x y : D, (x + y) ^ p ^ i - (x + y) ^ p ^ k =
      x ^ p ^ i - x ^ p ^ k + (y ^ p ^ i - y ^ p ^ k) := by
  refine ⟨fun hD x y ↦ ?_, isMulCommutative_of_pow_char_pow_sub_map_add_of_ne p hik⟩
  rw [add_pow_char_pow_of_isMulCommutative p hD i, add_pow_char_pow_of_isMulCommutative p hD k]
  abel

end DivisionRing

end CommutatorSymmetricAndFrobeniusAdditivity

section PowerAdditivityWitnesses

namespace DivisionRing

/-- Every real quaternion $x \in \mathbb{H}$ commutes with a nonzero quaternion $t$ of infinite
multiplicative order. -/
theorem exists_commute_forall_pow_ne_one_quaternion_real (x : Quaternion ℝ) :
    ∃ t : Quaternion ℝ, t ≠ 0 ∧ Commute x t ∧ ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1 :=
  exists_commute_forall_pow_ne_one_of_not_isMulCommutative not_isMulCommutative_quaternion_real x

/-- The squaring map $x \mapsto x^2$ is not additive on the characteristic-$0$ noncommutative
division ring `Quaternion ℝ`. -/
theorem not_forall_add_sq_quaternion_real :
    ¬ ∀ x y : Quaternion ℝ, (x + y) ^ 2 = x ^ 2 + y ^ 2 :=
  mt (isMulCommutative_of_pow_map_add (by decide : 2 ≤ 2)) not_isMulCommutative_quaternion_real

/-- The rational function field `RatFunc (ZMod 2)` over $\mathbb{F}_2$ is infinite. -/
theorem infinite_ratFunc_zmod_two : Infinite (RatFunc (ZMod 2)) :=
  Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod 2))

/-- The rational function field `RatFunc (ZMod 2)` is a multiplicatively commutative division
ring. -/
theorem isMulCommutative_ratFunc_zmod_two : IsMulCommutative (RatFunc (ZMod 2)) :=
  inferInstance

/-- On the infinite characteristic-$2$ commutative rational function field $\mathbb{F}_2(X)$,
$(x + y)^2 = x^2 + y^2$ holds for all $x, y$. -/
theorem add_sq_ratFunc_zmod_two (x y : RatFunc (ZMod 2)) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 :=
  add_pow_char x y 2

/-- On the infinite characteristic-$2$ commutative rational function field $\mathbb{F}_2(X)$,
$(x + y) + (x + y)^2 = x + x^2 + (y + y^2)$ holds for all $x, y$. -/
theorem add_add_sq_ratFunc_zmod_two (x y : RatFunc (ZMod 2)) :
    (x + y) + (x + y) ^ 2 = x + x ^ 2 + (y + y ^ 2) := by
  rw [add_sq_ratFunc_zmod_two]; abel

/-- Every nonzero element $x$ of $\mathbb{F}_2$ satisfies $x^k = 1$ for some $k \ge 1$. -/
theorem exists_pow_eq_one_zmod_two (x : ZMod 2) (hx : x ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1 :=
  ⟨1, le_rfl, pow_one_eq_one_zmod_two x hx⟩

end DivisionRing

end PowerAdditivityWitnesses
