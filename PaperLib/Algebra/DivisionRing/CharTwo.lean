module

public import PaperLib.Algebra.DivisionRing.CyclicQuaternion
public import PaperLib.Algebra.DivisionRing.HuaIdentity

import PaperLib.Algebra.DivisionRing.ArtinSchreierHua
import PaperLib.Algebra.DivisionRing.CartanBrauerHua
import PaperLib.Algebra.DivisionRing.KrylovElimination
import PaperLib.Algebra.DivisionRing.PowerAdditivity
import Mathlib.Tactic.NoncommRing

/-!
# Characteristic-Two Inversion Identities on Division Rings

This module completes the classification of additive maps $f, g : D \to+ D$ satisfying
$f(x) = x^n g(x^{-1})$ ($x \ne 0$) on noncommutative division rings $D$ of characteristic $2$,
together with characteristic-$2$ sharpness and power-additivity witnesses:
1. **Pure powers of $2$ ($n = 2^k$)**: vanishing of $\Phi_{2^k}(y)$, central $2^k$-th powers away
   from $\ker w$ when $w(1) = 0$, unital-kernel vanishing over finite and infinite centers
   (`DivisionRing.eq_zero_of_charP_two_of_two_pow_mul_self_inv_of_apply_one_eq_zero`), degree-$2$
   characterization $f(x) = x f(1)$
   (`DivisionRing.apply_eq_mul_apply_one_of_charP_two_of_apply_eq_sq_mul_self_inv`), degree-$1$
   vanishing, and higher $2$-power vanishing ($k \ge 2$).
2. **Two-term Frobenius sums ($n = 2^i + 2^k$, $i < k$)**: $\Phi_{2^i + 2^k}(y) =
   y^{2^i} + y^{2^k}$, vanishing at $1$, and vanishing over infinite and finite
   centers (`DivisionRing.eq_zero_of_charP_two_of_two_pow_add_of_apply_eq_pow_mul_self_inv`).
3. **Complete characteristic-$2$ classification and witnesses**: $f = g$, $f = g = 0$ ($n \ne 2$),
   and $f(x) = g(x) = x f(1)$ ($\forall n$), with sharpness and power-additivity witnesses on
   `CharTwoNoncommDivRing` and `RatFunc (ZMod 2)`.

## Main declarations
- `DivisionRing.eq_zero_of_charP_two_of_two_pow_mul_self_inv_of_apply_one_eq_zero`,
  `DivisionRing.apply_eq_mul_apply_one_of_charP_two_of_apply_eq_sq_mul_self_inv`,
  `DivisionRing.eq_zero_of_charP_two_of_apply_eq_mul_self_inv`,
  `DivisionRing.eq_zero_of_charP_two_of_two_le_of_apply_eq_two_pow_mul_self_inv`
- `DivisionRing.eq_zero_of_charP_two_of_two_pow_add_of_infinite_center`,
  `DivisionRing.eq_zero_of_charP_two_of_two_pow_add_of_finite_center`,
  `DivisionRing.eq_zero_of_charP_two_of_two_pow_add_of_apply_eq_pow_mul_self_inv`
- `DivisionRing.eq_zero_of_charP_two_of_apply_eq_pow_mul_self_inv`,
  `DivisionRing.apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_self_inv`,
  `DivisionRing.eq_of_charP_two_of_apply_eq_pow_mul_inv`,
  `DivisionRing.eq_zero_of_charP_two_of_apply_eq_pow_mul_inv_left`,
  `DivisionRing.apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_inv_left`
- `DivisionRing.charTwoNoncommDivRing_eq_zero_of_apply_eq_pow_mul_inv_of_ne_two`,
  `DivisionRing.ratFuncZModTwoFrobSumAddHom`, `DivisionRing.ratFuncZModTwoPowFourAddHom`,
  `DivisionRing.exists_commute_forall_pow_ne_one_charTwoNoncommDivRing`
-/

@[expose] public section

section CharTwoRingHelpers

namespace DivisionRing

/-- If $w : R \to+ D$ into a characteristic-$2$ ring vanishes on squares, $w(u v) = w(v u)$. -/
theorem apply_mul_comm_of_apply_sq_eq_zero {R D : Type*} [Ring R] [Ring D] [CharP D 2]
    {w : R →+ D} (hsq : ∀ y : R, w (y ^ 2) = 0) (u v : R) : w (u * v) = w (v * u) := by
  have hexp : (u + v) ^ 2 = u ^ 2 + (u * v + v * u) + v ^ 2 := by noncomm_ring
  have hw := congrArg w hexp
  rw [hsq, map_add, map_add, map_add, hsq, hsq, zero_add, add_zero] at hw
  exact CharTwo.add_eq_zero.mp hw.symm

/-- Expansion $(A + B z)^m = \sum_{j = 0}^m c_j z^j$ with $c_0 = A^m$ for $z \in Z(R)$. -/
theorem exists_pow_add_center_mul_eq_sum {R : Type*} [Ring R] (A B : R) (m : ℕ) :
    ∃ c : ℕ → R, c 0 = A ^ m ∧
      ∀ z ∈ Subring.center R, (A + B * z) ^ m = ∑ j ∈ Finset.range (m + 1), c j * z ^ j := by
  induction m with
  | zero => exact ⟨fun _ ↦ 1, by simp, fun _ _ ↦ by simp⟩
  | succ m ih_ex =>
    obtain ⟨c, hc0, ih⟩ := ih_ex
    refine ⟨fun j ↦ (if j ≤ m then c j * A else 0) + (if 1 ≤ j then c (j - 1) * B else 0),
      by simp [hc0, pow_succ], fun z hz ↦ ?_⟩
    have hzc : ∀ r : R, ∀ j : ℕ, z ^ j * r = r * z ^ j := fun r j ↦
      ((Commute.symm (Subring.mem_center_iff.mp hz r)).pow_left j).eq
    rw [pow_succ, ih z hz, mul_add, Finset.sum_mul, Finset.sum_mul]
    have hs1 : ∑ j ∈ Finset.range (m + 1), c j * z ^ j * A =
        ∑ j ∈ Finset.range (m + 2), (if j ≤ m then c j * A else 0) * z ^ j := by
      rw [Finset.sum_range_succ _ (m + 1), ite_eq_right (by omega), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_assoc (c j), hzc A j,
        ← mul_assoc]
    have hs2 : ∑ j ∈ Finset.range (m + 1), c j * z ^ j * (B * z) =
        ∑ j ∈ Finset.range (m + 2), (if 1 ≤ j then c (j - 1) * B else 0) * z ^ j := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte, zero_mul, add_zero,
        Nat.add_one_sub_one, le_add_iff_nonneg_left, zero_le]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc c j * z ^ j * (B * z) = c j * (z ^ j * B) * z := by simp only [mul_assoc]
        _ = c j * B * z ^ (j + 1) := by rw [hzc B j, pow_succ]; simp only [mul_assoc]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (add_mul _ _ _).symm

/-- In characteristic $2$, if $f(z^2) = (z^{2^i} + z^{2^k}) f(z)$ on $D$, commuting $x, y \in D$
satisfy $(x^{2^i} + x^{2^k}) f(y) = (y^{2^i} + y^{2^k}) f(x)$. -/
theorem pow_add_mul_apply_eq_of_commute {D : Type*} [Ring D] [CharP D 2] {i k : ℕ} {f : D →+ D}
    (hsq : ∀ z : D, f (z ^ 2) = (z ^ 2 ^ i + z ^ 2 ^ k) * f z) {x y : D} (hxy : Commute x y) :
    (x ^ 2 ^ i + x ^ 2 ^ k) * f y = (y ^ 2 ^ i + y ^ 2 ^ k) * f x := by
  have hxy2 := add_pow_two_pow hxy 1; simp only [pow_one] at hxy2
  have hlhs : f ((x + y) ^ 2) = (x ^ 2 ^ i + x ^ 2 ^ k) * f x + (y ^ 2 ^ i + y ^ 2 ^ k) * f y := by
    rw [hxy2, map_add, hsq, hsq]
  have hrhs := hsq (x + y); rw [add_pow_two_pow hxy i, add_pow_two_pow hxy k, map_add] at hrhs
  have hdiff : ((x ^ 2 ^ i + y ^ 2 ^ i) + (x ^ 2 ^ k + y ^ 2 ^ k)) * (f x + f y) +
      ((x ^ 2 ^ i + x ^ 2 ^ k) * f x + (y ^ 2 ^ i + y ^ 2 ^ k) * f y) = 0 :=
    CharTwo.add_eq_zero.mpr (hrhs.symm.trans hlhs)
  have halg : (x ^ 2 ^ i + x ^ 2 ^ k) * f y + (y ^ 2 ^ i + y ^ 2 ^ k) * f x =
      ((x ^ 2 ^ i + y ^ 2 ^ i) + (x ^ 2 ^ k + y ^ 2 ^ k)) * (f x + f y) +
        ((x ^ 2 ^ i + x ^ 2 ^ k) * f x + (y ^ 2 ^ i + y ^ 2 ^ k) * f y) := by
    simp only [add_mul, mul_add]; abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (halg.trans hdiff)

private lemma conj_pow_of_ne_zero {D : Type*} [DivisionRing D] {u : D} (hu : u ≠ 0) (a : D)
    (m : ℕ) : (u * a * u⁻¹) ^ m = u * a ^ m * u⁻¹ := by
  induction m with
  | zero => simp [hu]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc (u * a ^ m * u⁻¹) * (u * a * u⁻¹) = u * a ^ m * (u⁻¹ * u) * a * u⁻¹ := by
          simp only [mul_assoc]
      _ = u * (a ^ m * a) * u⁻¹ := by rw [inv_mul_cancel₀ hu, mul_one, mul_assoc u]

/-- Over an infinite center $Z(D)$, for $i < k$ some $c \in Z(D)$ has $c^{2^i} + c^{2^k} \ne 0$. -/
theorem exists_center_pow_add_pow_ne_zero_of_infinite {D : Type*} [DivisionRing D]
    [Infinite (Subring.center D)] {i k : ℕ} (hik : i < k) :
    ∃ c ∈ Subring.center D, c ^ 2 ^ i + c ^ 2 ^ k ≠ 0 := by
  by_contra hall; push Not at hall
  have hS_inf : ((Subring.center D : Set D)).Infinite :=
    Set.infinite_coe_iff.mp ‹Infinite (Subring.center D)›
  have hS_comm : ∀ x ∈ (Subring.center D : Set D), ∀ y ∈ (Subring.center D : Set D),
      Commute x y := fun x hx y _ ↦ (Subring.mem_center_iff.mp hx y).symm
  let d : ℕ → D := fun j ↦ if j = 2 ^ i then 1 else if j = 2 ^ k then 1 else 0
  have hne_exp : 2 ^ i ≠ 2 ^ k := ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hik)
  have hsum : ∀ s ∈ (Subring.center D : Set D), ∑ j ∈ Finset.range (2 ^ k + 1), d j * s ^ j = 0 :=
    fun s hs ↦ by
      have hsplit : ∀ j : ℕ, d j * s ^ j = (if j = 2 ^ i then (1 : D) * s ^ j else 0) +
          (if j = 2 ^ k then (1 : D) * s ^ j else 0) := fun j ↦ by
        dsimp only [d]; by_cases hji : j = 2 ^ i
        · subst hji; simp [hne_exp]
        · by_cases hjk : j = 2 ^ k; · subst hjk; simp [hji]
          · simp [hji, hjk]
      have hlt_ik : 2 ^ i < 2 ^ k + 1 :=
        Nat.lt_succ_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hik)
      rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp [Finset.mem_range, hlt_ik, hall s hs]
  have hd_zero := eq_zero_of_sum_mul_pow_eq_zero_of_infinite hS_inf hS_comm hsum
    (i := 2 ^ k) (Nat.lt_succ_self _)
  simp [d, hne_exp.symm] at hd_zero

end DivisionRing

end CharTwoRingHelpers

section CharTwoPurePower

namespace DivisionRing

variable {D : Type*} [DivisionRing D] [CharP D 2]

/-- On a characteristic-$2$ division ring $D$, $\Phi_{2^k}(y) = 0$ for all $k$ and $y$. -/
theorem huaPhi_two_pow_eq_zero_of_charP_two (k : ℕ) (y : D) : huaPhi (2 ^ k) y = 0 := by
  simp only [huaPhi_apply, CharTwo.sub_eq_add]
  rw [add_pow_two_pow (Commute.one_left y) k, one_pow]
  abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]

/-- In characteristic $2$, if $w(x) = x^{2^k} w(x^{-1})$ ($x \ne 0$), then $w(y^2 a) = y^{2^k} w(a)$
whenever $a, y \in D$ commute. -/
theorem apply_sq_mul_eq_two_pow_mul_of_commute {k : ℕ} {w : D →+ D}
    (hw : ∀ x : D, x ≠ 0 → w x = x ^ 2 ^ k * w x⁻¹) {a y : D} (hay : Commute a y) :
    w (y ^ 2 * a) = y ^ 2 ^ k * w a := by
  have h := apply_sq_mul_of_commute Nat.one_le_two_pow hw hay
  rwa [huaPhi_two_pow_eq_zero_of_charP_two, zero_mul, zero_sub, CharTwo.neg_eq] at h

/-- In characteristic $2$, if $w(x) = x^{2^k} w(x^{-1})$ ($x \ne 0$) and $w(1) = 0$, every $y \in D$
with $w(y) \ne 0$ satisfies $y^{2^k} \in Z(D)$. -/
theorem pow_two_pow_mem_center_of_apply_ne_zero {k : ℕ} {w : D →+ D}
    (hw : ∀ x : D, x ≠ 0 → w x = x ^ 2 ^ k * w x⁻¹) (hw1 : w 1 = 0) {y : D} (hwy : w y ≠ 0) :
    y ^ 2 ^ k ∈ Subring.center D := by
  have hy0 : y ≠ 0 := fun h ↦ hwy (by simp [h])
  have hsq : ∀ z : D, w (z ^ 2) = 0 := fun z ↦ by
    have h := apply_sq_mul_eq_two_pow_mul_of_commute hw (Commute.one_left z)
    rwa [mul_one, hw1, mul_zero] at h
  have hconj : ∀ {u : D}, u ≠ 0 → ∀ x : D, w (u * x * u⁻¹) = w x := fun {u} hu x ↦ by
    calc w (u * x * u⁻¹) = w (u * (x * u⁻¹)) := by rw [mul_assoc]
      _ = w ((x * u⁻¹) * u) := apply_mul_comm_of_apply_sq_eq_zero hsq u (x * u⁻¹)
      _ = w x := by rw [mul_assoc, inv_mul_cancel₀ hu, mul_one]
  rw [Subring.mem_center_iff]; intro u
  by_cases hu : u = 0; · simp [hu]
  have hz0 : u * y⁻¹ * u⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hu (inv_ne_zero hy0)) (inv_ne_zero hu)
  have hz_inv : (u * y⁻¹ * u⁻¹)⁻¹ = u * y * u⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]
  have h1 : w y⁻¹ = (u * (y⁻¹) ^ 2 ^ k * u⁻¹) * w y := by
    rw [← hconj hu y⁻¹, hw _ hz0, conj_pow_of_ne_zero hu y⁻¹ (2 ^ k), hz_inv, hconj hu y]
  have h2 : w y⁻¹ = (y⁻¹) ^ 2 ^ k * w y := by rw [hw y⁻¹ (inv_ne_zero hy0), inv_inv]
  have heq : u * (y ^ 2 ^ k)⁻¹ * u⁻¹ = (y ^ 2 ^ k)⁻¹ := by
    simpa only [inv_pow] using mul_right_cancel₀ hwy (h1.symm.trans h2)
  have hcomm_inv : Commute u (y ^ 2 ^ k)⁻¹ := by
    calc u * (y ^ 2 ^ k)⁻¹ = (u * (y ^ 2 ^ k)⁻¹ * u⁻¹) * u := by
          rw [mul_assoc _ u⁻¹, inv_mul_cancel₀ hu, mul_one]
      _ = (y ^ 2 ^ k)⁻¹ * u := by rw [heq]
  have hyk0 : y ^ 2 ^ k ≠ 0 := pow_ne_zero _ hy0
  calc u * y ^ 2 ^ k = y ^ 2 ^ k * ((y ^ 2 ^ k)⁻¹ * u) * y ^ 2 ^ k := by
        rw [← mul_assoc, mul_inv_cancel₀ hyk0, one_mul]
    _ = y ^ 2 ^ k * (u * (y ^ 2 ^ k)⁻¹) * y ^ 2 ^ k := by rw [← hcomm_inv.eq]
    _ = y ^ 2 ^ k * u := by
        rw [← mul_assoc (y ^ 2 ^ k) u, mul_assoc (y ^ 2 ^ k * u), inv_mul_cancel₀ hyk0, mul_one]

/-- Over infinite $Z(D)$ in characteristic $2$, $\{z^2 \mid z \in Z(D),\, z \ne 0\}$ is infinite. -/
theorem infinite_range_sq_center_of_charP_two [Infinite (Subring.center D)] :
    Set.Infinite {s : D | ∃ z : Subring.center D, (z : D) ≠ 0 ∧ s = (z : D) ^ 2} := by
  let sqMap : Subring.center D → D := fun z ↦ (z : D) ^ 2
  have hinj : Function.Injective sqMap := fun a b hab ↦ by
    have hcomm : Commute (a : D) (b : D) := Subring.mem_center_iff.mp b.2 (a : D)
    have hsum : ((a : D) + (b : D)) ^ 2 = 0 := by
      have h2 := add_pow_two_pow hcomm 1
      simp only [pow_one] at h2; dsimp only [sqMap] at hab
      rw [h2, hab, CharTwo.add_self_eq_zero]
    exact Subtype.ext (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsum))
  have hrange : (Set.range sqMap).Infinite := Set.infinite_range_of_injective hinj
  intro hfin
  refine hrange ((hfin.union (Set.finite_singleton 0)).subset ?_)
  rintro s ⟨z, rfl⟩
  by_cases hz0 : (z : D) = 0
  · exact Or.inr (by simp [sqMap, hz0])
  · exact Or.inl ⟨z, hz0, rfl⟩

private lemma eq_zero_of_charP_two_two_pow_of_apply_one_eq_zero_of_finite_center
    [Finite (Subring.center D)] (hD : ¬ IsMulCommutative D) {k : ℕ} {w : D →+ D}
    (hw : ∀ x : D, x ≠ 0 → w x = x ^ 2 ^ k * w x⁻¹) (hw1 : w 1 = 0) : w = 0 := by
  by_contra hw_ne
  obtain ⟨y₀, hwy₀⟩ := DFunLike.ne_iff.mp hw_ne
  have hy₀_center : y₀ ^ 2 ^ k ∈ Subring.center D :=
    pow_two_pow_mem_center_of_apply_ne_zero hw hw1 hwy₀
  obtain ⟨t, ht0, hyt_comm, ht_ord⟩ :=
    exists_commute_forall_pow_ne_one_of_not_isMulCommutative hD y₀
  have ht_not_center : t ^ 2 ^ k ∉ Subring.center D := fun hc ↦ by
    cases nonempty_fintype (Subring.center D)ˣ
    let u : (Subring.center D)ˣ := Units.mk0 ⟨t ^ 2 ^ k, hc⟩
      (fun h ↦ pow_ne_zero (2 ^ k) ht0 (congrArg Subtype.val h))
    have hval : (t ^ 2 ^ k) ^ Fintype.card (Subring.center D)ˣ = 1 :=
      congrArg (fun v : (Subring.center D)ˣ ↦ (v.1 : D)) (pow_card_eq_one (x := u))
    rw [← pow_mul] at hval
    exact ht_ord _ (Nat.mul_pos Nat.one_le_two_pow Fintype.card_pos) hval
  have hwt : w t = 0 := by
    by_contra hwt_ne; exact ht_not_center (pow_two_pow_mem_center_of_apply_ne_zero hw hw1 hwt_ne)
  have hw_sum : w (y₀ + t) ≠ 0 := by rw [map_add, hwt, add_zero]; exact hwy₀
  have hsum_center := pow_two_pow_mem_center_of_apply_ne_zero hw hw1 hw_sum
  rw [add_pow_two_pow hyt_comm k] at hsum_center
  have hdiff := (Subring.center D).add_mem hsum_center hy₀_center
  rw [add_comm (y₀ ^ 2 ^ k), add_assoc, CharTwo.add_self_eq_zero, add_zero] at hdiff
  exact ht_not_center hdiff

private lemma eq_zero_of_charP_two_two_pow_of_apply_one_eq_zero_of_infinite_center
    [Infinite (Subring.center D)] (hD : ¬ IsMulCommutative D) {k : ℕ} {w : D →+ D}
    (hw : ∀ x : D, x ≠ 0 → w x = x ^ 2 ^ k * w x⁻¹) (hw1 : w 1 = 0) : w = 0 := by
  by_contra hw_ne
  obtain ⟨y₀, hwy₀⟩ := DFunLike.ne_iff.mp hw_ne
  refine hD (isMulCommutative_of_pow_mem_center (Nat.one_le_two_pow (n := k)) fun x ↦ ?_)
  by_cases hwx : w x = 0
  · rw [Subring.mem_center_iff]; intro g
    obtain ⟨c, hc0, hpow⟩ := exists_pow_add_center_mul_eq_sum x y₀ (2 ^ k)
    let S : Set D := {s : D | ∃ z : Subring.center D, (z : D) ≠ 0 ∧ s = (z : D) ^ 2}
    have hS_sub : ∀ s ∈ S, s ∈ Subring.center D := by
      rintro s ⟨z, _, rfl⟩; exact (Subring.center D).pow_mem z.2 2
    have hS_comm : ∀ a ∈ S, ∀ b ∈ S, Commute a b := fun a ha b _ ↦
      (Subring.mem_center_iff.mp (hS_sub a ha) b).symm
    have hpoly_zero : ∀ s ∈ S, ∑ j ∈ Finset.range (2 ^ k + 1),
        (g * c j + c j * g) * s ^ j = 0 := by
      rintro s ⟨z, hz0, rfl⟩
      have hyz : Commute y₀ (z : D) := Subring.mem_center_iff.mp z.2 y₀
      have hw_ys : w (y₀ * (z : D) ^ 2) ≠ 0 := by
        rw [(hyz.pow_right 2).eq, apply_sq_mul_eq_two_pow_mul_of_commute hw hyz]
        exact mul_ne_zero (pow_ne_zero (2 ^ k) hz0) hwy₀
      have hw_xys : w (x + y₀ * (z : D) ^ 2) ≠ 0 := by rw [map_add, hwx, zero_add]; exact hw_ys
      have hc_xys := Subring.mem_center_iff.mp
        (pow_two_pow_mem_center_of_apply_ne_zero hw hw1 hw_xys) g
      have hzero : g * (x + y₀ * (z : D) ^ 2) ^ 2 ^ k +
          (x + y₀ * (z : D) ^ 2) ^ 2 ^ k * g = 0 := CharTwo.add_eq_zero.mpr hc_xys
      rw [hpow _ ((Subring.center D).pow_mem z.2 2), Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib] at hzero
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hzero
      have hzj' : Commute (((z : D) ^ 2) ^ j) g :=
        (Subring.mem_center_iff.mp ((Subring.center D).pow_mem
          ((Subring.center D).pow_mem z.2 2) j) g).symm
      rw [add_mul, mul_assoc g, mul_assoc (c j) _ g, hzj'.eq, ← mul_assoc (c j)]
    have h0 := eq_zero_of_sum_mul_pow_eq_zero_of_infinite infinite_range_sq_center_of_charP_two
      hS_comm hpoly_zero (i := 0) (Nat.zero_lt_succ _)
    rw [hc0] at h0; exact CharTwo.add_eq_zero.mp h0
  · exact pow_two_pow_mem_center_of_apply_ne_zero hw hw1 hwx

/-- **Unital-kernel vanishing for pure powers of $2$**: on a noncommutative characteristic-$2$
division ring $D$, if $w(x) = x^{2^k} w(x^{-1})$ ($x \ne 0$) and $w(1) = 0$, then $w = 0$. -/
theorem eq_zero_of_charP_two_of_two_pow_mul_self_inv_of_apply_one_eq_zero
    (hD : ¬ IsMulCommutative D) {k : ℕ} {w : D →+ D}
    (hw : ∀ x : D, x ≠ 0 → w x = x ^ 2 ^ k * w x⁻¹) (hw1 : w 1 = 0) : w = 0 := by
  by_cases hfin : Finite (Subring.center D)
  · exact eq_zero_of_charP_two_two_pow_of_apply_one_eq_zero_of_finite_center hD hw hw1
  · have : Infinite (Subring.center D) := not_finite_iff_infinite.mp hfin
    exact eq_zero_of_charP_two_two_pow_of_apply_one_eq_zero_of_infinite_center hD hw hw1

/-- **Characteristic-$2$ degree-$2$ characterization**: on a noncommutative characteristic-$2$
division ring $D$, if $f(x) = x^2 f(x^{-1})$ ($x \ne 0$), then $f(x) = x f(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_charP_two_of_apply_eq_sq_mul_self_inv
    (hD : ¬ IsMulCommutative D) {f : D →+ D} (hf : ∀ x : D, x ≠ 0 → f x = x ^ 2 * f x⁻¹) (x : D) :
    f x = x * f 1 := by
  let w : D →+ D := f + AddMonoidHom.mulRight (f 1)
  have hw1 : w 1 = 0 := by simp [w, CharTwo.add_self_eq_zero]
  have hw : ∀ z : D, z ≠ 0 → w z = z ^ 2 * w z⁻¹ := fun z hz ↦ by
    simp only [w, AddMonoidHom.add_apply]
    rw [hf z hz, mulRight_apply_eq_sq_mul_inv (f 1) hz, ← mul_add]
  have hw0 := eq_zero_of_charP_two_of_two_pow_mul_self_inv_of_apply_one_eq_zero
    (k := 1) hD (fun z hz ↦ by simpa using hw z hz) hw1
  exact CharTwo.add_eq_zero.mp (by simpa [w] using DFunLike.congr_fun hw0 x)

/-- **Characteristic-$2$ degree-$1$ vanishing**: on a noncommutative characteristic-$2$ division
ring $D$, every $f : D \to+ D$ satisfying $f(x) = x f(x^{-1})$ ($x \ne 0$) vanishes identically. -/
theorem eq_zero_of_charP_two_of_apply_eq_mul_self_inv (hD : ¬ IsMulCommutative D) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x * f x⁻¹) : f = 0 := by
  have hf_pow : ∀ x : D, x ≠ 0 → f x = x ^ 2 ^ 0 * f x⁻¹ := fun x hx ↦ by simpa using hf x hx
  suffices hf1 : f 1 = 0 from
    eq_zero_of_charP_two_of_two_pow_mul_self_inv_of_apply_one_eq_zero hD hf_pow hf1
  by_contra hf1
  let ψ : D →+ D := (AddMonoidHom.mulRight (f 1)⁻¹).comp f
  have hψ_sq : ∀ z : D, ψ (z ^ 2) = z := fun z ↦ by
    have h := apply_sq_mul_eq_two_pow_mul_of_commute hf_pow (Commute.one_left z)
    simp only [mul_one, pow_zero, pow_one] at h; simp [ψ, h, mul_assoc, mul_inv_cancel₀ hf1]
  have hψ_comm : ∀ u v : D, ψ (u * v + v * u) = 0 := fun u v ↦ by
    have hexp : (u + v) ^ 2 = u ^ 2 + (u * v + v * u) + v ^ 2 := by noncomm_ring
    have h := congrArg ψ hexp; rw [hψ_sq, map_add, map_add, hψ_sq, hψ_sq] at h
    have h0 : (u + ψ (u * v + v * u) + v) + (u + v) = 0 := CharTwo.add_eq_zero.mpr h.symm
    abel_nf at h0; simpa [two_smul, CharTwo.add_self_eq_zero] using h0
  refine hD ⟨⟨fun x y ↦ ?_⟩⟩
  have hjordan : (x * y + y * x) ^ 2 =
      (x * (y * x * y) + (y * x * y) * x) + ((x * y) * (y * x) + (y * x) * (x * y)) := by
    noncomm_ring
  have hxy : x * y + y * x = 0 := by
    rw [← hψ_sq (x * y + y * x), hjordan, map_add, hψ_comm, hψ_comm, add_zero]
  exact CharTwo.add_eq_zero.mp hxy

private lemma commute_self_of_charP_two_two_pow_apply_one_eq_one {k : ℕ} {ψ : D →+ D}
    (hψ_inv : ∀ x : D, x ≠ 0 → ψ x = x ^ 2 ^ k * ψ x⁻¹) (hψ1 : ψ 1 = 1) (x : D) :
    Commute (ψ x) x := by
  by_cases hD : IsMulCommutative D; · exact (hD.is_comm).comm (ψ x) x
  by_cases hx : x = 0; · simp [hx]
  let wx : D →+ D := AddMonoidHom.mk' (fun y ↦ x⁻¹ * ψ (x * y * x⁻¹) * x + ψ y) fun a b ↦ by
    simp only [mul_add, add_mul, map_add]; abel
  have hwx1 : wx 1 = 0 := by
    simp [wx, mul_inv_cancel₀ hx, hψ1, inv_mul_cancel₀ hx, CharTwo.add_self_eq_zero]
  have hwx_inv : ∀ y : D, y ≠ 0 → wx y = y ^ 2 ^ k * wx y⁻¹ := fun y hy ↦ by
    have hxy0 : x * y * x⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) (inv_ne_zero hx)
    have hxy_inv : (x * y * x⁻¹)⁻¹ = x * y⁻¹ * x⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    simp only [wx, AddMonoidHom.mk'_apply]
    rw [hψ_inv _ hxy0, conj_pow_of_ne_zero hx y (2 ^ k), hxy_inv, hψ_inv y hy, mul_add]; congr 1
    calc x⁻¹ * (x * y ^ 2 ^ k * x⁻¹ * ψ (x * y⁻¹ * x⁻¹)) * x =
          (x⁻¹ * x) * y ^ 2 ^ k * (x⁻¹ * ψ (x * y⁻¹ * x⁻¹) * x) := by simp only [mul_assoc]
      _ = y ^ 2 ^ k * (x⁻¹ * ψ (x * y⁻¹ * x⁻¹) * x) := by
          rw [inv_mul_cancel₀ hx, one_mul, mul_assoc]
  have hwx0 := eq_zero_of_charP_two_of_two_pow_mul_self_inv_of_apply_one_eq_zero hD hwx_inv hwx1
  have hxx : x⁻¹ * ψ (x * x * x⁻¹) * x + ψ x = 0 := DFunLike.congr_fun hwx0 x
  rw [mul_assoc x x x⁻¹, mul_inv_cancel₀ hx, mul_one] at hxx
  have hmul : x * (x⁻¹ * ψ x * x) = x * ψ x := congrArg (x * ·) (CharTwo.add_eq_zero.mp hxx)
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hx, one_mul] at hmul

/-- **Characteristic-$2$ higher $2$-power vanishing ($n = 2^k$, $k \ge 2$)**: on noncommutative $D$
of characteristic $2$, if $2 \le k$ and $f(x) = x^{2^k} f(x^{-1})$ ($x \ne 0$), then $f = 0$. -/
theorem eq_zero_of_charP_two_of_two_le_of_apply_eq_two_pow_mul_self_inv
    (hD : ¬ IsMulCommutative D) {k : ℕ} (hk : 2 ≤ k) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ 2 ^ k * f x⁻¹) : f = 0 := by
  suffices hf1 : f 1 = 0 from
    eq_zero_of_charP_two_of_two_pow_mul_self_inv_of_apply_one_eq_zero hD hf hf1
  by_contra hf1
  let ψ : D →+ D := (AddMonoidHom.mulRight (f 1)⁻¹).comp f
  have hψ1 : ψ 1 = 1 := by simp [ψ, mul_inv_cancel₀ hf1]
  have hψ_inv : ∀ x : D, x ≠ 0 → ψ x = x ^ 2 ^ k * ψ x⁻¹ := fun x hx ↦ by
    simp [ψ, hf x hx, mul_assoc]
  have hψ_sq : ∀ z : D, ψ (z ^ 2) = z ^ 2 ^ k := fun z ↦ by
    simpa [hψ1] using apply_sq_mul_eq_two_pow_mul_of_commute hψ_inv (Commute.one_left z)
  have hψ_comm := commute_self_of_charP_two_two_pow_apply_one_eq_one hψ_inv hψ1
  rcases forall_mem_center_or_exists_sub_mul_mem_center_of_commute_self ψ hψ_comm with
    hcenter | ⟨c, hc_center, hc0, hsub⟩
  · exact hD (isMulCommutative_of_pow_mem_center Nat.one_le_two_pow fun z ↦
      hψ_sq z ▸ hcenter (z ^ 2))
  · have h2lt : 2 < 2 ^ k := (pow_one 2).symm ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    refine hD (isMulCommutative_of_three_center_mul_pow_mem_center (m₁ := 0) (m₂ := 2)
      (m₃ := 2 ^ k) (c₁ := 0) (c₂ := 1) (c₃ := -c) Nat.one_le_two_pow h2lt
      (Subring.center D).zero_mem (Subring.center D).one_mem
      ((Subring.center D).neg_mem hc_center) (neg_ne_zero.mpr hc0) fun z ↦ ?_)
    have hz := hsub (z ^ 2); rw [hψ_sq] at hz; simpa [sub_eq_add_neg] using hz

/-- On a characteristic-$2$ division ring $D$, $\Phi_{2^i + 2^k}(y) = y^{2^i} + y^{2^k}$. -/
theorem huaPhi_two_pow_add_two_pow_of_charP_two (i k : ℕ) (y : D) :
    huaPhi (2 ^ i + 2 ^ k) y = y ^ 2 ^ i + y ^ 2 ^ k := by
  simp only [huaPhi_apply, CharTwo.sub_eq_add]
  rw [pow_add, pow_add, add_pow_two_pow (Commute.one_left y) i,
    add_pow_two_pow (Commute.one_left y) k, one_pow, one_pow]
  simp only [mul_add, add_mul, one_mul, mul_one]; abel_nf; simp [two_smul, CharTwo.add_self_eq_zero]

/-- On noncommutative $D$ of characteristic $2$, if $i < k$ and $f(x) = x^{2^i + 2^k} f(x^{-1})$
($x \ne 0$), then $f(1) = 0$. -/
theorem apply_one_eq_zero_of_charP_two_of_two_pow_add (hD : ¬ IsMulCommutative D) {i k : ℕ}
    (hik : i < k) {f : D →+ D} (hf : ∀ x : D, x ≠ 0 → f x = x ^ (2 ^ i + 2 ^ k) * f x⁻¹) :
    f 1 = 0 := by
  obtain ⟨t, ht0, _, ht_ord⟩ := exists_commute_forall_pow_ne_one_of_not_isMulCommutative hD 1
  have h1 := huaPhi_mul_apply_one_eq_zero_of_charP_two
    (Nat.one_le_two_pow.trans (Nat.le_add_right _ _)) hf t
  rw [huaPhi_two_pow_add_two_pow_of_charP_two, add_comm, ← CharTwo.sub_eq_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left
    (pow_ne_pow_of_forall_pow_ne_one ht0 ht_ord (Nat.pow_lt_pow_right (by decide : 1 < 2) hik))

/-- On noncommutative $D$ of characteristic $2$, if $i < k$ and $f(x) = x^{2^i + 2^k} f(x^{-1})$
($x \ne 0$), then $f(z^2) = (z^{2^i} + z^{2^k}) f(z)$ for all $z \in D$. -/
theorem apply_sq_eq_pow_add_mul_of_two_pow_add (hD : ¬ IsMulCommutative D) {i k : ℕ} (hik : i < k)
    {f : D →+ D} (hf : ∀ x : D, x ≠ 0 → f x = x ^ (2 ^ i + 2 ^ k) * f x⁻¹) (z : D) :
    f (z ^ 2) = (z ^ 2 ^ i + z ^ 2 ^ k) * f z := by
  have h := apply_sq_mul_of_commute (Nat.one_le_two_pow.trans (Nat.le_add_right _ _)) hf
    (Commute.one_left z)
  rwa [mul_one, mul_one, apply_one_eq_zero_of_charP_two_of_two_pow_add hD hik hf, mul_zero,
    sub_zero, huaPhi_two_pow_add_two_pow_of_charP_two] at h

/-- Over an infinite center in characteristic $2$, if $i < k$ and $f(x) = x^{2^i + 2^k} f(x^{-1})$
($x \ne 0$) on noncommutative $D$, then $f = 0$. -/
theorem eq_zero_of_charP_two_of_two_pow_add_of_infinite_center [Infinite (Subring.center D)]
    (hD : ¬ IsMulCommutative D) {i k : ℕ} (hik : i < k) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ (2 ^ i + 2 ^ k) * f x⁻¹) : f = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq := apply_sq_eq_pow_add_mul_of_two_pow_add hD hik hf
  obtain ⟨c, hc_center, hc_ne⟩ := exists_center_pow_add_pow_ne_zero_of_infinite (D := D) hik
  have hprop : ∀ z : D, (c ^ 2 ^ i + c ^ 2 ^ k) * f z = (z ^ 2 ^ i + z ^ 2 ^ k) * f c :=
    fun z ↦ pow_add_mul_apply_eq_of_commute hsq (Subring.mem_center_iff.mp hc_center z).symm
  have hfc : f c = 0 := by
    by_contra hfc
    have hlin : ∀ z : D, z ^ 2 ^ i + z ^ 2 ^ k = (c ^ 2 ^ i + c ^ 2 ^ k) * f z * (f c)⁻¹ :=
      fun z ↦ by rw [hprop z, mul_assoc, mul_inv_cancel₀ hfc, mul_one]
    refine hD (isMulCommutative_of_pow_char_pow_add_map_add_of_lt 2 hik fun x y ↦ ?_)
    rw [hlin (x + y), hlin x, hlin y, map_add, mul_add, add_mul]
  ext z; have hz := hprop z; rw [hfc, mul_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left hc_ne

/-- Over a finite center in characteristic $2$, if $i < k$ and $f(x) = x^{2^i + 2^k} f(x^{-1})$
($x \ne 0$) on noncommutative $D$, then $f = 0$. -/
theorem eq_zero_of_charP_two_of_two_pow_add_of_finite_center [Finite (Subring.center D)]
    (hD : ¬ IsMulCommutative D) {i k : ℕ} (hik : i < k) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ (2 ^ i + 2 ^ k) * f x⁻¹) : f = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq := apply_sq_eq_pow_add_mul_of_two_pow_add hD hik hf
  by_contra hf_ne
  obtain ⟨x₀, hfx₀⟩ := DFunLike.ne_iff.mp hf_ne
  obtain ⟨t, ht0, hxt_comm, ht_ord⟩ :=
    exists_commute_forall_pow_ne_one_of_not_isMulCommutative hD x₀
  have ht_sum_ne : t ^ 2 ^ i + t ^ 2 ^ k ≠ 0 := by
    rw [add_comm, ← CharTwo.sub_eq_add]
    exact pow_ne_pow_of_forall_pow_ne_one ht0 ht_ord (Nat.pow_lt_pow_right (by decide : 1 < 2) hik)
  have hft : f t ≠ 0 := fun hft0 ↦ by
    have hprop := pow_add_mul_apply_eq_of_commute hsq hxt_comm.symm
    rw [hft0, mul_zero] at hprop; exact mul_ne_zero ht_sum_ne hfx₀ hprop
  let c₀ : D := (t ^ 2 ^ i + t ^ 2 ^ k)⁻¹ * f t
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero ht_sum_ne) hft
  let φ : D →+ D := (AddMonoidHom.mulRight c₀⁻¹).comp f
  have hφ_sq : ∀ z : D, φ (z ^ 2) = (z ^ 2 ^ i + z ^ 2 ^ k) * φ z := fun z ↦ by
    simp [φ, hsq z, mul_assoc]
  have hφE : ∀ s ∈ Subfield.setCentralizer ({t} : Set D), φ s = s ^ 2 ^ i + s ^ 2 ^ k :=
    fun s hs ↦ by
      have hts : Commute t s := Subfield.mem_setCentralizer_iff.mp hs t rfl
      have hprop := pow_add_mul_apply_eq_of_commute hsq hts
      have hcomm_inv : Commute (t ^ 2 ^ i + t ^ 2 ^ k)⁻¹ (s ^ 2 ^ i + s ^ 2 ^ k) :=
        ((((hts.pow_left _).pow_right _).add_right ((hts.pow_left _).pow_right _)).add_left
          (((hts.pow_left _).pow_right _).add_right ((hts.pow_left _).pow_right _))).inv_left₀
      have hfs : f s = (s ^ 2 ^ i + s ^ 2 ^ k) * c₀ := by
        calc f s = (t ^ 2 ^ i + t ^ 2 ^ k)⁻¹ * ((t ^ 2 ^ i + t ^ 2 ^ k) * f s) := by
              rw [← mul_assoc, inv_mul_cancel₀ ht_sum_ne, one_mul]
          _ = (t ^ 2 ^ i + t ^ 2 ^ k)⁻¹ * (s ^ 2 ^ i + s ^ 2 ^ k) * f t := by
              rw [hprop, mul_assoc]
          _ = (s ^ 2 ^ i + s ^ 2 ^ k) * c₀ := by rw [hcomm_inv.eq, mul_assoc]
      simp [φ, hfs, mul_assoc, mul_inv_cancel₀ hc₀]
  have : IsMulCommutative (Subfield.setCentralizer ({t} : Set D)) :=
    isMulCommutative_of_pow_char_pow_add_map_add_of_lt 2 hik fun a b ↦ Subtype.ext <| by
      have hab := hφE ((a : D) + (b : D)) ((Subfield.setCentralizer ({t} : Set D)).add_mem a.2 b.2)
      rw [map_add, hφE a a.2, hφE b b.2] at hab; simpa using hab.symm
  exact not_apply_sq_eq_pow_add_mul_of_finite_center ht0 ht_ord hik hφ_sq hφE

/-- **Characteristic-$2$ Frobenius-sum vanishing ($n = 2^i + 2^k$, $i < k$)**: on noncommutative $D$
of characteristic $2$, if $i < k$ and $f(x) = x^{2^i + 2^k} f(x^{-1})$ ($x \ne 0$), then $f = 0$. -/
theorem eq_zero_of_charP_two_of_two_pow_add_of_apply_eq_pow_mul_self_inv
    (hD : ¬ IsMulCommutative D) {i k : ℕ} (hik : i < k) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = x ^ (2 ^ i + 2 ^ k) * f x⁻¹) : f = 0 := by
  by_cases hfin : Finite (Subring.center D)
  · exact eq_zero_of_charP_two_of_two_pow_add_of_finite_center hD hik hf
  · have : Infinite (Subring.center D) := not_finite_iff_infinite.mp hfin
    exact eq_zero_of_charP_two_of_two_pow_add_of_infinite_center hD hik hf

/-- **Characteristic-$2$ single-map vanishing ($n \ne 2$)**: on noncommutative $D$ of characteristic
$2$, if $n \ne 2$ and $f(x) = x^n f(x^{-1})$ ($x \ne 0$), then $f = 0$. -/
theorem eq_zero_of_charP_two_of_apply_eq_pow_mul_self_inv (hD : ¬ IsMulCommutative D) {n : ℕ}
    (hn : n ≠ 2) {f : D →+ D} (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹) : f = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact eq_zero_of_apply_eq_self_inv hD fun x hx ↦ by simpa using hf x hx
  · rcases eq_two_pow_or_add_two_pow_or_exists_odd_ge_three (by omega : 1 ≤ n) with
      ⟨k, rfl⟩ | ⟨i, k, hik, rfl⟩ | ⟨i, r, q, hr, hq, hq_odd, rfl⟩
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact eq_zero_of_charP_two_of_apply_eq_mul_self_inv hD fun x hx ↦ by simpa using hf x hx
      · have hk2 : 2 ≤ k := by rcases eq_or_ne k 1 with rfl | hk1 <;> [exact absurd rfl hn; omega]
        exact eq_zero_of_charP_two_of_two_le_of_apply_eq_two_pow_mul_self_inv hD hk2 hf
    · exact eq_zero_of_charP_two_of_two_pow_add_of_apply_eq_pow_mul_self_inv hD hik hf
    · exact eq_zero_of_charP_two_of_odd_ge_three_of_apply_eq_pow_mul_self_inv hD hr hq hq_odd hf

/-- **Characteristic-$2$ single-map linear form**: on noncommutative $D$ of characteristic $2$,
every $f : D \to+ D$ satisfying $f(x) = x^n f(x^{-1})$ ($x \ne 0$) satisfies $f(x) = x f(1)$. -/
theorem apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_self_inv
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f : D →+ D} (hf : ∀ x : D, x ≠ 0 → f x = x ^ n * f x⁻¹)
    (x : D) : f x = x * f 1 := by
  rcases eq_or_ne n 2 with rfl | hn2
  · exact apply_eq_mul_apply_one_of_charP_two_of_apply_eq_sq_mul_self_inv hD hf x
  · rw [eq_zero_of_charP_two_of_apply_eq_pow_mul_self_inv hD hn2 hf]; simp

/-- **Characteristic-$2$ two-map equality**: on noncommutative $D$ of characteristic $2$, if
$f, g : D \to+ D$ satisfy $f(x) = x^n g(x^{-1})$ ($x \ne 0$), then $f = g$. -/
theorem eq_of_charP_two_of_apply_eq_pow_mul_inv (hD : ¬ IsMulCommutative D) {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : f = g := by
  have hsum_inv : ∀ x : D, x ≠ 0 → (f + g) x = x ^ n * (f + g) x⁻¹ :=
    fun _ hx ↦ add_apply_eq_pow_mul_inv hfg hx
  have hsum1 : (f + g) 1 = 0 := add_apply_one_eq_zero_of_charP_two hfg
  ext x
  have hx := apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_self_inv hD hsum_inv x
  rw [hsum1, mul_zero, AddMonoidHom.add_apply] at hx
  exact CharTwo.add_eq_zero.mp hx

/-- **Characteristic-$2$ two-map left vanishing ($n \ne 2$)**: on noncommutative $D$ of
characteristic $2$, if $n \ne 2$ and $f(x) = x^n g(x^{-1})$ ($x \ne 0$), then $f = 0$. -/
theorem eq_zero_of_charP_two_of_apply_eq_pow_mul_inv_left (hD : ¬ IsMulCommutative D) {n : ℕ}
    (hn : n ≠ 2) {f g : D →+ D} (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : f = 0 := by
  have heq := eq_of_charP_two_of_apply_eq_pow_mul_inv hD hfg; subst heq
  exact eq_zero_of_charP_two_of_apply_eq_pow_mul_self_inv hD hn hfg

/-- **Characteristic-$2$ two-map right vanishing ($n \ne 2$)**: on noncommutative $D$ of
characteristic $2$, if $n \ne 2$ and $f(x) = x^n g(x^{-1})$ ($x \ne 0$), then $g = 0$. -/
theorem eq_zero_of_charP_two_of_apply_eq_pow_mul_inv_right (hD : ¬ IsMulCommutative D) {n : ℕ}
    (hn : n ≠ 2) {f g : D →+ D} (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) : g = 0 :=
  (eq_of_charP_two_of_apply_eq_pow_mul_inv hD hfg).symm.trans
    (eq_zero_of_charP_two_of_apply_eq_pow_mul_inv_left hD hn hfg)

/-- **Characteristic-$2$ two-map left linear form**: on noncommutative $D$ of characteristic $2$, if
$f(x) = x^n g(x^{-1})$ ($x \ne 0$), then $f(x) = x f(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_inv_left
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) (x : D) : f x = x * f 1 := by
  have heq := eq_of_charP_two_of_apply_eq_pow_mul_inv hD hfg; subst heq
  exact apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_self_inv hD hfg x

/-- **Characteristic-$2$ two-map right linear form**: on noncommutative $D$ of characteristic $2$,
if $f(x) = x^n g(x^{-1})$ ($x \ne 0$), then $g(x) = x g(1)$ for all $x \in D$. -/
theorem apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_inv_right
    (hD : ¬ IsMulCommutative D) {n : ℕ} {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → f x = x ^ n * g x⁻¹) (x : D) : g x = x * g 1 := by
  have heq := eq_of_charP_two_of_apply_eq_pow_mul_inv hD hfg; subst heq
  exact apply_eq_mul_apply_one_of_charP_two_of_apply_eq_pow_mul_self_inv hD hfg x

end DivisionRing

end CharTwoPurePower

section CharTwoWitnesses

open scoped Polynomial

namespace DivisionRing

/-- On `CharTwoNoncommDivRing`, for $n \ne 2$, $f(x) = x^n g(x^{-1})$ ($x \ne 0$) forces $f = 0$. -/
theorem charTwoNoncommDivRing_eq_zero_of_apply_eq_pow_mul_inv_of_ne_two {n : ℕ} (hn : n ≠ 2)
    {f g : CharTwoNoncommDivRing →+ CharTwoNoncommDivRing}
    (hfg : ∀ x : CharTwoNoncommDivRing, x ≠ 0 → f x = x ^ n * g x⁻¹) : f = 0 :=
  eq_zero_of_charP_two_of_apply_eq_pow_mul_inv_left CharTwoNoncommDivRing.not_isMulCommutative
    hn hfg

/-- Right multiplication by `CharTwoNoncommDivRing.offDiag` is nonzero. -/
theorem charTwoNoncommDivRing_mulRight_offDiag_ne_zero :
    AddMonoidHom.mulRight CharTwoNoncommDivRing.offDiag ≠ 0 :=
  fun h ↦ CharTwoNoncommDivRing.offDiag_ne_zero (by simpa using DFunLike.congr_fun h 1)

/-- Right multiplication by `CharTwoNoncommDivRing.offDiag` is not `AddMonoidHom.id`. -/
theorem charTwoNoncommDivRing_mulRight_offDiag_ne_id :
    AddMonoidHom.mulRight CharTwoNoncommDivRing.offDiag ≠
      AddMonoidHom.id CharTwoNoncommDivRing :=
  fun h ↦ CharTwoNoncommDivRing.offDiag_ne_one (by simpa using DFunLike.congr_fun h 1)

/-- Right multiplication by `CharTwoNoncommDivRing.offDiag` satisfies $f(x) = x^2 f(x^{-1})$. -/
theorem charTwoNoncommDivRing_mulRight_offDiag_apply_eq_sq_mul_inv {x : CharTwoNoncommDivRing}
    (hx : x ≠ 0) :
    AddMonoidHom.mulRight CharTwoNoncommDivRing.offDiag x =
      x ^ 2 * AddMonoidHom.mulRight CharTwoNoncommDivRing.offDiag x⁻¹ :=
  mulRight_apply_eq_sq_mul_inv CharTwoNoncommDivRing.offDiag hx

/-- On $\mathbb{F}_2(X)$, `ratFuncDerivAddHom` satisfies $d(x) = x^2 d(x^{-1})$ ($x \ne 0$). -/
theorem ratFuncDerivAddHom_zmod_two_apply_eq_sq_mul_inv {x : RatFunc (ZMod 2)} (hx : x ≠ 0) :
    ratFuncDerivAddHom (ZMod 2) x = x ^ 2 * ratFuncDerivAddHom (ZMod 2) x⁻¹ :=
  CharTwo.add_eq_zero.mp (ratFuncDerivAddHom_add_sq_mul_inv (ZMod 2) hx)

/-- Formal differentiation on $\mathbb{F}_2(X)$ vanishes at $1$. -/
theorem ratFuncDerivAddHom_zmod_two_apply_one_eq_zero : ratFuncDerivAddHom (ZMod 2) 1 = 0 := by
  have hm := ratFuncDerivAddHom_mul (ZMod 2) 1 1
  rwa [one_mul, one_mul, mul_one, CharTwo.add_self_eq_zero] at hm

/-- Formal differentiation `DivisionRing.ratFuncDerivAddHom` on $\mathbb{F}_2(X)$ is nonzero. -/
theorem ratFuncDerivAddHom_zmod_two_ne_zero : ratFuncDerivAddHom (ZMod 2) ≠ 0 := by
  intro h
  have hX := DFunLike.congr_fun h RatFunc.X
  rw [ratFuncDerivAddHom_X, AddMonoidHom.zero_apply] at hX
  exact one_ne_zero hX

/-- The Frobenius-sum additive endomorphism $x \mapsto x + x^2$ on $\mathbb{F}_2(X)$. -/
noncomputable def ratFuncZModTwoFrobSumAddHom : RatFunc (ZMod 2) →+ RatFunc (ZMod 2) :=
  AddMonoidHom.id (RatFunc (ZMod 2)) + (frobenius (RatFunc (ZMod 2)) 2).toAddMonoidHom

/-- Definitional unfolding of `DivisionRing.ratFuncZModTwoFrobSumAddHom`. -/
lemma ratFuncZModTwoFrobSumAddHom_def :
    ratFuncZModTwoFrobSumAddHom =
      AddMonoidHom.id (RatFunc (ZMod 2)) + (frobenius (RatFunc (ZMod 2)) 2).toAddMonoidHom := rfl

/-- Evaluating `DivisionRing.ratFuncZModTwoFrobSumAddHom` at $x$ yields $x + x^2$. -/
@[simp, defeq, grind =] lemma ratFuncZModTwoFrobSumAddHom_apply (x : RatFunc (ZMod 2)) :
    ratFuncZModTwoFrobSumAddHom x = x + x ^ 2 := rfl

/-- `ratFuncZModTwoFrobSumAddHom` satisfies $f(x) = x^3 f(x^{-1})$ ($x \ne 0$). -/
theorem ratFuncZModTwoFrobSumAddHom_apply_eq_cube_mul_inv {x : RatFunc (ZMod 2)} (hx : x ≠ 0) :
    ratFuncZModTwoFrobSumAddHom x = x ^ 3 * ratFuncZModTwoFrobSumAddHom x⁻¹ := by
  simp only [ratFuncZModTwoFrobSumAddHom_apply, inv_pow, mul_add]
  have h1 : x ^ 3 * x⁻¹ = x ^ 2 := by
    rw [show x ^ 3 = x ^ 2 * x by ring, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  have h2 : x ^ 3 * (x ^ 2)⁻¹ = x := by
    rw [show x ^ 3 = x * x ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hx), mul_one]
  rw [h1, h2, add_comm]

/-- `DivisionRing.ratFuncZModTwoFrobSumAddHom` is nonzero on $\mathbb{F}_2(X)$. -/
theorem ratFuncZModTwoFrobSumAddHom_ne_zero : ratFuncZModTwoFrobSumAddHom ≠ 0 := by
  intro h
  have hX := DFunLike.congr_fun h (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Polynomial.X)
  rw [ratFuncZModTwoFrobSumAddHom_apply, AddMonoidHom.zero_apply, ← map_pow, ← map_add,
    ← map_zero (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)))] at hX
  have hc := congrArg (fun P : (ZMod 2)[X] ↦ P.coeff 2)
    (FaithfulSMul.algebraMap_injective (ZMod 2)[X] (RatFunc (ZMod 2)) hX)
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc; simp at hc

/-- The fourth-power Frobenius additive endomorphism $x \mapsto x^4$ on $\mathbb{F}_2(X)$. -/
noncomputable def ratFuncZModTwoPowFourAddHom : RatFunc (ZMod 2) →+ RatFunc (ZMod 2) :=
  ((frobenius (RatFunc (ZMod 2)) 2).comp (frobenius (RatFunc (ZMod 2)) 2)).toAddMonoidHom

/-- Definitional unfolding of `DivisionRing.ratFuncZModTwoPowFourAddHom`. -/
lemma ratFuncZModTwoPowFourAddHom_def :
    ratFuncZModTwoPowFourAddHom =
      ((frobenius (RatFunc (ZMod 2)) 2).comp (frobenius (RatFunc (ZMod 2)) 2)).toAddMonoidHom := rfl

/-- Evaluating `DivisionRing.ratFuncZModTwoPowFourAddHom` at $x$ yields $(x^2)^2$. -/
@[simp, defeq, grind =] lemma ratFuncZModTwoPowFourAddHom_apply (x : RatFunc (ZMod 2)) :
    ratFuncZModTwoPowFourAddHom x = (x ^ 2) ^ 2 := rfl

/-- `ratFuncZModTwoPowFourAddHom` and `id` satisfy $f(x) = x^5 g(x^{-1})$ on $\mathbb{F}_2(X)$. -/
theorem ratFuncZModTwoPowFourAddHom_apply_eq_pow_five_mul_inv {x : RatFunc (ZMod 2)} (hx : x ≠ 0) :
    ratFuncZModTwoPowFourAddHom x = x ^ 5 * AddMonoidHom.id (RatFunc (ZMod 2)) x⁻¹ := by
  simp only [ratFuncZModTwoPowFourAddHom_apply, AddMonoidHom.id_apply]
  rw [show x ^ 5 = (x ^ 2) ^ 2 * x by ring, mul_assoc, mul_inv_cancel₀ hx, mul_one]

/-- `ratFuncZModTwoPowFourAddHom` is distinct from `AddMonoidHom.id` on $\mathbb{F}_2(X)$. -/
theorem ratFuncZModTwoPowFourAddHom_ne_id :
    ratFuncZModTwoPowFourAddHom ≠ AddMonoidHom.id (RatFunc (ZMod 2)) := by
  intro h
  have hX := DFunLike.congr_fun h (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Polynomial.X)
  rw [ratFuncZModTwoPowFourAddHom_apply, AddMonoidHom.id_apply, ← map_pow, ← map_pow] at hX
  have hdeg := congrArg Polynomial.natDegree
    (FaithfulSMul.algebraMap_injective (ZMod 2)[X] (RatFunc (ZMod 2)) hX)
  simp at hdeg

/-- `CharTwoNoncommDivRing` admits a nonzero element $t$ with $t^k \ne 1$ for every $k \ge 1$. -/
theorem exists_ne_zero_forall_pow_ne_one_charTwoNoncommDivRing :
    ∃ t : CharTwoNoncommDivRing, t ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1 :=
  exists_ne_zero_forall_pow_ne_one_of_not_isMulCommutative
    CharTwoNoncommDivRing.not_isMulCommutative

/-- Every $x \in \mathrm{Q}_2$ commutes with a nonzero $t$ of infinite multiplicative order. -/
theorem exists_commute_forall_pow_ne_one_charTwoNoncommDivRing (x : CharTwoNoncommDivRing) :
    ∃ t : CharTwoNoncommDivRing, t ≠ 0 ∧ Commute x t ∧ ∀ k : ℕ, 1 ≤ k → t ^ k ≠ 1 :=
  exists_commute_forall_pow_ne_one_of_not_isMulCommutative
    CharTwoNoncommDivRing.not_isMulCommutative x

/-- Squaring $x \mapsto x^2$ is not additive on `CharTwoNoncommDivRing`. -/
theorem not_forall_add_sq_charTwoNoncommDivRing :
    ¬ ∀ x y : CharTwoNoncommDivRing, (x + y) ^ 2 = x ^ 2 + y ^ 2 :=
  mt (isMulCommutative_of_pow_map_add (by decide : 2 ≤ 2))
    CharTwoNoncommDivRing.not_isMulCommutative

/-- The map $x \mapsto x + x^2$ is not additive on `CharTwoNoncommDivRing`. -/
theorem not_forall_add_add_sq_charTwoNoncommDivRing :
    ¬ ∀ x y : CharTwoNoncommDivRing, (x + y) + (x + y) ^ 2 = x + x ^ 2 + (y + y ^ 2) := by
  intro hadd
  refine CharTwoNoncommDivRing.not_isMulCommutative
    (isMulCommutative_of_pow_char_pow_add_map_add_of_lt 2 (i := 0) (k := 1)
      (by decide : 0 < 1) fun x y ↦ ?_)
  simpa only [pow_zero, pow_one] using hadd x y

/-- On `CharTwoNoncommDivRing`, $z \mapsto z^2 + z^2$ vanishes identically and is additive. -/
theorem add_sq_self_map_add_charTwoNoncommDivRing (x y : CharTwoNoncommDivRing) :
    (x + y) ^ 2 + (x + y) ^ 2 = x ^ 2 + x ^ 2 + (y ^ 2 + y ^ 2) := by
  simp [CharTwo.add_self_eq_zero]

end DivisionRing

end CharTwoWitnesses
