module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import PaperLib.NumberTheory.DiophantineApproximation.PadicLogGlue
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Padics.PadicValRat

/-!
# Bugeaud–Laurent Explicit Bound for Two $p$-Adic Logarithms

This module establishes the Bugeaud–Laurent (1996) explicit upper bound for the $p$-adic valuation
of a difference of powers $\alpha_1^{b_1} - \alpha_2^{b_2}$ of two multiplicatively independent
rational $p$-adic units under standard Lean axioms, develops its parameter and multiplicative
independence API, derives consequences in the $2$-adic case for arbitrary odd rationals and
integers (removing the order-$1$ congruence restriction $\alpha_i \equiv 1 \pmod 4$ and handling
both $\alpha_1^{b_1} - \alpha_2^{b_2}$ and $\alpha_1^{b_1} + \alpha_2^{b_2}$), and provides
concrete base-case witnesses and hypothesis-sharpness counterexamples.

## Main declarations

- `Rat.IsMulIndepPair`, `Rat.isMulIndepPair_iff`, `Rat.isMulIndepPair_intCast_of_exists_prime_dvd`:
  multiplicative independence of two rational numbers $\alpha_1, \alpha_2 \in \mathbb{Q}$,
  symmetry, negation invariance, nonvanishing of $\alpha_1^{b_1} - \alpha_2^{b_2}$ and
  $\alpha_i^g - 1$, and prime-divisibility criterion for integers.
- `Rat.HasBugeaudLaurentOrder`, `Rat.hasBugeaudLaurentOrder_iff`,
  `Rat.HasBugeaudLaurentOrder.neg_sign_exists`: the Bugeaud–Laurent $p$-adic order condition
  ($v_p(\alpha_i^g - 1) \ge 1$ for $p \ge 3$ and $v_2(\alpha_i^g - 1) \ge 2$ for $p = 2$), together
  with $2$-adic sign selection at $g = 1$.
- `Real.bugeaudLaurentCoeffBound`, `Real.bugeaudLaurentLogBound`, `Real.bugeaudLaurentRHS`,
  `Rat.SatisfiesBugeaudLaurentBound`: the scaled exponent height $b'$, logarithmic factor,
  explicit Bugeaud–Laurent upper-bound magnitude, and valuation predicate together with positivity,
  vanishing, and $2$-adic lower-bound theorems.
- `Rat.bugeaudLaurent_padicLogarithms`: explicit upper bound on
  $v_p(\alpha_1^{b_1} - \alpha_2^{b_2})$ for multiplicatively independent rational $p$-adic units.
- `Rat.bugeaudLaurent_twoAdic_g_one`, `Int.bugeaudLaurent_twoAdic_g_one`,
  `Int.bugeaudLaurent_twoAdic_add_g_one`: $2$-adic consequences at $g = 1$ valid for all $2$-adic
  rational units and odd integers, for both differences and sums of powers.
- `Rat.satisfiesBugeaudLaurentBound_two_five_nine`,
  `Rat.satisfiesBugeaudLaurentBound_three_four_seven`,
  `Rat.exists_not_satisfiesBugeaudLaurentBound_of_nonunit`,
  `Rat.exists_not_satisfiesBugeaudLaurentBound_of_height_eq_one`,
  `Rat.exists_pow_sub_pow_eq_zero_of_not_isMulIndepPair`: concrete witnesses and
  hypothesis-sharpness counterexamples.
-/

public section

namespace Rat

/-! ### Multiplicative Independence and Order Condition over $\mathbb{Q}$ -/

/-- The logarithmic Weil height of an integer cast to `ℚ` equals $\log \lvert \alpha \rvert$. -/
theorem logHeight₁_intCast (α : ℤ) : Height.logHeight₁ (α : ℚ) = Real.log |(α : ℝ)| := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast,
      max_eq_left (Int.natAbs_pos.mpr hα), Nat.cast_natAbs, Int.cast_abs]

/-- Multiplicative independence of a pair of rational numbers $(\alpha_1, \alpha_2)$: both
$\alpha_1 \ne 0$ and $\alpha_2 \ne 0$, and for all integer exponents $k_1, k_2 \in \mathbb{Z}$,
$\alpha_1^{k_1} \alpha_2^{k_2} = 1$ implies $k_1 = 0 \wedge k_2 = 0$. -/
def IsMulIndepPair (α₁ α₂ : ℚ) : Prop :=
  α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0

/-- Unfolding characterization of `Rat.IsMulIndepPair`. -/
theorem isMulIndepPair_iff {α₁ α₂ : ℚ} :
    IsMulIndepPair α₁ α₂ ↔
      α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ ∀ k₁ k₂ : ℤ, α₁ ^ k₁ * α₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 :=
  Iff.rfl

/-- Symmetry of multiplicative independence of rational pairs. -/
theorem IsMulIndepPair.symm {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂) :
    IsMulIndepPair α₂ α₁ := by
  rw [isMulIndepPair_iff] at h ⊢
  exact ⟨h.2.1, h.1, fun k₁ k₂ hmul ↦ (h.2.2 k₂ k₁ (by rwa [mul_comm] at hmul)).symm⟩

/-- Multiplicative independence of rational pairs is symmetric in its two arguments. -/
theorem isMulIndepPair_comm {α₁ α₂ : ℚ} :
    IsMulIndepPair α₁ α₂ ↔ IsMulIndepPair α₂ α₁ :=
  ⟨IsMulIndepPair.symm, IsMulIndepPair.symm⟩

/-- The first component of a multiplicatively independent rational pair is nonzero. -/
theorem IsMulIndepPair.ne_zero_left {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂) : α₁ ≠ 0 :=
  h.1

/-- The second component of a multiplicatively independent rational pair is nonzero. -/
theorem IsMulIndepPair.ne_zero_right {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂) : α₂ ≠ 0 :=
  h.2.1

/-- The first component of a multiplicatively independent rational pair is never `1`. -/
theorem IsMulIndepPair.ne_one_left {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂) : α₁ ≠ 1 :=
  fun h1 ↦ absurd (h.2.2 1 0 (by simp [h1])).1 one_ne_zero

/-- The second component of a multiplicatively independent rational pair is never `1`. -/
theorem IsMulIndepPair.ne_one_right {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂) : α₂ ≠ 1 :=
  h.symm.ne_one_left

/-- The first component of a multiplicatively independent rational pair is never `-1`. -/
theorem IsMulIndepPair.ne_neg_one_left {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂) : α₁ ≠ -1 :=
  fun h1 ↦ absurd (h.2.2 2 0 (by simp [h1])).1 (by norm_num)

/-- The second component of a multiplicatively independent rational pair is never `-1`. -/
theorem IsMulIndepPair.ne_neg_one_right {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂) : α₂ ≠ -1 :=
  h.symm.ne_neg_one_left

private theorem isMulIndepPair_neg_left {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂) :
    IsMulIndepPair (-α₁) α₂ := by
  refine ⟨neg_ne_zero.mpr h.1, h.2.1, fun k₁ k₂ hmul ↦ ?_⟩
  have hsq : ((-α₁) ^ k₁ * α₂ ^ k₂) ^ (2 : ℤ) = 1 := by rw [hmul, one_zpow]
  have hneg_sq : (-α₁) ^ (2 : ℤ) = α₁ ^ (2 : ℤ) := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, zpow_natCast, neg_sq]
  have hpow1 : ((-α₁) ^ k₁) ^ (2 : ℤ) = α₁ ^ (2 * k₁) := by
    rw [← zpow_mul, mul_comm k₁ 2, zpow_mul, hneg_sq, ← zpow_mul]
  have hpow2 : (α₂ ^ k₂) ^ (2 : ℤ) = α₂ ^ (2 * k₂) := by rw [← zpow_mul, mul_comm k₂ 2]
  rw [mul_zpow, hpow1, hpow2] at hsq
  obtain ⟨hk₁, hk₂⟩ := h.2.2 (2 * k₁) (2 * k₂) hsq
  exact ⟨by omega, by omega⟩

/-- Negating the left argument preserves `Rat.IsMulIndepPair`. -/
@[simp]
theorem isMulIndepPair_neg_left_iff (α₁ α₂ : ℚ) :
    IsMulIndepPair (-α₁) α₂ ↔ IsMulIndepPair α₁ α₂ :=
  ⟨fun h ↦ neg_neg α₁ ▸ isMulIndepPair_neg_left h, isMulIndepPair_neg_left⟩

/-- Negating the right argument preserves `Rat.IsMulIndepPair`. -/
@[simp]
theorem isMulIndepPair_neg_right_iff (α₁ α₂ : ℚ) :
    IsMulIndepPair α₁ (-α₂) ↔ IsMulIndepPair α₁ α₂ := by
  rw [isMulIndepPair_comm, isMulIndepPair_neg_left_iff, isMulIndepPair_comm]

/-- For a multiplicatively independent rational pair $(\alpha_1, \alpha_2)$ and positive
exponents $b_1, b_2 \ge 1$, the difference $\alpha_1^{b_1} - \alpha_2^{b_2}$ is nonzero. -/
theorem IsMulIndepPair.pow_sub_pow_ne_zero {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂)
    {b₁ : ℕ} (hb₁ : 1 ≤ b₁) (b₂ : ℕ) :
    α₁ ^ b₁ - α₂ ^ b₂ ≠ 0 := by
  intro heq
  have h1 : α₁ ^ (b₁ : ℤ) * α₂ ^ (-(b₂ : ℤ)) = 1 := by
    rw [zpow_natCast, zpow_neg, zpow_natCast, sub_eq_zero.mp heq,
      mul_inv_cancel₀ (pow_ne_zero b₂ h.ne_zero_right)]
  have hk := (h.2.2 (b₁ : ℤ) (-(b₂ : ℤ)) h1).1
  omega

/-- For a multiplicatively independent rational pair $(\alpha_1, \alpha_2)$ and $g \ge 1$,
$\alpha_1^g - 1 \ne 0$. -/
theorem IsMulIndepPair.pow_sub_one_ne_zero {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂)
    {g : ℕ} (hg : 1 ≤ g) :
    α₁ ^ g - 1 ≠ 0 := by
  intro heq
  have h1 : α₁ ^ (g : ℤ) * α₂ ^ (0 : ℤ) = 1 := by
    rw [zpow_natCast, zpow_zero, mul_one, sub_eq_zero.mp heq]
  have hk := (h.2.2 (g : ℤ) 0 h1).1
  omega

/-- For a multiplicatively independent rational pair $(\alpha_1, \alpha_2)$ and $g \ge 1$,
$\alpha_2^g - 1 \ne 0$. -/
theorem IsMulIndepPair.pow_sub_one_ne_zero_right {α₁ α₂ : ℚ} (h : IsMulIndepPair α₁ α₂)
    {g : ℕ} (hg : 1 ≤ g) :
    α₂ ^ g - 1 ≠ 0 :=
  h.symm.pow_sub_one_ne_zero hg

private theorem zpow_intCast_eq_one_iff {x : ℤ} (hx0 : x ≠ 0) (hx1 : |x| ≠ 1) {k : ℤ}
    (hk : (x : ℚ) ^ k = 1) : k = 0 := by
  have hx_abs : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  have hx2 : 2 ≤ x.natAbs := by omega
  have hnat_pow : (x : ℚ) ^ k.natAbs = 1 := by
    rcases le_or_gt 0 k with hk_nn | hk_neg
    · have hk_eq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk_nn
      rw [← zpow_natCast, hk_eq, hk]
    · have hk_eq : -(k.natAbs : ℤ) = k := by linarith [Int.ofNat_natAbs_of_nonpos hk_neg.le]
      have hinv : ((x : ℚ) ^ k.natAbs)⁻¹ = 1 := by
        rw [← zpow_natCast, ← zpow_neg, hk_eq, hk]
      exact inv_eq_one.mp hinv
  have hz : x ^ k.natAbs = 1 := by exact_mod_cast hnat_pow
  have hna : x.natAbs ^ k.natAbs = 1 := by
    simpa [Int.natAbs_pow] using congrArg Int.natAbs hz
  by_contra hk0
  have hkn : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
  have h2le : 2 ≤ x.natAbs ^ k.natAbs := le_trans hx2 (Nat.le_self_pow hkn x.natAbs)
  omega

/-- Prime-divisibility criterion for multiplicative independence of integers: if
$a, b \in \mathbb{Z}$ are nonzero with $\lvert a \rvert \ne 1$ and $\lvert b \rvert \ne 1$, and
there exists a prime $p$ dividing exactly one of $\lvert a \rvert$ and $\lvert b \rvert$, then
`(a : ℚ)` and `(b : ℚ)` are multiplicatively independent. -/
theorem isMulIndepPair_intCast_of_exists_prime_dvd {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : |a| ≠ 1) (hb1 : |b| ≠ 1)
    (hp : ∃ p : ℕ, p.Prime ∧
      ((p ∣ a.natAbs ∧ ¬ p ∣ b.natAbs) ∨ (p ∣ b.natAbs ∧ ¬ p ∣ a.natAbs))) :
    IsMulIndepPair (a : ℚ) (b : ℚ) := by
  refine ⟨Int.cast_ne_zero.mpr ha, Int.cast_ne_zero.mpr hb, fun k₁ k₂ hmul ↦ ?_⟩
  obtain ⟨p, hp_prime, hcases⟩ := hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hval := congrArg (padicValRat p) hmul
  rw [padicValRat.mul (zpow_ne_zero k₁ haQ) (zpow_ne_zero k₂ hbQ),
    padicValRat.zpow, padicValRat.zpow, padicValRat.one,
    padicValRat.of_int, padicValRat.of_int] at hval
  rcases hcases with ⟨hpa, hnpb⟩ | ⟨hpb, hnpa⟩
  · have hvb : padicValInt p b = 0 :=
      padicValInt.eq_zero_of_not_dvd (fun hd ↦ hnpb (Int.natCast_dvd.mp hd))
    have hva_pos : 1 ≤ padicValInt p a := by
      rw [padicValInt]
      exact one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr ha) hpa
    have hk₁ : k₁ = 0 := by
      rw [hvb, Nat.cast_zero, mul_zero, add_zero] at hval
      exact (mul_eq_zero.mp hval).resolve_right (by omega)
    subst hk₁
    rw [zpow_zero, one_mul] at hmul
    exact ⟨rfl, zpow_intCast_eq_one_iff hb hb1 hmul⟩
  · have hva : padicValInt p a = 0 :=
      padicValInt.eq_zero_of_not_dvd (fun hd ↦ hnpa (Int.natCast_dvd.mp hd))
    have hvb_pos : 1 ≤ padicValInt p b := by
      rw [padicValInt]
      exact one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hb) hpb
    have hk₂ : k₂ = 0 := by
      rw [hva, Nat.cast_zero, mul_zero, zero_add] at hval
      exact (mul_eq_zero.mp hval).resolve_right (by omega)
    subst hk₂
    rw [zpow_zero, mul_one] at hmul
    exact ⟨zpow_intCast_eq_one_iff ha ha1 hmul, rfl⟩

/-- The Bugeaud–Laurent order condition on `(p, g, α₁, α₂)`: $g \ge 1$, $v_p(\alpha_i^g - 1) \ge 1$
for $p \ge 3$, and $v_2(\alpha_i^g - 1) \ge 2$ when $p = 2$. -/
def HasBugeaudLaurentOrder (p g : ℕ) (α₁ α₂ : ℚ) : Prop :=
  1 ≤ g ∧
    (3 ≤ p → 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1)) ∧
    (p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1))

/-- Unfolding characterization of `Rat.HasBugeaudLaurentOrder`. -/
@[simp]
theorem hasBugeaudLaurentOrder_iff (p g : ℕ) (α₁ α₂ : ℚ) :
    HasBugeaudLaurentOrder p g α₁ α₂ ↔
      1 ≤ g ∧
        (3 ≤ p → 1 ≤ padicValRat p (α₁ ^ g - 1) ∧ 1 ≤ padicValRat p (α₂ ^ g - 1)) ∧
        (p = 2 → 2 ≤ padicValRat 2 (α₁ ^ g - 1) ∧ 2 ≤ padicValRat 2 (α₂ ^ g - 1)) :=
  Iff.rfl

/-- Symmetry of `Rat.HasBugeaudLaurentOrder` in the rational bases `α₁, α₂`. -/
theorem HasBugeaudLaurentOrder.symm {p g : ℕ} {α₁ α₂ : ℚ}
    (h : HasBugeaudLaurentOrder p g α₁ α₂) :
    HasBugeaudLaurentOrder p g α₂ α₁ :=
  ⟨h.1, fun hp ↦ (h.2.1 hp).symm, fun hp ↦ (h.2.2 hp).symm⟩

private theorem exists_sign_two_le_padicValRat_two_sub_one {α : ℚ}
    (hα : α ≠ 0) (hα1 : α ≠ 1) (hα_neg1 : α ≠ -1) (hv : padicValRat 2 α = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 2 ≤ padicValRat 2 ((ε : ℚ) * α - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hndvd_num, hndvd_den⟩ := (padicValRat.eq_zero_iff hα).mp hv
  have hnum_odd : ¬ (2 : ℤ) ∣ α.num := by rwa [← Int.natCast_dvd] at hndvd_num
  have hden_odd : ¬ (2 : ℤ) ∣ (α.den : ℤ) := by exact_mod_cast hndvd_den
  let ε : ℤ := if α.num % 4 = (α.den : ℤ) % 4 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdvd4 : ((2 : ℤ) ^ 2) ∣ (ε * α.num - (α.den : ℤ)) := by
    dsimp only [ε]
    split_ifs with hmod
    · change (4 : ℤ) ∣ 1 * α.num - (α.den : ℤ)
      omega
    · change (4 : ℤ) ∣ (-1) * α.num - (α.den : ℤ)
      omega
  have hdiff_ne : (ε : ℚ) * α - 1 ≠ 0 := by
    intro h0
    rcases hε with h1 | h1
    · rw [h1, Int.cast_one, one_mul] at h0
      exact hα1 (sub_eq_zero.mp h0)
    · rw [h1, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h0
      exact hα_neg1 (by linarith)
  have hdenQ : (α.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.den_nz
  have heq_div : (ε : ℚ) * α - 1 = ((ε * α.num - (α.den : ℤ) : ℤ) : ℚ) / (α.den : ℚ) := by
    nth_rw 1 [← Rat.num_div_den α]
    field_simp [hdenQ]
    push_cast
    ring
  have hnumZ_ne : ε * α.num - (α.den : ℤ) ≠ 0 := by
    intro h0
    apply hdiff_ne
    rw [heq_div, h0, Int.cast_zero, zero_div]
  have hnum_val : 2 ≤ padicValInt 2 (ε * α.num - (α.den : ℤ)) :=
    ((padicValInt_dvd_iff 2 _).mp hdvd4).resolve_left hnumZ_ne
  have hden_val : multiplicity 2 α.den = 0 := multiplicity_eq_zero_of_not_dvd hndvd_den
  refine ⟨ε, hε, ?_⟩
  rw [heq_div, padicValRat.div (Int.cast_ne_zero.mpr hnumZ_ne) hdenQ,
    padicValRat.of_int, padicValRat.of_nat, hden_val, Nat.cast_zero, sub_zero]
  exact_mod_cast hnum_val

/-- Every pair of rational $2$-adic units $\alpha_1, \alpha_2 \in \mathbb{Q} \setminus \{0, \pm 1\}$
admits signs $\varepsilon_1, \varepsilon_2 \in \{1, -1\}$ such that
$(\varepsilon_1 \alpha_1, \varepsilon_2 \alpha_2)$ satisfies `Rat.HasBugeaudLaurentOrder 2 1`. -/
theorem HasBugeaudLaurentOrder.neg_sign_exists {α₁ α₂ : ℚ}
    (h₁ : α₁ ≠ 0) (h₁_one : α₁ ≠ 1) (h₁_neg : α₁ ≠ -1) (hv₁ : padicValRat 2 α₁ = 0)
    (h₂ : α₂ ≠ 0) (h₂_one : α₂ ≠ 1) (h₂_neg : α₂ ≠ -1) (hv₂ : padicValRat 2 α₂ = 0) :
    ∃ ε₁ ε₂ : ℤ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      HasBugeaudLaurentOrder 2 1 ((ε₁ : ℚ) * α₁) ((ε₂ : ℚ) * α₂) := by
  obtain ⟨ε₁, hε₁, hv_u₁⟩ := exists_sign_two_le_padicValRat_two_sub_one h₁ h₁_one h₁_neg hv₁
  obtain ⟨ε₂, hε₂, hv_u₂⟩ := exists_sign_two_le_padicValRat_two_sub_one h₂ h₂_one h₂_neg hv₂
  refine ⟨ε₁, ε₂, hε₁, hε₂, le_rfl, fun h3 ↦ by omega, fun _ ↦ ?_⟩
  simpa only [pow_one] using And.intro hv_u₁ hv_u₂

end Rat

namespace Real

/-! ### Bugeaud–Laurent Parameters and Upper-Bound Magnitude -/

/-- Scaled exponent height $b' = \frac{b_1}{\log A_2} + \frac{b_2}{\log A_1}$ in the
Bugeaud–Laurent two $p$-adic logarithms theorem over $\mathbb{Q}$. -/
noncomputable def bugeaudLaurentCoeffBound (b₁ b₂ : ℕ) (A₁ A₂ : ℝ) : ℝ :=
  (b₁ : ℝ) / Real.log A₂ + (b₂ : ℝ) / Real.log A₁

/-- Defining formula for `Real.bugeaudLaurentCoeffBound`. -/
theorem bugeaudLaurentCoeffBound_def (b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    bugeaudLaurentCoeffBound b₁ b₂ A₁ A₂ =
      (b₁ : ℝ) / Real.log A₂ + (b₂ : ℝ) / Real.log A₁ :=
  (rfl)

/-- For zero exponents $b_1 = b_2 = 0$, `Real.bugeaudLaurentCoeffBound` vanishes. -/
@[simp]
theorem bugeaudLaurentCoeffBound_zero_zero (A₁ A₂ : ℝ) :
    bugeaudLaurentCoeffBound 0 0 A₁ A₂ = 0 := by
  simp [bugeaudLaurentCoeffBound_def]

/-- Nonnegativity of `Real.bugeaudLaurentCoeffBound` whenever $1 \le A_1$ and $1 \le A_2$. -/
theorem bugeaudLaurentCoeffBound_nonneg (b₁ b₂ : ℕ) {A₁ A₂ : ℝ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) :
    0 ≤ bugeaudLaurentCoeffBound b₁ b₂ A₁ A₂ := by
  rw [bugeaudLaurentCoeffBound_def]
  have hlog₁ : 0 ≤ Real.log A₁ := Real.log_nonneg hA₁
  have hlog₂ : 0 ≤ Real.log A₂ := Real.log_nonneg hA₂
  positivity

/-- Strict positivity of `Real.bugeaudLaurentCoeffBound` when $1 < A_1$, $1 < A_2$, and
$1 \le b_1 \lor 1 \le b_2$. -/
theorem bugeaudLaurentCoeffBound_pos {b₁ b₂ : ℕ} (hb : 1 ≤ b₁ ∨ 1 ≤ b₂)
    {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 < A₂) :
    0 < bugeaudLaurentCoeffBound b₁ b₂ A₁ A₂ := by
  rw [bugeaudLaurentCoeffBound_def]
  have hlog₁ : 0 < Real.log A₁ := Real.log_pos hA₁
  have hlog₂ : 0 < Real.log A₂ := Real.log_pos hA₂
  rcases hb with hb₁ | hb₂
  · have hb₁R : (0 : ℝ) < b₁ := Nat.cast_pos.mpr hb₁
    exact add_pos_of_pos_of_nonneg (div_pos hb₁R hlog₂) (div_nonneg (Nat.cast_nonneg _) hlog₁.le)
  · have hb₂R : (0 : ℝ) < b₂ := Nat.cast_pos.mpr hb₂
    exact add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hlog₂.le) (div_pos hb₂R hlog₁)

/-- Logarithmic factor $B' = \max\{\log b' + \log \log p + 0.4, 10, 10 \log p\}$ in the
Bugeaud–Laurent two $p$-adic logarithms theorem over $\mathbb{Q}$. -/
noncomputable def bugeaudLaurentLogBound (p b₁ b₂ : ℕ) (A₁ A₂ : ℝ) : ℝ :=
  max (Real.log (bugeaudLaurentCoeffBound b₁ b₂ A₁ A₂) + Real.log (Real.log p) + 0.4)
    (max 10 (10 * Real.log p))

/-- Defining formula for `Real.bugeaudLaurentLogBound`. -/
theorem bugeaudLaurentLogBound_def (p b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    bugeaudLaurentLogBound p b₁ b₂ A₁ A₂ =
      max (Real.log (bugeaudLaurentCoeffBound b₁ b₂ A₁ A₂) + Real.log (Real.log p) + 0.4)
        (max 10 (10 * Real.log p)) :=
  (rfl)

/-- `Real.bugeaudLaurentLogBound` is always at least `10`. -/
theorem ten_le_bugeaudLaurentLogBound (p b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    10 ≤ bugeaudLaurentLogBound p b₁ b₂ A₁ A₂ :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- `Real.bugeaudLaurentLogBound` is always at least `10 * Real.log p`. -/
theorem ten_mul_log_le_bugeaudLaurentLogBound (p b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    10 * Real.log p ≤ bugeaudLaurentLogBound p b₁ b₂ A₁ A₂ :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Strict positivity of `Real.bugeaudLaurentLogBound` for all parameters. -/
theorem bugeaudLaurentLogBound_pos (p b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    0 < bugeaudLaurentLogBound p b₁ b₂ A₁ A₂ :=
  lt_of_lt_of_le (by norm_num) (ten_le_bugeaudLaurentLogBound p b₁ b₂ A₁ A₂)

/-- Explicit upper-bound magnitude
$B_{\mathrm{BL}}(p, g, A_1, A_2, b_1, b_2) =
\frac{24 p g}{(p - 1)(\log p)^4} B'^2 \log A_1 \log A_2$
in the Bugeaud–Laurent two $p$-adic logarithms theorem over $\mathbb{Q}$. -/
noncomputable def bugeaudLaurentRHS (p g : ℕ) (A₁ A₂ : ℝ) (b₁ b₂ : ℕ) : ℝ :=
  24 * (p : ℝ) * (g : ℝ) / (((p : ℝ) - 1) * (Real.log p) ^ 4) *
    (bugeaudLaurentLogBound p b₁ b₂ A₁ A₂) ^ 2 * Real.log A₁ * Real.log A₂

/-- Defining formula for `Real.bugeaudLaurentRHS`. -/
theorem bugeaudLaurentRHS_def (p g : ℕ) (A₁ A₂ : ℝ) (b₁ b₂ : ℕ) :
    bugeaudLaurentRHS p g A₁ A₂ b₁ b₂ =
      24 * (p : ℝ) * (g : ℝ) / (((p : ℝ) - 1) * (Real.log p) ^ 4) *
        (bugeaudLaurentLogBound p b₁ b₂ A₁ A₂) ^ 2 * Real.log A₁ * Real.log A₂ :=
  (rfl)

/-- At $p = 0$, `Real.bugeaudLaurentRHS 0 g A₁ A₂ b₁ b₂` vanishes. -/
@[simp]
theorem bugeaudLaurentRHS_zero_left (g : ℕ) (A₁ A₂ : ℝ) (b₁ b₂ : ℕ) :
    bugeaudLaurentRHS 0 g A₁ A₂ b₁ b₂ = 0 := by
  simp [bugeaudLaurentRHS_def]

/-- At $g = 0$, `Real.bugeaudLaurentRHS p 0 A₁ A₂ b₁ b₂` vanishes. -/
@[simp]
theorem bugeaudLaurentRHS_zero_degree (p : ℕ) (A₁ A₂ : ℝ) (b₁ b₂ : ℕ) :
    bugeaudLaurentRHS p 0 A₁ A₂ b₁ b₂ = 0 := by
  simp [bugeaudLaurentRHS_def]

/-- At $p = 1$, `Real.bugeaudLaurentRHS 1 g A₁ A₂ b₁ b₂` vanishes. -/
@[simp]
theorem bugeaudLaurentRHS_one_prime (g : ℕ) (A₁ A₂ : ℝ) (b₁ b₂ : ℕ) :
    bugeaudLaurentRHS 1 g A₁ A₂ b₁ b₂ = 0 := by
  simp [bugeaudLaurentRHS_def]

/-- When $A_1 = 1$, `Real.bugeaudLaurentRHS` vanishes. -/
@[simp]
theorem bugeaudLaurentRHS_one_left (p g : ℕ) (A₂ : ℝ) (b₁ b₂ : ℕ) :
    bugeaudLaurentRHS p g 1 A₂ b₁ b₂ = 0 := by
  simp [bugeaudLaurentRHS_def]

/-- When $A_2 = 1$, `Real.bugeaudLaurentRHS` vanishes. -/
@[simp]
theorem bugeaudLaurentRHS_one_right (p g : ℕ) (A₁ : ℝ) (b₁ b₂ : ℕ) :
    bugeaudLaurentRHS p g A₁ 1 b₁ b₂ = 0 := by
  simp [bugeaudLaurentRHS_def]

/-- Strict positivity of `Real.bugeaudLaurentRHS` for $p \ge 2$, $g \ge 1$, $A_1 > 1$, and
$A_2 > 1$. -/
theorem bugeaudLaurentRHS_pos {p g : ℕ} (hp : 2 ≤ p) (hg : 1 ≤ g)
    {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 < A₂) (b₁ b₂ : ℕ) :
    0 < bugeaudLaurentRHS p g A₁ A₂ b₁ b₂ := by
  rw [bugeaudLaurentRHS_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hlog₁_pos : 0 < Real.log A₁ := Real.log_pos hA₁
  have hlog₂_pos : 0 < Real.log A₂ := Real.log_pos hA₂
  have hB_pos : 0 < bugeaudLaurentLogBound p b₁ b₂ A₁ A₂ := bugeaudLaurentLogBound_pos p b₁ b₂ A₁ A₂
  positivity

/-- Nonnegativity of `Real.bugeaudLaurentRHS` whenever $1 \le A_1$ and $1 \le A_2$. -/
theorem bugeaudLaurentRHS_nonneg (p g : ℕ) {A₁ A₂ : ℝ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (b₁ b₂ : ℕ) :
    0 ≤ bugeaudLaurentRHS p g A₁ A₂ b₁ b₂ := by
  rcases lt_or_ge p 2 with hp | hp
  · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · simp
    · simp
  · rw [bugeaudLaurentRHS_def]
    have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlog₁_nn : 0 ≤ Real.log A₁ := Real.log_nonneg hA₁
    have hlog₂_nn : 0 ≤ Real.log A₂ := Real.log_nonneg hA₂
    positivity

/-- Clean $2$-adic lower bound $4800 / (\log 2)^2 \le B_{\mathrm{BL}}(2, 1, A_1, A_2, b_1, b_2)$
whenever $\log 2 \le \log A_1$ and $\log 2 \le \log A_2$. -/
theorem four_eight_zero_zero_div_sq_log_two_le_bugeaudLaurentRHS
    {A₁ A₂ : ℝ} (hA₁ : Real.log 2 ≤ Real.log A₁) (hA₂ : Real.log 2 ≤ Real.log A₂) (b₁ b₂ : ℕ) :
    4800 / (Real.log 2) ^ 2 ≤ bugeaudLaurentRHS 2 1 A₁ A₂ b₁ b₂ := by
  rw [bugeaudLaurentRHS_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 10 ≤ bugeaudLaurentLogBound 2 b₁ b₂ A₁ A₂ :=
    ten_le_bugeaudLaurentLogBound 2 b₁ b₂ A₁ A₂
  have hB_sq : (100 : ℝ) ≤ (bugeaudLaurentLogBound 2 b₁ b₂ A₁ A₂) ^ 2 := by nlinarith
  have hpref_pos :
      0 < 24 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) / (Real.log 2) ^ 4 := by
    positivity
  have hA₁_pos : 0 < Real.log A₁ := hlog2.trans_le hA₁
  have hA₂_pos : 0 < Real.log A₂ := hlog2.trans_le hA₂
  have h1 :
      24 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((((2 : ℕ) : ℝ) - 1) * (Real.log 2) ^ 4) * 100 *
          Real.log 2 * Real.log 2 ≤
        24 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((((2 : ℕ) : ℝ) - 1) * (Real.log 2) ^ 4) *
          (bugeaudLaurentLogBound 2 b₁ b₂ A₁ A₂) ^ 2 * Real.log A₁ * Real.log A₂ := by
    gcongr
  have h2 :
      24 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((((2 : ℕ) : ℝ) - 1) * (Real.log 2) ^ 4) * 100 *
          Real.log 2 * Real.log 2 =
        4800 / (Real.log 2) ^ 2 := by
    norm_num
    field_simp [hlog2.ne']
    ring
  linarith

/-- Since $0 < \log 2 < 1$, we always have $1 < 4800 / (\log 2)^2$. -/
theorem one_lt_four_eight_zero_zero_div_sq_log_two :
    (1 : ℝ) < 4800 / (Real.log 2) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [lt_div_iff₀ (sq_pos_of_pos hlog2_pos)]
  nlinarith

end Real

namespace Rat

/-! ### Predicate, Main Explicit Theorem, and $2$-Adic Corollaries -/

/-- Single-tuple Bugeaud–Laurent $p$-adic valuation bound predicate:
$v_p(\alpha_1^{b_1} - \alpha_2^{b_2}) \le B_{\mathrm{BL}}(p, g, A_1, A_2, b_1, b_2)$. -/
def SatisfiesBugeaudLaurentBound (p g : ℕ) (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ) : Prop :=
  (padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS p g A₁ A₂ b₁ b₂

/-- Unfolding characterization of `Rat.SatisfiesBugeaudLaurentBound`. -/
@[simp]
theorem satisfiesBugeaudLaurentBound_iff (p g : ℕ) (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ) :
    SatisfiesBugeaudLaurentBound p g α₁ α₂ b₁ b₂ A₁ A₂ ↔
      (padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS p g A₁ A₂ b₁ b₂ :=
  Iff.rfl

/-- **Bugeaud–Laurent explicit upper bound for two $p$-adic logarithms** over $\mathbb{Q}$:
for any rational prime $p$, positive integer $g \ge 1$, multiplicatively independent rational
$p$-adic units $\alpha_1, \alpha_2 \in \mathbb{Q}^\times$ ($v_p(\alpha_1) = v_p(\alpha_2) = 0$)
satisfying $v_p(\alpha_i^g - 1) \ge 1$ ($p \ge 3$) or $v_2(\alpha_i^g - 1) \ge 2$ ($p = 2$),
positive exponents $b_1, b_2 \ge 1$, and real numbers $A_1, A_2 > 1$ with
$\log A_i \ge \max\{h(\alpha_i), \log p\}$,
\[
  v_p(\alpha_1^{b_1} - \alpha_2^{b_2}) \le
    \frac{24\, p\, g}{(p - 1)(\log p)^4}\, B'^2 \log A_1 \log A_2,
\]
where $B' = \max\{\log(b_1 / \log A_2 + b_2 / \log A_1) + \log \log p + 0.4, 10, 10 \log p\}$.

Reference: Y. Bugeaud and M. Laurent (1996), *Minorations effectives de la distance $p$-adique
entre puissances des nombres algébriques*, J. Number Theory 61, 311–342. -/
theorem bugeaudLaurent_padicLogarithms
    {p g : ℕ} (hp : p.Prime) (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (hv₁ : padicValRat p α₁ = 0) (hv₂ : padicValRat p α₂ = 0)
    (hindep : Rat.IsMulIndepPair α₁ α₂)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hg : Rat.HasBugeaudLaurentOrder p g α₁ α₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂) :
    (padicValRat p (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS p g A₁ A₂ b₁ b₂ :=
  NumberTheory.DiophantineApproximation.PadicLogGlue.padicValRat_pow_sub_pow_le_explicit
    hp hg.1 hb₁ hb₂ hv₁ hv₂ hindep hg.2.1 hg.2.2 hA₁_gt hA₂_gt hA₁ hA₂

private theorem zero_le_padicValRat_sum {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ padicValRat p (f i))
    (hsum : ∑ i ∈ s, f i ≠ 0) :
    0 ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hsum
  | @insert a s has ih =>
    rw [Finset.sum_insert has] at hsum ⊢
    by_cases ha0 : f a = 0
    · rw [ha0, zero_add] at hsum ⊢
      exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hsum
    · by_cases hs0 : ∑ i ∈ s, f i = 0
      · rw [hs0, add_zero]
        exact hf a (Finset.mem_insert_self a s)
      · have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hs0
        have ha' := hf a (Finset.mem_insert_self a s)
        exact (le_min ha' ih').trans (padicValRat.min_le_padicValRat_add hsum)

private theorem two_le_padicValRat_two_pow_sub_one {u : ℚ} (hu_val : padicValRat 2 u = 0)
    (hu_ord : 2 ≤ padicValRat 2 (u - 1)) {b : ℕ} (hpow_ne : u ^ b - 1 ≠ 0) :
    2 ≤ padicValRat 2 (u ^ b - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : u ^ b - 1 = (∑ i ∈ Finset.range b, u ^ i) * (u - 1) := (geom_sum_mul u b).symm
  rw [hfac] at hpow_ne ⊢
  obtain ⟨hsum_ne, hu1_ne⟩ := mul_ne_zero_iff.mp hpow_ne
  rw [padicValRat.mul hsum_ne hu1_ne]
  have hsum_nn : 0 ≤ padicValRat 2 (∑ i ∈ Finset.range b, u ^ i) := by
    refine zero_le_padicValRat_sum (Finset.range b) (fun i ↦ u ^ i) (fun i _ ↦ ?_) hsum_ne
    rw [padicValRat.pow, hu_val, mul_zero]
  linarith

private theorem neg_one_pow_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℚ) ^ n = 1 ∨ (-1 : ℚ) ^ n = -1 := by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

/-- **$2$-adic Bugeaud–Laurent bound at $g = 1$ for arbitrary rational $2$-adic units**:
even when $\alpha_1$ or $\alpha_2$ lies in $3 + 4\mathbb{Z}_2$ (so $v_2(\alpha_i - 1) = 1 < 2$),
adjusting $\alpha_i = \varepsilon_i u_i$ with $\varepsilon_i \in \{\pm 1\}$ and
$v_2(u_i - 1) \ge 2$ yields the exact $g = 1$ Bugeaud–Laurent bound unconditionally for all
multiplicatively independent $2$-adic rational units. -/
theorem bugeaudLaurent_twoAdic_g_one
    (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (hv₁ : padicValRat 2 α₁ = 0) (hv₂ : padicValRat 2 α₂ = 0)
    (hindep : Rat.IsMulIndepPair α₁ α₂)
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Height.logHeight₁ α₁) (Real.log 2) ≤ Real.log A₁)
    (hA₂ : max (Height.logHeight₁ α₂) (Real.log 2) ≤ Real.log A₂) :
    (padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS 2 1 A₁ A₂ b₁ b₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ε₁, ε₂, hε₁, hε₂, hord⟩ := HasBugeaudLaurentOrder.neg_sign_exists
    hindep.ne_zero_left hindep.ne_one_left hindep.ne_neg_one_left hv₁
    hindep.ne_zero_right hindep.ne_one_right hindep.ne_neg_one_right hv₂
  set u₁ : ℚ := (ε₁ : ℚ) * α₁
  set u₂ : ℚ := (ε₂ : ℚ) * α₂
  have hu₁_val : padicValRat 2 u₁ = 0 := by
    rcases hε₁ with rfl | rfl
    · simp [u₁, hv₁]
    · simp [u₁, hv₁]
  have hu₂_val : padicValRat 2 u₂ = 0 := by
    rcases hε₂ with rfl | rfl
    · simp [u₂, hv₂]
    · simp [u₂, hv₂]
  have hindep_u : IsMulIndepPair u₁ u₂ := by
    have h1 : IsMulIndepPair u₁ α₂ := by
      rcases hε₁ with rfl | rfl
      · simpa [u₁] using hindep
      · simpa [u₁] using hindep
    rcases hε₂ with rfl | rfl
    · simpa [u₂] using h1
    · simpa [u₂] using h1
  have hht_u₁ : Height.logHeight₁ u₁ = Height.logHeight₁ α₁ := by
    rcases hε₁ with rfl | rfl
    · simp [u₁]
    · simp [u₁]
  have hht_u₂ : Height.logHeight₁ u₂ = Height.logHeight₁ α₂ := by
    rcases hε₂ with rfl | rfl
    · simp [u₂]
    · simp [u₂]
  have hpowε₁ : (ε₁ : ℚ) ^ b₁ = 1 ∨ (ε₁ : ℚ) ^ b₁ = -1 := by
    rcases hε₁ with rfl | rfl
    · exact Or.inl (by simp)
    · simpa using neg_one_pow_eq_one_or_neg_one b₁
  have hpowε₂ : (ε₂ : ℚ) ^ b₂ = 1 ∨ (ε₂ : ℚ) ^ b₂ = -1 := by
    rcases hε₂ with rfl | rfl
    · exact Or.inl (by simp)
    · simpa using neg_one_pow_eq_one_or_neg_one b₂
  have hε₁_sq : ((ε₁ : ℚ) ^ b₁) * ((ε₁ : ℚ) ^ b₁) = 1 := by
    rcases hpowε₁ with h1 | h1
    · simp [h1]
    · simp [h1]
  have hu₁p : u₁ ^ b₁ = (ε₁ : ℚ) ^ b₁ * α₁ ^ b₁ := mul_pow (ε₁ : ℚ) α₁ b₁
  have hu₂p : u₂ ^ b₂ = (ε₂ : ℚ) ^ b₂ * α₂ ^ b₂ := mul_pow (ε₂ : ℚ) α₂ b₂
  by_cases hsign : (ε₁ : ℚ) ^ b₁ = (ε₂ : ℚ) ^ b₂
  · have hdiff : α₁ ^ b₁ - α₂ ^ b₂ = (ε₁ : ℚ) ^ b₁ * (u₁ ^ b₁ - u₂ ^ b₂) := by
      rw [hu₁p, hu₂p, ← hsign]
      calc α₁ ^ b₁ - α₂ ^ b₂
          = ((ε₁ : ℚ) ^ b₁ * (ε₁ : ℚ) ^ b₁) * (α₁ ^ b₁ - α₂ ^ b₂) := by rw [hε₁_sq, one_mul]
        _ = (ε₁ : ℚ) ^ b₁ * ((ε₁ : ℚ) ^ b₁ * α₁ ^ b₁ - (ε₁ : ℚ) ^ b₁ * α₂ ^ b₂) := by ring
    have hval_eq : padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) = padicValRat 2 (u₁ ^ b₁ - u₂ ^ b₂) := by
      rw [hdiff]
      rcases hpowε₁ with h1 | h1
      · simp [h1]
      · rw [h1, neg_one_mul, padicValRat.neg]
    rw [hval_eq]
    exact bugeaudLaurent_padicLogarithms Nat.prime_two u₁ u₂ b₁ b₂ A₁ A₂
      hu₁_val hu₂_val hindep_u hb₁ hb₂ hord hA₁_gt hA₂_gt
      (by rwa [hht_u₁, Nat.cast_ofNat]) (by rwa [hht_u₂, Nat.cast_ofNat])
  · have hsign_neg : (ε₂ : ℚ) ^ b₂ = -((ε₁ : ℚ) ^ b₁) := by
      rcases hpowε₁ with h1 | h1
      · rcases hpowε₂ with h2 | h2
        · exact absurd (h1.trans h2.symm) hsign
        · rw [h1, h2]
      · rcases hpowε₂ with h2 | h2
        · rw [h1, h2, neg_neg]
        · exact absurd (h1.trans h2.symm) hsign
    have hdiff : α₁ ^ b₁ - α₂ ^ b₂ = (ε₁ : ℚ) ^ b₁ * (u₁ ^ b₁ + u₂ ^ b₂) := by
      rw [hu₁p, hu₂p, hsign_neg]
      calc α₁ ^ b₁ - α₂ ^ b₂
          = ((ε₁ : ℚ) ^ b₁ * (ε₁ : ℚ) ^ b₁) * (α₁ ^ b₁ - α₂ ^ b₂) := by rw [hε₁_sq, one_mul]
        _ = (ε₁ : ℚ) ^ b₁ * ((ε₁ : ℚ) ^ b₁ * α₁ ^ b₁ + -((ε₁ : ℚ) ^ b₁) * α₂ ^ b₂) := by ring
    have hval_eq : padicValRat 2 (α₁ ^ b₁ - α₂ ^ b₂) = padicValRat 2 (u₁ ^ b₁ + u₂ ^ b₂) := by
      rw [hdiff]
      rcases hpowε₁ with h1 | h1
      · simp [h1]
      · rw [h1, neg_one_mul, padicValRat.neg]
    have hsum_ne : u₁ ^ b₁ + u₂ ^ b₂ ≠ 0 := by
      intro h0
      have hne := hindep.pow_sub_pow_ne_zero hb₁ b₂
      rw [hdiff, h0, mul_zero] at hne
      exact hne rfl
    have hord2 := (hasBugeaudLaurentOrder_iff 2 1 u₁ u₂).mp hord
    have hu₁_ord : 2 ≤ padicValRat 2 (u₁ ^ b₁ - 1) :=
      two_le_padicValRat_two_pow_sub_one hu₁_val (by simpa using (hord2.2.2 rfl).1)
        (hindep_u.pow_sub_one_ne_zero hb₁)
    have hu₂_ord : 2 ≤ padicValRat 2 (u₂ ^ b₂ - 1) :=
      two_le_padicValRat_two_pow_sub_one hu₂_val (by simpa using (hord2.2.2 rfl).2)
        (hindep_u.pow_sub_one_ne_zero_right hb₂)
    have hval_one : padicValRat 2 (u₁ ^ b₁ + u₂ ^ b₂) = 1 := by
      set r : ℚ := (u₁ ^ b₁ - 1) + (u₂ ^ b₂ - 1)
      have hdecomp : u₁ ^ b₁ + u₂ ^ b₂ = 2 + r := by
        dsimp only [r]
        ring
      rw [hdecomp]
      by_cases hr0 : r = 0
      · rw [hr0, add_zero]
        simpa using padicValRat.self (p := 2) one_lt_two
      · have hr_val : 2 ≤ padicValRat 2 r :=
          (le_min hu₁_ord hu₂_ord).trans (padicValRat.min_le_padicValRat_add hr0)
        have h2_val : padicValRat 2 (2 : ℚ) = 1 := by
          simpa using padicValRat.self (p := 2) one_lt_two
        rw [padicValRat.add_eq_of_lt (hdecomp ▸ hsum_ne) two_ne_zero hr0 (by omega), h2_val]
    rw [hval_eq, hval_one, Int.cast_one]
    have hlog2_le_A₁ : Real.log 2 ≤ Real.log A₁ := (le_max_right _ _).trans hA₁
    have hlog2_le_A₂ : Real.log 2 ≤ Real.log A₂ := (le_max_right _ _).trans hA₂
    exact Real.one_lt_four_eight_zero_zero_div_sq_log_two.le.trans
      (Real.four_eight_zero_zero_div_sq_log_two_le_bugeaudLaurentRHS hlog2_le_A₁ hlog2_le_A₂ b₁ b₂)

end Rat

namespace Int

/-- **$2$-adic Bugeaud–Laurent bound for differences of integer powers**: for any odd integers
$\alpha_1, \alpha_2 \in \mathbb{Z}$ that are multiplicatively independent over $\mathbb{Q}$, any
exponents $b_1, b_2 \ge 1$, and any $A_1, A_2 > 1$ with
$\max(\log\lvert \alpha_i \rvert, \log 2) \le \log A_i$,
\[
  v_2(\alpha_1^{b_1} - \alpha_2^{b_2}) \le B_{\mathrm{BL}}(2, 1, A_1, A_2, b_1, b_2).
\] -/
theorem bugeaudLaurent_twoAdic_g_one
    (α₁ α₂ : ℤ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (h₁ : ¬ (2 : ℤ) ∣ α₁) (h₂ : ¬ (2 : ℤ) ∣ α₂)
    (hindep : Rat.IsMulIndepPair (α₁ : ℚ) (α₂ : ℚ))
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Real.log |(α₁ : ℝ)|) (Real.log 2) ≤ Real.log A₁)
    (hA₂ : max (Real.log |(α₂ : ℝ)|) (Real.log 2) ≤ Real.log A₂) :
    (padicValInt 2 (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS 2 1 A₁ A₂ b₁ b₂ := by
  have hv₁ : padicValRat 2 (α₁ : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h₁, Nat.cast_zero]
  have hv₂ : padicValRat 2 (α₂ : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h₂, Nat.cast_zero]
  have hval_cast :
      (padicValInt 2 (α₁ ^ b₁ - α₂ ^ b₂) : ℝ) =
        (padicValRat 2 ((α₁ : ℚ) ^ b₁ - (α₂ : ℚ) ^ b₂) : ℝ) := by
    have hq : ((α₁ ^ b₁ - α₂ ^ b₂ : ℤ) : ℚ) = (α₁ : ℚ) ^ b₁ - (α₂ : ℚ) ^ b₂ := by
      push_cast
      rfl
    rw [← hq, padicValRat.of_int, Int.cast_natCast]
  rw [hval_cast]
  exact Rat.bugeaudLaurent_twoAdic_g_one (α₁ : ℚ) (α₂ : ℚ) b₁ b₂ A₁ A₂ hv₁ hv₂ hindep hb₁ hb₂
    hA₁_gt hA₂_gt (by rwa [Rat.logHeight₁_intCast]) (by rwa [Rat.logHeight₁_intCast])

private theorem odd_pow_even_mod_four {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) {b : ℕ} (hb : Even b) :
    a ^ b % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hb
  rw [← two_mul, pow_mul]
  have hsq : a ^ 2 % 4 = 1 := by
    have ha_mod : a = 2 * (a / 2) + 1 := by omega
    rw [ha_mod]
    have hexp : (2 * (a / 2) + 1) ^ 2 = 4 * ((a / 2) ^ 2 + a / 2) + 1 := by ring
    rw [hexp]
    omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Int.mul_emod, ih, hsq]
    norm_num

/-- **$2$-adic Bugeaud–Laurent bound for sums of integer powers**: under the same hypotheses as
`Int.bugeaudLaurent_twoAdic_g_one`,
\[
  v_2(\alpha_1^{b_1} + \alpha_2^{b_2}) \le B_{\mathrm{BL}}(2, 1, A_1, A_2, b_1, b_2).
\] -/
theorem bugeaudLaurent_twoAdic_add_g_one
    (α₁ α₂ : ℤ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ)
    (h₁ : ¬ (2 : ℤ) ∣ α₁) (h₂ : ¬ (2 : ℤ) ∣ α₂)
    (hindep : Rat.IsMulIndepPair (α₁ : ℚ) (α₂ : ℚ))
    (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hA₁_gt : 1 < A₁) (hA₂_gt : 1 < A₂)
    (hA₁ : max (Real.log |(α₁ : ℝ)|) (Real.log 2) ≤ Real.log A₁)
    (hA₂ : max (Real.log |(α₂ : ℝ)|) (Real.log 2) ≤ Real.log A₂) :
    (padicValInt 2 (α₁ ^ b₁ + α₂ ^ b₂) : ℝ) ≤ Real.bugeaudLaurentRHS 2 1 A₁ A₂ b₁ b₂ := by
  rcases Nat.even_or_odd b₂ with hb₂_even | hb₂_odd
  · rcases Nat.even_or_odd b₁ with hb₁_even | hb₁_odd
    · have hm₁ : α₁ ^ b₁ % 4 = 1 := odd_pow_even_mod_four h₁ hb₁_even
      have hm₂ : α₂ ^ b₂ % 4 = 1 := odd_pow_even_mod_four h₂ hb₂_even
      have hsum_mod : (α₁ ^ b₁ + α₂ ^ b₂) % 4 = 2 := by omega
      have hndvd4 : ¬ ((2 : ℤ) ^ 2) ∣ (α₁ ^ b₁ + α₂ ^ b₂) := by
        change ¬ (4 : ℤ) ∣ (α₁ ^ b₁ + α₂ ^ b₂)
        omega
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hval_lt2 : padicValInt 2 (α₁ ^ b₁ + α₂ ^ b₂) < 2 := by
        by_contra hge2
        push Not at hge2
        exact hndvd4 ((padicValInt_dvd_iff 2 (α₁ ^ b₁ + α₂ ^ b₂)).mpr (Or.inr hge2))
      have hval_le1 : (padicValInt 2 (α₁ ^ b₁ + α₂ ^ b₂) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.mp hval_lt2
      have hlog2_le_A₁ : Real.log 2 ≤ Real.log A₁ := (le_max_right _ _).trans hA₁
      have hlog2_le_A₂ : Real.log 2 ≤ Real.log A₂ := (le_max_right _ _).trans hA₂
      exact hval_le1.trans (Real.one_lt_four_eight_zero_zero_div_sq_log_two.le.trans
        (Real.four_eight_zero_zero_div_sq_log_two_le_bugeaudLaurentRHS
          hlog2_le_A₁ hlog2_le_A₂ b₁ b₂))
    · have hadd_eq : α₁ ^ b₁ + α₂ ^ b₂ = -((-α₁) ^ b₁ - α₂ ^ b₂) := by
        rw [hb₁_odd.neg_pow]
        ring
      have hval_neg :
          padicValInt 2 (α₁ ^ b₁ + α₂ ^ b₂) = padicValInt 2 ((-α₁) ^ b₁ - α₂ ^ b₂) := by
        rw [hadd_eq, padicValInt, Int.natAbs_neg, ← padicValInt]
      rw [hval_neg]
      have h₁' : ¬ (2 : ℤ) ∣ -α₁ := by rwa [dvd_neg]
      have hindep' : Rat.IsMulIndepPair ((-α₁ : ℤ) : ℚ) (α₂ : ℚ) := by
        rw [Int.cast_neg, Rat.isMulIndepPair_neg_left_iff]
        exact hindep
      have hA₁' : max (Real.log |((-α₁ : ℤ) : ℝ)|) (Real.log 2) ≤ Real.log A₁ := by
        simpa using hA₁
      exact bugeaudLaurent_twoAdic_g_one (-α₁) α₂ b₁ b₂ A₁ A₂ h₁' h₂ hindep' hb₁ hb₂
        hA₁_gt hA₂_gt hA₁' hA₂
  · have hadd_eq : α₁ ^ b₁ + α₂ ^ b₂ = α₁ ^ b₁ - (-α₂) ^ b₂ := by
      rw [hb₂_odd.neg_pow]
      ring
    rw [hadd_eq]
    have h₂' : ¬ (2 : ℤ) ∣ -α₂ := by rwa [dvd_neg]
    have hindep' : Rat.IsMulIndepPair (α₁ : ℚ) ((-α₂ : ℤ) : ℚ) := by
      rw [Int.cast_neg, Rat.isMulIndepPair_neg_right_iff]
      exact hindep
    have hA₂' : max (Real.log |((-α₂ : ℤ) : ℝ)|) (Real.log 2) ≤ Real.log A₂ := by
      simpa using hA₂
    exact bugeaudLaurent_twoAdic_g_one α₁ (-α₂) b₁ b₂ A₁ A₂ h₁ h₂' hindep' hb₁ hb₂
      hA₁_gt hA₂_gt hA₁ hA₂'

end Int

namespace Rat

/-! ### Unconditional Base-Case Witnesses and Hypothesis-Sharpness Counterexamples -/

/-- **Unconditional $2$-adic witness in standard Lean axioms**: at $p = 2, g = 1,
\alpha_1 = 5, \alpha_2 = 9, b_1 = b_2 = 1, A_1 = 5, A_2 = 9$, all Bugeaud–Laurent hypotheses hold
and $v_2(5^1 - 9^1) = v_2(-4) = 2 \le B_{\mathrm{BL}}(2, 1, 5, 9, 1, 1)$. -/
theorem satisfiesBugeaudLaurentBound_two_five_nine :
    SatisfiesBugeaudLaurentBound 2 1 5 9 1 1 5 9 := by
  rw [satisfiesBugeaudLaurentBound_iff]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValRat 2 ((5 : ℚ) ^ 1 - (9 : ℚ) ^ 1) = 2 := by
    rw [show (5 : ℚ) ^ 1 - (9 : ℚ) ^ 1 = -((2 : ℚ) ^ 2) by norm_num,
      padicValRat.neg, padicValRat.pow,
      show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two]
    norm_num
  rw [hval, Int.cast_ofNat]
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq_lt1 : (Real.log 2) ^ 2 < 1 := by nlinarith
  have h2_le : (2 : ℝ) ≤ 4800 / (Real.log 2) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlog2_pos)]
    linarith
  have hlog2_5 : Real.log 2 ≤ Real.log 5 := Real.log_le_log zero_lt_two (by norm_num)
  have hlog2_9 : Real.log 2 ≤ Real.log 9 := Real.log_le_log zero_lt_two (by norm_num)
  exact h2_le.trans (Real.four_eight_zero_zero_div_sq_log_two_le_bugeaudLaurentRHS
    hlog2_5 hlog2_9 1 1)

/-- **Unconditional non-vacuity witness for all hypotheses of `Rat.bugeaudLaurent_padicLogarithms`**
in standard Lean axioms at $(p, g, \alpha_1, \alpha_2, b_1, b_2, A_1, A_2) =
(2, 1, 5, 9, 1, 1, 5, 9)$. -/
theorem exists_satisfiesBugeaudLaurentBound_twoAdic :
    ∃ (p g : ℕ) (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ),
      p.Prime ∧ padicValRat p α₁ = 0 ∧ padicValRat p α₂ = 0 ∧
      IsMulIndepPair α₁ α₂ ∧ 1 ≤ b₁ ∧ 1 ≤ b₂ ∧
      HasBugeaudLaurentOrder p g α₁ α₂ ∧
      1 < A₁ ∧ 1 < A₂ ∧
      max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁ ∧
      max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂ ∧
      SatisfiesBugeaudLaurentBound p g α₁ α₂ b₁ b₂ A₁ A₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, 1, 5, 9, 1, 1, 5, 9, Nat.prime_two, ?_, ?_, ?_, le_rfl, le_rfl, ?_,
    by norm_num, by norm_num, ?_, ?_, satisfiesBugeaudLaurentBound_two_five_nine⟩
  · exact (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · exact (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · exact isMulIndepPair_intCast_of_exists_prime_dvd (a := 5) (b := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨5, Nat.prime_five, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · refine ⟨le_rfl, fun h3 ↦ by omega, fun _ ↦ ?_⟩
    have h4 : padicValRat 2 ((5 : ℚ) ^ 1 - 1) = 2 := by
      rw [show (5 : ℚ) ^ 1 - 1 = (2 : ℚ) ^ 2 by norm_num, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two]
      norm_num
    have h8 : padicValRat 2 ((9 : ℚ) ^ 1 - 1) = 3 := by
      rw [show (9 : ℚ) ^ 1 - 1 = (2 : ℚ) ^ 3 by norm_num, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two]
      norm_num
    omega
  · rw [show (5 : ℚ) = ((5 : ℤ) : ℚ) by rfl, logHeight₁_intCast]
    norm_num
    exact Real.log_le_log zero_lt_two (by norm_num : (2 : ℝ) ≤ 5)
  · rw [show (9 : ℚ) = ((9 : ℤ) : ℚ) by rfl, logHeight₁_intCast]
    norm_num
    exact Real.log_le_log zero_lt_two (by norm_num : (2 : ℝ) ≤ 9)

/-- **Unconditional $3$-adic witness in standard Lean axioms**: at $p = 3, g = 1,
\alpha_1 = 4, \alpha_2 = 7, b_1 = b_2 = 1, A_1 = 4, A_2 = 7$, all Bugeaud–Laurent hypotheses hold
and $v_3(4^1 - 7^1) = v_3(-3) = 1 \le B_{\mathrm{BL}}(3, 1, 4, 7, 1, 1)$. -/
theorem satisfiesBugeaudLaurentBound_three_four_seven :
    SatisfiesBugeaudLaurentBound 3 1 4 7 1 1 4 7 := by
  rw [satisfiesBugeaudLaurentBound_iff]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hval : padicValRat 3 ((4 : ℚ) ^ 1 - (7 : ℚ) ^ 1) = 1 := by
    rw [show (4 : ℚ) ^ 1 - (7 : ℚ) ^ 1 = -(3 : ℚ) by norm_num, padicValRat.neg]
    simpa using padicValRat.self (p := 3) (by norm_num)
  rw [hval, Int.cast_one, Real.bugeaudLaurentRHS_def]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_4 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog3_7 : Real.log 3 ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
  have hB : 10 * Real.log 3 ≤ Real.bugeaudLaurentLogBound 3 1 1 4 7 := by
    simpa using Real.ten_mul_log_le_bugeaudLaurentLogBound 3 1 1 4 7
  have hB_sq : (10 * Real.log 3) ^ 2 ≤ (Real.bugeaudLaurentLogBound 3 1 1 4 7) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hB 2
  have hstep :
      24 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((((3 : ℕ) : ℝ) - 1) * (Real.log 3) ^ 4) *
          (10 * Real.log 3) ^ 2 * Real.log 3 * Real.log 3 ≤
        24 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((((3 : ℕ) : ℝ) - 1) * (Real.log 3) ^ 4) *
          (Real.bugeaudLaurentLogBound 3 1 1 4 7) ^ 2 * Real.log 4 * Real.log 7 := by
    gcongr
  have heq :
      24 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((((3 : ℕ) : ℝ) - 1) * (Real.log 3) ^ 4) *
          (10 * Real.log 3) ^ 2 * Real.log 3 * Real.log 3 = 3600 := by
    norm_num
    field_simp [hlog3_pos.ne']
    ring
  linarith

/-- **Unconditional $3$-adic non-vacuity witness** confirming all hypotheses of
`Rat.bugeaudLaurent_padicLogarithms` at $(p, g, \alpha_1, \alpha_2, b_1, b_2, A_1, A_2) =
(3, 1, 4, 7, 1, 1, 4, 7)$. -/
theorem exists_satisfiesBugeaudLaurentBound_threeAdic :
    ∃ (p g : ℕ) (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ),
      p.Prime ∧ padicValRat p α₁ = 0 ∧ padicValRat p α₂ = 0 ∧
      IsMulIndepPair α₁ α₂ ∧ 1 ≤ b₁ ∧ 1 ≤ b₂ ∧
      HasBugeaudLaurentOrder p g α₁ α₂ ∧
      1 < A₁ ∧ 1 < A₂ ∧
      max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁ ∧
      max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂ ∧
      SatisfiesBugeaudLaurentBound p g α₁ α₂ b₁ b₂ A₁ A₂ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨3, 1, 4, 7, 1, 1, 4, 7, Nat.prime_three, ?_, ?_, ?_, le_rfl, le_rfl, ?_,
    by norm_num, by norm_num, ?_, ?_, satisfiesBugeaudLaurentBound_three_four_seven⟩
  · exact (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · exact (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · exact isMulIndepPair_intCast_of_exists_prime_dvd (a := 4) (b := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨7, Nat.prime_seven, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · refine ⟨le_rfl, fun _ ↦ ?_, fun h2 ↦ by omega⟩
    have h3 : padicValRat 3 ((4 : ℚ) ^ 1 - 1) = 1 := by
      rw [show (4 : ℚ) ^ 1 - 1 = (3 : ℚ) by norm_num]
      simpa using padicValRat.self (p := 3) (by norm_num)
    have h6 : padicValRat 3 ((7 : ℚ) ^ 1 - 1) = 1 := by
      rw [show (7 : ℚ) ^ 1 - 1 = (2 : ℚ) * (3 : ℚ) by norm_num,
        padicValRat.mul two_ne_zero (by norm_num),
        (padicValRat.eq_zero_iff two_ne_zero).mpr ⟨by norm_num, by norm_num⟩, zero_add]
      simpa using padicValRat.self (p := 3) (by norm_num)
    omega
  · rw [show (4 : ℚ) = ((4 : ℤ) : ℚ) by rfl, logHeight₁_intCast]
    norm_num
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 4)
  · rw [show (7 : ℚ) = ((7 : ℤ) : ℚ) by rfl, logHeight₁_intCast]
    norm_num
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 7)

private theorem bugeaudLaurentRHS_two_one_two_six_lt :
    Real.bugeaudLaurentRHS 2 1 2 6 100000 100000 < 50000 := by
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  have hlog6_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  have hlog6_gt : (1.791 : ℝ) < Real.log 6 := by
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlog6_lt : Real.log 6 < 1.792 := by
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog6_pos : 0 < Real.log 6 := by linarith
  set b' : ℝ := Real.bugeaudLaurentCoeffBound 100000 100000 2 6
  have hb'_pos : 0 < b' :=
    Real.bugeaudLaurentCoeffBound_pos (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have hb'_mul : b' * Real.log 2 = 100000 * (Real.log 2 / Real.log 6) + 100000 := by
    dsimp only [b']
    rw [Real.bugeaudLaurentCoeffBound_def]
    push_cast
    field_simp [hlog2_pos.ne', hlog6_pos.ne']
  have hratio_lt : Real.log 2 / Real.log 6 < 0.39 := by
    rw [div_lt_iff₀ hlog6_pos]
    linarith
  have hb'_mul_lt : b' * Real.log 2 < 139000 := by linarith
  have hexp12 : (139000 : ℝ) < Real.exp 12 := by
    have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.718 : ℝ) ^ 12 < (Real.exp 1) ^ 12 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul, show ((12 : ℕ) : ℝ) * 1 = 12 by norm_num] at hpow
    have hnum : (139000 : ℝ) < (2.718 : ℝ) ^ 12 := by norm_num
    exact hnum.trans hpow
  have hlog_b'_mul : Real.log b' + Real.log (Real.log 2) < 12 := by
    rw [← Real.log_mul hb'_pos.ne' hlog2_pos.ne']
    have hlt := Real.log_lt_log (mul_pos hb'_pos hlog2_pos) (hb'_mul_lt.trans hexp12)
    rwa [Real.log_exp] at hlt
  have hB'_le : Real.bugeaudLaurentLogBound 2 100000 100000 2 6 ≤ 12.4 := by
    rw [Real.bugeaudLaurentLogBound_def]
    have hten_log2 : 10 * Real.log (2 : ℕ) ≤ 12.4 := by
      norm_num
      linarith
    exact max_le (by linarith) (max_le (by norm_num) hten_log2)
  have hB'_nn : 0 ≤ Real.bugeaudLaurentLogBound 2 100000 100000 2 6 :=
    (Real.bugeaudLaurentLogBound_pos 2 100000 100000 2 6).le
  have hB'_sq : (Real.bugeaudLaurentLogBound 2 100000 100000 2 6) ^ 2 ≤ 12.4 ^ 2 :=
    pow_le_pow_left₀ hB'_nn hB'_le 2
  rw [Real.bugeaudLaurentRHS_def]
  norm_num
  have hrewrite :
      48 / Real.log 2 ^ 4 * (Real.bugeaudLaurentLogBound 2 100000 100000 2 6) ^ 2 *
          Real.log 2 * Real.log 6 =
        48 * (Real.bugeaudLaurentLogBound 2 100000 100000 2 6) ^ 2 * Real.log 6 /
          (Real.log 2) ^ 3 := by
    field_simp [hlog2_pos.ne']
  rw [hrewrite, div_lt_iff₀ (pow_pos hlog2_pos 3)]
  have hnum_le :
      48 * (Real.bugeaudLaurentLogBound 2 100000 100000 2 6) ^ 2 * Real.log 6 ≤
        48 * 12.4 ^ 2 * 1.792 := by
    gcongr
  have hden_ge : (0.693 : ℝ) ^ 3 ≤ (Real.log 2) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hlog2_gt.le 3
  have hnum_lt : (48 : ℝ) * 12.4 ^ 2 * 1.792 < 50000 * (0.693 : ℝ) ^ 3 := by norm_num
  nlinarith

/-- **Sharpness (standard Lean axioms) counterexample (dropping $p$-adic unit condition
$v_p(\alpha_i) = 0$)**: at $p = 2, g = 1, \alpha_1 = 2, \alpha_2 = 6, b_1 = b_2 = 100000,
A_1 = 2, A_2 = 6$, the bases are multiplicatively independent and satisfy all height bounds, yet
$v_2(2^{100000} - 6^{100000}) \ge 100000 > 50000 > B_{\mathrm{BL}}(2, 1, 2, 6, 100000, 100000)$. -/
theorem exists_not_satisfiesBugeaudLaurentBound_of_nonunit :
    ∃ (p g : ℕ) (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ),
      p.Prime ∧ 1 ≤ g ∧ IsMulIndepPair α₁ α₂ ∧ 1 ≤ b₁ ∧ 1 ≤ b₂ ∧
      1 < A₁ ∧ 1 < A₂ ∧
      max (Height.logHeight₁ α₁) (Real.log p) ≤ Real.log A₁ ∧
      max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂ ∧
      ¬ SatisfiesBugeaudLaurentBound p g α₁ α₂ b₁ b₂ A₁ A₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, 1, 2, 6, 100000, 100000, 2, 6, Nat.prime_two, le_rfl, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact isMulIndepPair_intCast_of_exists_prime_dvd (a := 2) (b := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨3, Nat.prime_three, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · rw [show (2 : ℚ) = ((2 : ℤ) : ℚ) by rfl, logHeight₁_intCast]
    norm_num
  · rw [show (6 : ℚ) = ((6 : ℤ) : ℚ) by rfl, logHeight₁_intCast]
    norm_num
    exact Real.log_le_log zero_lt_two (by norm_num : (2 : ℝ) ≤ 6)
  · rw [satisfiesBugeaudLaurentBound_iff, not_le]
    have hfactor : (2 : ℚ) ^ 100000 - (6 : ℚ) ^ 100000 =
        (2 : ℚ) ^ 100000 * (1 - (3 : ℚ) ^ 100000) := by
      have h6 : (6 : ℚ) = 2 * 3 := by norm_num
      rw [h6, mul_pow, mul_sub, mul_one]
    have h1_lt : (1 : ℚ) < (3 : ℚ) ^ 100000 := one_lt_pow₀ (by norm_num) (by norm_num)
    have hrem_ne : (1 - (3 : ℚ) ^ 100000) ≠ 0 := sub_ne_zero.mpr h1_lt.ne
    have hrem_nn : 0 ≤ padicValRat 2 (1 - (3 : ℚ) ^ 100000) := by
      have heq : (1 - (3 : ℚ) ^ 100000) = ((1 - (3 : ℤ) ^ 100000 : ℤ) : ℚ) := by
        rw [Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_ofNat]
      rw [heq, padicValRat.of_int]
      exact Int.natCast_nonneg _
    have hval_ge : (100000 : ℝ) ≤ (padicValRat 2 ((2 : ℚ) ^ 100000 - (6 : ℚ) ^ 100000) : ℝ) := by
      rw [hfactor, padicValRat.mul (pow_ne_zero _ two_ne_zero) hrem_ne, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two,
        mul_one]
      have hgeZ : (100000 : ℤ) ≤ 100000 + padicValRat 2 (1 - (3 : ℚ) ^ 100000) := by linarith
      exact_mod_cast hgeZ
    linarith [bugeaudLaurentRHS_two_one_two_six_lt]

/-- **Sharpness (standard Lean axioms) counterexample (dropping $1 < A_1$)**: at $p = 2, g = 1,
\alpha_1 = 5, \alpha_2 = 9, b_1 = b_2 = 1, A_1 = 1, A_2 = 9$, all $2$-adic unit, independence, and
order conditions hold, yet `bugeaudLaurentRHS 2 1 1 9 1 1 = 0 < 2 = v_2(5 - 9)`. -/
theorem exists_not_satisfiesBugeaudLaurentBound_of_height_eq_one :
    ∃ (p g : ℕ) (α₁ α₂ : ℚ) (b₁ b₂ : ℕ) (A₁ A₂ : ℝ),
      p.Prime ∧ padicValRat p α₁ = 0 ∧ padicValRat p α₂ = 0 ∧
      IsMulIndepPair α₁ α₂ ∧ 1 ≤ b₁ ∧ 1 ≤ b₂ ∧
      HasBugeaudLaurentOrder p g α₁ α₂ ∧
      1 ≤ A₁ ∧ 1 < A₂ ∧
      max (Height.logHeight₁ α₂) (Real.log p) ≤ Real.log A₂ ∧
      ¬ SatisfiesBugeaudLaurentBound p g α₁ α₂ b₁ b₂ A₁ A₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨2, 1, 5, 9, 1, 1, 1, 9, Nat.prime_two, ?_, ?_, ?_, le_rfl, le_rfl, ?_,
    le_rfl, by norm_num, ?_, ?_⟩
  · exact (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · exact (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · exact isMulIndepPair_intCast_of_exists_prime_dvd (a := 5) (b := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨5, Nat.prime_five, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · refine ⟨le_rfl, fun h3 ↦ by omega, fun _ ↦ ?_⟩
    have h4 : padicValRat 2 ((5 : ℚ) ^ 1 - 1) = 2 := by
      rw [show (5 : ℚ) ^ 1 - 1 = (2 : ℚ) ^ 2 by norm_num, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two]
      norm_num
    have h8 : padicValRat 2 ((9 : ℚ) ^ 1 - 1) = 3 := by
      rw [show (9 : ℚ) ^ 1 - 1 = (2 : ℚ) ^ 3 by norm_num, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two]
      norm_num
    omega
  · rw [show (9 : ℚ) = ((9 : ℤ) : ℚ) by rfl, logHeight₁_intCast]
    norm_num
    exact Real.log_le_log zero_lt_two (by norm_num : (2 : ℝ) ≤ 9)
  · rw [satisfiesBugeaudLaurentBound_iff, Real.bugeaudLaurentRHS_one_left]
    have hval : padicValRat 2 ((5 : ℚ) ^ 1 - (9 : ℚ) ^ 1) = 2 := by
      rw [show (5 : ℚ) ^ 1 - (9 : ℚ) ^ 1 = -((2 : ℚ) ^ 2) by norm_num,
        padicValRat.neg, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two]
      norm_num
    rw [hval]
    norm_num

/-- **Sharpness (standard Lean axioms) counterexample (dropping multiplicative independence)**:
at $\alpha_1 = 5, \alpha_2 = 25, b_1 = 2, b_2 = 1$, both bases are $2$-adic units satisfying
`HasBugeaudLaurentOrder 2 1 5 25`, yet $\alpha_1^{b_1} - \alpha_2^{b_2} = 0$ (whose $2$-adic norm
vanishes, so no finite upper bound on the $2$-adic valuation holds). -/
theorem exists_pow_sub_pow_eq_zero_of_not_isMulIndepPair :
    ∃ (α₁ α₂ : ℚ) (b₁ b₂ : ℕ),
      α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ 1 ∧ α₂ ≠ 1 ∧
      padicValRat 2 α₁ = 0 ∧ padicValRat 2 α₂ = 0 ∧
      ¬ IsMulIndepPair α₁ α₂ ∧
      1 ≤ b₁ ∧ 1 ≤ b₂ ∧
      HasBugeaudLaurentOrder 2 1 α₁ α₂ ∧
      α₁ ^ b₁ - α₂ ^ b₂ = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨5, 25, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, by norm_num, le_rfl, ?_, by norm_num⟩
  · exact (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · exact (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · intro h
    exact absurd (h.2.2 2 (-1) (by norm_num)).1 (by norm_num)
  · refine ⟨le_rfl, fun h3 ↦ by omega, fun _ ↦ ?_⟩
    have h4 : padicValRat 2 ((5 : ℚ) ^ 1 - 1) = 2 := by
      rw [show (5 : ℚ) ^ 1 - 1 = (2 : ℚ) ^ 2 by norm_num, padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two]
      norm_num
    have h24 : padicValRat 2 ((25 : ℚ) ^ 1 - 1) = 3 := by
      rw [show (25 : ℚ) ^ 1 - 1 = (2 : ℚ) ^ 3 * (3 : ℚ) by norm_num,
        padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,
        show padicValRat 2 (2 : ℚ) = 1 from by simpa using padicValRat.self (p := 2) one_lt_two,
        (padicValRat.eq_zero_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩]
      norm_num
    omega

end Rat
