module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Balanced $p$-adic Digits and Browkin Floor Functions

This module develops balanced base-$p$ representatives and Browkin's rational floor functions
$s, t, \tilde{t} : \mathbb{Q}_p \to \mathbb{Q}$ used in $p$-adic continued fraction algorithms.

For a prime $p$, the balanced digit set is $\mathbb{Z} \cap (-p/2, p/2)$ and the Browkin rational
floor domains are $J_p = \mathbb{Z}[1/p] \cap (-p/2, p/2)$ and
$K_p = \mathbb{Z}[1/p] \cap (-1/2, 1/2)$. Every $p$-adic integer $z \in \mathbb{Z}_p$ admits a
unique balanced integer approximation in $(-p^n/2, p^n/2]$ congruent to $z$ modulo $p^n$. Shifting
a $p$-adic number $x \in \mathbb{Q}_p$ into $\mathbb{Z}_p$ by its pole order yields Browkin's floor
functions $s(x) \in J_p$, $t(x) \in K_p$, and the sign-shifted map
$\tilde{t}(x) = t(x) - \mathrm{sign}(t(x))$ for odd primes $p$.

## Main declarations

- `PaperLib.Padic.balancedDigitSet`, `PaperLib.Padic.browkinSetJ`,
  `PaperLib.Padic.browkinSetK`: balanced integer digit set and Browkin rational sets
  $J_p$ and $K_p$.
- `PaperLib.Padic.eq_of_mem_browkinSetK_of_norm_sub_le_one`,
  `PaperLib.Padic.eq_of_mem_browkinSetJ_of_norm_sub_lt_one`: $p$-adic separation lemmas on
  $K_p$ and $J_p$ (Bedocchi's separation lemma).
- `PaperLib.PadicInt.balancedAppr`, `PaperLib.PadicInt.norm_sub_balancedAppr_le`,
  `PaperLib.PadicInt.abs_balancedAppr_lt_pow_div_two`: balanced approximations of $p$-adic
  integers modulo $p^n$.
- `PaperLib.Padic.poleOrder`, `PaperLib.Padic.shiftedInt`: pole order and shifted $p$-adic
  integer associated to $x \in \mathbb{Q}_p$.
- `PaperLib.Padic.browkinS`, `PaperLib.Padic.browkinT`, `PaperLib.Padic.browkinTMod`:
  Browkin's floor functions $s, t, \tilde{t} : \mathbb{Q}_p \to \mathbb{Q}$, their approximation
  bounds, ranges, uniqueness characterizations, odd-prime negation symmetries, and translation
  invariance.
-/

public section

private lemma eq_zero_of_dvd_of_abs_lt {a b : ℤ} (hdvd : a ∣ b) (h : |b| < a) : b = 0 := by
  by_contra hne
  have hdvd_abs : a ∣ |b| := by
    rcases le_or_gt 0 b with hb | hb
    · rwa [abs_of_nonneg hb]
    · rw [abs_of_neg hb]; exact dvd_neg.mpr hdvd
  exact not_le_of_gt h (Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs)

namespace PaperLib.Padic

/-! ### Balanced digit sets and Browkin rational domains -/

section BalancedDigitSets

/-- The balanced base-$p$ digit set $\{c \in \mathbb{Z} \mid -p/2 < c < p/2\}$. -/
def balancedDigitSet (p : ℕ) : Set ℤ :=
  {c : ℤ | -(p : ℚ) / 2 < (c : ℚ) ∧ (c : ℚ) < (p : ℚ) / 2}

/-- Browkin's rational set $J_p = \mathbb{Z}[1/p] \cap (-p/2, p/2)$ of $s$-function values. -/
def browkinSetJ (p : ℕ) : Set ℚ :=
  {q : ℚ | (∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (p : ℚ) ^ k) ∧ -(p : ℚ) / 2 < q ∧ q < (p : ℚ) / 2}

/-- Browkin's rational set $K_p = \mathbb{Z}[1/p] \cap (-1/2, 1/2)$ of $t$-function values. -/
def browkinSetK (p : ℕ) : Set ℚ :=
  {q : ℚ | (∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (p : ℚ) ^ k) ∧ -(1 : ℚ) / 2 < q ∧ q < (1 : ℚ) / 2}

lemma balancedDigitSet_def (p : ℕ) :
    balancedDigitSet p = {c : ℤ | -(p : ℚ) / 2 < (c : ℚ) ∧ (c : ℚ) < (p : ℚ) / 2} := by rfl

lemma mem_balancedDigitSet_iff {p : ℕ} {c : ℤ} :
    c ∈ balancedDigitSet p ↔ -(p : ℚ) / 2 < (c : ℚ) ∧ (c : ℚ) < (p : ℚ) / 2 := by rfl

lemma browkinSetJ_def (p : ℕ) :
    browkinSetJ p = {q : ℚ | (∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (p : ℚ) ^ k) ∧
      -(p : ℚ) / 2 < q ∧ q < (p : ℚ) / 2} := by rfl

lemma mem_browkinSetJ_iff {p : ℕ} {q : ℚ} :
    q ∈ browkinSetJ p ↔ (∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (p : ℚ) ^ k) ∧
      -(p : ℚ) / 2 < q ∧ q < (p : ℚ) / 2 := by rfl

lemma browkinSetK_def (p : ℕ) :
    browkinSetK p = {q : ℚ | (∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (p : ℚ) ^ k) ∧
      -(1 : ℚ) / 2 < q ∧ q < (1 : ℚ) / 2} := by rfl

lemma mem_browkinSetK_iff {p : ℕ} {q : ℚ} :
    q ∈ browkinSetK p ↔ (∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (p : ℚ) ^ k) ∧
      -(1 : ℚ) / 2 < q ∧ q < (1 : ℚ) / 2 := by rfl

/-- An integer $c$ lies in `balancedDigitSet p` if and only if $2|c| < p$. -/
theorem mem_balancedDigitSet_iff_two_mul_abs_lt {p : ℕ} {c : ℤ} :
    c ∈ balancedDigitSet p ↔ 2 * |c| < (p : ℤ) := by
  rw [mem_balancedDigitSet_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have habs : |(c : ℚ)| < (p : ℚ) / 2 := abs_lt.mpr ⟨by linarith [h1], h2⟩
    exact_mod_cast (show 2 * |(c : ℚ)| < (p : ℚ) by linarith)
  · have habs : |(c : ℚ)| < (p : ℚ) / 2 := by
      have : 2 * |(c : ℚ)| < (p : ℚ) := by exact_mod_cast h
      linarith
    exact ⟨by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩

/-- For odd $p$, an integer $c$ lies in `balancedDigitSet p` if and only if
$-\lfloor p/2 \rfloor \le c \le \lfloor p/2 \rfloor$. -/
theorem mem_balancedDigitSet_iff_le {p : ℕ} (hp : Odd p) {c : ℤ} :
    c ∈ balancedDigitSet p ↔ -((p : ℤ) / 2) ≤ c ∧ c ≤ (p : ℤ) / 2 := by
  rw [mem_balancedDigitSet_iff_two_mul_abs_lt]
  obtain ⟨r, rfl⟩ := hp
  rw [show ((2 * r + 1 : ℕ) : ℤ) / 2 = (r : ℤ) by omega]
  rcases le_or_gt 0 c with hc | hc <;> [rw [abs_of_nonneg hc]; rw [abs_of_neg hc]] <;> omega

lemma zero_mem_balancedDigitSet {p : ℕ} (hp : 0 < p) : (0 : ℤ) ∈ balancedDigitSet p := by
  rw [mem_balancedDigitSet_iff_two_mul_abs_lt]; simp [hp]

@[simp] lemma neg_mem_balancedDigitSet_iff {p : ℕ} {c : ℤ} :
    -c ∈ balancedDigitSet p ↔ c ∈ balancedDigitSet p := by
  simp [mem_balancedDigitSet_iff_two_mul_abs_lt]

lemma zero_mem_browkinSetJ {p : ℕ} (hp : 0 < p) : (0 : ℚ) ∈ browkinSetJ p := by
  have hpq : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  exact ⟨⟨0, 0, by simp⟩, by linarith, by linarith⟩

@[simp] lemma zero_mem_browkinSetK {p : ℕ} : (0 : ℚ) ∈ browkinSetK p :=
  ⟨⟨0, 0, by simp⟩, by norm_num, by norm_num⟩

/-- For $p \ge 1$, the Browkin set $K_p$ is contained in $J_p$. -/
theorem browkinSetK_subset_browkinSetJ {p : ℕ} (hp : 1 ≤ p) : browkinSetK p ⊆ browkinSetJ p := by
  rintro q ⟨hrepr, hlo, hhi⟩
  have hpq : (1 : ℚ) ≤ p := Nat.one_le_cast.mpr hp
  exact ⟨hrepr, by linarith, by linarith⟩

private lemma neg_mem_zInvP_iff {p : ℕ} {q : ℚ} :
    (∃ (m : ℤ) (k : ℕ), -q = (m : ℚ) / (p : ℚ) ^ k) ↔
      ∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / (p : ℚ) ^ k :=
  ⟨fun ⟨m, k, h⟩ ↦ ⟨-m, k, by rw [show q = -(-q) by ring, h, Int.cast_neg, neg_div]⟩,
    fun ⟨m, k, h⟩ ↦ ⟨-m, k, by rw [h, Int.cast_neg, neg_div]⟩⟩

@[simp] lemma neg_mem_browkinSetJ_iff {p : ℕ} {q : ℚ} : -q ∈ browkinSetJ p ↔ q ∈ browkinSetJ p := by
  simp only [mem_browkinSetJ_iff, neg_mem_zInvP_iff]; constructor <;>
    rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by linarith, by linarith⟩

@[simp] lemma neg_mem_browkinSetK_iff {p : ℕ} {q : ℚ} : -q ∈ browkinSetK p ↔ q ∈ browkinSetK p := by
  simp only [mem_browkinSetK_iff, neg_mem_zInvP_iff]; constructor <;>
    rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by linarith, by linarith⟩

@[simp] lemma intCast_mem_browkinSetJ_iff {p : ℕ} {c : ℤ} :
    (c : ℚ) ∈ browkinSetJ p ↔ c ∈ balancedDigitSet p := by
  simp only [mem_browkinSetJ_iff, mem_balancedDigitSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨c, 0, by simp⟩, h⟩⟩

/-- Multiplying an element of $K_p$ by $p > 0$ lands in $J_p$. -/
theorem mul_p_mem_browkinSetJ_of_mem_browkinSetK {p : ℕ} (hp : 0 < p) {q : ℚ}
    (hq : q ∈ browkinSetK p) : (p : ℚ) * q ∈ browkinSetJ p := by
  rcases hq with ⟨⟨m, k, rfl⟩, hlo, hhi⟩
  have hpq : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  exact ⟨⟨(p : ℤ) * m, k, by push_cast; ring⟩, by nlinarith, by nlinarith⟩

/-- Dividing an element of $J_p$ by $p > 0$ lands in $K_p$. -/
theorem div_p_mem_browkinSetK_of_mem_browkinSetJ {p : ℕ} (hp : 0 < p) {q : ℚ}
    (hq : q ∈ browkinSetJ p) : q / (p : ℚ) ∈ browkinSetK p := by
  rcases hq with ⟨⟨m, k, rfl⟩, hlo, hhi⟩
  have hpq : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  exact ⟨⟨m, k + 1, by rw [div_div, pow_succ]⟩, (lt_div_iff₀ hpq).mpr (by linarith),
    (div_lt_iff₀ hpq).mpr (by linarith)⟩

lemma abs_lt_of_mem_browkinSetJ {p : ℕ} {q : ℚ} (hq : q ∈ browkinSetJ p) : |q| < (p : ℚ) / 2 :=
  abs_lt.mpr ⟨by linarith [hq.2.1], hq.2.2⟩

lemma abs_lt_of_mem_browkinSetK {p : ℕ} {q : ℚ} (hq : q ∈ browkinSetK p) : |q| < 1 / 2 :=
  abs_lt.mpr ⟨by linarith [hq.2.1], hq.2.2⟩

end BalancedDigitSets

/-! ### Separation lemmas on $K_p$ and $J_p$ -/

section BrowkinSeparation

variable {p : ℕ} [hp : Fact p.Prime]

private lemma norm_le_inv_p_of_norm_lt_one {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hne
  · rw [norm_zero]; positivity
  · rw [Padic.norm_eq_zpow_neg_valuation hne] at hx ⊢
    have h1p : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
    have hlt : -x.valuation < 0 := (zpow_lt_zpow_iff_right₀ h1p).mp (by simpa using hx)
    simpa using (zpow_le_zpow_iff_right₀ h1p).mpr (show -x.valuation ≤ -1 by omega)

/-- Separation on $K_p$: any two elements $q_1, q_2 \in K_p$ with $\|q_1 - q_2\|_p \le 1$ are
equal. -/
theorem eq_of_mem_browkinSetK_of_norm_sub_le_one {q₁ q₂ : ℚ}
    (hq₁ : q₁ ∈ browkinSetK p) (hq₂ : q₂ ∈ browkinSetK p)
    (h : ‖(q₁ : ℚ_[p]) - (q₂ : ℚ_[p])‖ ≤ 1) : q₁ = q₂ := by
  rcases hq₁ with ⟨⟨m₁, k₁, rfl⟩, hlo₁, hhi₁⟩
  rcases hq₂ with ⟨⟨m₂, k₂, rfl⟩, hlo₂, hhi₂⟩
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.out.pos
  set k := max k₁ k₂
  set m : ℤ := m₁ * (p : ℤ) ^ (k - k₁) - m₂ * (p : ℤ) ^ (k - k₂)
  have hlift (a : ℤ) (j : ℕ) (hj : j ≤ k) :
      (a : ℚ) / (p : ℚ) ^ j = ((a * (p : ℤ) ^ (k - j) : ℤ) : ℚ) / (p : ℚ) ^ k := by
    calc (a : ℚ) / (p : ℚ) ^ j
        = (a : ℚ) * (p : ℚ) ^ (k - j) / ((p : ℚ) ^ j * (p : ℚ) ^ (k - j)) :=
          (mul_div_mul_right _ _ (pow_ne_zero _ hp_pos.ne')).symm
      _ = ((a * (p : ℤ) ^ (k - j) : ℤ) : ℚ) / (p : ℚ) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hj]; push_cast; rfl
  have hdiff : (m₁ : ℚ) / (p : ℚ) ^ k₁ - (m₂ : ℚ) / (p : ℚ) ^ k₂ = (m : ℚ) / (p : ℚ) ^ k := by
    rw [hlift m₁ k₁ (le_max_left _ _), hlift m₂ k₂ (le_max_right _ _), ← sub_div]; simp [m]
  have hcast : (((m₁ : ℚ) / (p : ℚ) ^ k₁ : ℚ) : ℚ_[p]) -
      (((m₂ : ℚ) / (p : ℚ) ^ k₂ : ℚ) : ℚ_[p]) = (m : ℚ_[p]) / (p : ℚ_[p]) ^ k := by
    rw [← Rat.cast_sub, hdiff]; push_cast; rfl
  rw [hcast, norm_div, Padic.norm_p_pow] at h
  have hm_norm : ‖(m : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    simpa using (div_le_iff₀ (zpow_pos (Nat.cast_pos.mpr hp.out.pos) _)).mp h
  have hdvd : ((p : ℤ) ^ k) ∣ m := by
    simpa [Nat.cast_pow] using (Padic.norm_int_le_pow_iff_dvd m k).mp hm_norm
  have hm_abs : |m| < (p : ℤ) ^ k := by
    have hq_abs : |(m : ℚ) / (p : ℚ) ^ k| < 1 := by
      rw [← hdiff, abs_lt]; constructor <;> linarith
    rw [abs_div, abs_of_pos (pow_pos hp_pos k), div_lt_one (pow_pos hp_pos k)] at hq_abs
    exact_mod_cast hq_abs
  have hm_zero : m = 0 := eq_zero_of_dvd_of_abs_lt hdvd hm_abs
  exact sub_eq_zero.mp (by rw [hdiff, hm_zero, Int.cast_zero, zero_div])

/-- Distinct elements of $K_p$ have $p$-adic distance strictly greater than $1$. -/
theorem one_lt_norm_sub_of_mem_browkinSetK {q₁ q₂ : ℚ}
    (hq₁ : q₁ ∈ browkinSetK p) (hq₂ : q₂ ∈ browkinSetK p) (hne : q₁ ≠ q₂) :
    1 < ‖(q₁ : ℚ_[p]) - (q₂ : ℚ_[p])‖ :=
  by_contra fun hle ↦ hne (eq_of_mem_browkinSetK_of_norm_sub_le_one hq₁ hq₂ (le_of_not_gt hle))

/-- Distinct elements $q_1, q_2 \in K_p$ satisfy $v_p(q_1 - q_2) < 0$. -/
theorem valuation_sub_neg_of_mem_browkinSetK {q₁ q₂ : ℚ}
    (hq₁ : q₁ ∈ browkinSetK p) (hq₂ : q₂ ∈ browkinSetK p) (hne : q₁ ≠ q₂) :
    ((q₁ : ℚ_[p]) - (q₂ : ℚ_[p])).valuation < 0 := by
  have hnorm := one_lt_norm_sub_of_mem_browkinSetK (p := p) hq₁ hq₂ hne
  by_contra hge
  linarith [(Padic.norm_le_one_iff_val_nonneg _).mpr (not_lt.mp hge)]

/-- Any nonzero element $q \in K_p$ satisfies $\|q\|_p > 1$. -/
theorem one_lt_norm_of_mem_browkinSetK {q : ℚ} (hq : q ∈ browkinSetK p) (hne : q ≠ 0) :
    1 < ‖(q : ℚ_[p])‖ := by
  simpa using one_lt_norm_sub_of_mem_browkinSetK (p := p) hq zero_mem_browkinSetK hne

/-- Any nonzero element $q \in K_p$ satisfies $v_p(q) < 0$. -/
theorem valuation_neg_of_mem_browkinSetK {q : ℚ} (hq : q ∈ browkinSetK p) (hne : q ≠ 0) :
    (q : ℚ_[p]).valuation < 0 := by
  simpa using valuation_sub_neg_of_mem_browkinSetK (p := p) hq zero_mem_browkinSetK hne

/-- Bedocchi's separation lemma on $J_p$: any two elements $q_1, q_2 \in J_p$ satisfying
$\|q_1 - q_2\|_p < 1$ are equal. -/
theorem eq_of_mem_browkinSetJ_of_norm_sub_lt_one {q₁ q₂ : ℚ}
    (hq₁ : q₁ ∈ browkinSetJ p) (hq₂ : q₂ ∈ browkinSetJ p)
    (h : ‖(q₁ : ℚ_[p]) - (q₂ : ℚ_[p])‖ < 1) : q₁ = q₂ := by
  have hle : ‖((q₁ / (p : ℚ) : ℚ) : ℚ_[p]) - ((q₂ / (p : ℚ) : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [show ((q₁ / (p : ℚ) : ℚ) : ℚ_[p]) - ((q₂ / (p : ℚ) : ℚ) : ℚ_[p]) =
      ((q₁ : ℚ_[p]) - (q₂ : ℚ_[p])) / (p : ℚ_[p]) by push_cast; ring,
      norm_div, Padic.norm_p, div_le_one (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos))]
    exact norm_le_inv_p_of_norm_lt_one h
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mp
    (eq_of_mem_browkinSetK_of_norm_sub_le_one
      (div_p_mem_browkinSetK_of_mem_browkinSetJ hp.out.pos hq₁)
      (div_p_mem_browkinSetK_of_mem_browkinSetJ hp.out.pos hq₂) hle)

/-- Distinct elements of $J_p$ have $p$-adic distance at least $1$. -/
theorem one_le_norm_sub_of_mem_browkinSetJ {q₁ q₂ : ℚ}
    (hq₁ : q₁ ∈ browkinSetJ p) (hq₂ : q₂ ∈ browkinSetJ p) (hne : q₁ ≠ q₂) :
    1 ≤ ‖(q₁ : ℚ_[p]) - (q₂ : ℚ_[p])‖ :=
  by_contra fun hlt ↦ hne (eq_of_mem_browkinSetJ_of_norm_sub_lt_one hq₁ hq₂ (lt_of_not_ge hlt))

/-- Distinct elements $q_1, q_2 \in J_p$ satisfy $v_p(q_1 - q_2) \le 0$. -/
theorem valuation_sub_nonpos_of_mem_browkinSetJ {q₁ q₂ : ℚ}
    (hq₁ : q₁ ∈ browkinSetJ p) (hq₂ : q₂ ∈ browkinSetJ p) (hne : q₁ ≠ q₂) :
    ((q₁ : ℚ_[p]) - (q₂ : ℚ_[p])).valuation ≤ 0 := by
  have hnorm := one_le_norm_sub_of_mem_browkinSetJ (p := p) hq₁ hq₂ hne
  have hne' : (q₁ : ℚ_[p]) - (q₂ : ℚ_[p]) ≠ 0 :=
    fun h0 ↦ hne (Rat.cast_injective (α := ℚ_[p]) (sub_eq_zero.mp h0))
  rw [Padic.norm_eq_zpow_neg_valuation hne'] at hnorm
  have h1p : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have h0 : (0 : ℤ) ≤ -((q₁ : ℚ_[p]) - (q₂ : ℚ_[p])).valuation :=
    (zpow_le_zpow_iff_right₀ h1p).mp (by rw [zpow_zero]; exact hnorm)
  omega

/-- Any nonzero element $q \in J_p$ satisfies $\|q\|_p \ge 1$. -/
theorem one_le_norm_of_mem_browkinSetJ {q : ℚ} (hq : q ∈ browkinSetJ p) (hne : q ≠ 0) :
    1 ≤ ‖(q : ℚ_[p])‖ := by
  simpa using one_le_norm_sub_of_mem_browkinSetJ (p := p) hq (zero_mem_browkinSetJ hp.out.pos) hne

/-- Any nonzero element $q \in J_p$ satisfies $v_p(q) \le 0$. -/
theorem valuation_nonpos_of_mem_browkinSetJ {q : ℚ} (hq : q ∈ browkinSetJ p) (hne : q ≠ 0) :
    (q : ℚ_[p]).valuation ≤ 0 := by
  have h0 := zero_mem_browkinSetJ hp.out.pos
  simpa using valuation_sub_nonpos_of_mem_browkinSetJ (p := p) hq h0 hne

end BrowkinSeparation

end PaperLib.Padic

/-! ### Balanced integer approximations of $p$-adic integers -/

namespace PaperLib.PadicInt

section BalancedAppr

/-- The unique balanced integer representative of $z \in \mathbb{Z}_p$ modulo $p^n$ lying in
$(-p^n / 2, p^n / 2]$. -/
noncomputable def balancedAppr (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) (n : ℕ) : ℤ :=
  if 2 * z.appr n ≤ p ^ n then (z.appr n : ℤ) else (z.appr n : ℤ) - (p ^ n : ℤ)

variable {p : ℕ} [hp : Fact p.Prime]

lemma balancedAppr_def (z : ℤ_[p]) (n : ℕ) :
    balancedAppr p z n =
      if 2 * z.appr n ≤ p ^ n then (z.appr n : ℤ) else (z.appr n : ℤ) - (p ^ n : ℤ) := by rfl

@[simp] lemma balancedAppr_zero_right (z : ℤ_[p]) : balancedAppr p z 0 = 0 := by
  have h0 : z.appr 0 = 0 := Nat.lt_one_iff.mp (by simpa using PadicInt.appr_lt z 0)
  simp [balancedAppr_def, h0]

lemma neg_pow_lt_two_mul_balancedAppr (z : ℤ_[p]) (n : ℕ) :
    -((p : ℤ) ^ n) < 2 * balancedAppr p z n := by
  rw [balancedAppr_def]
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (Nat.cast_pos.mpr hp.out.pos) n
  split_ifs with h
  · omega
  · have h' : (p : ℤ) ^ n < 2 * (z.appr n : ℤ) := by exact_mod_cast not_le.mp h
    omega

lemma two_mul_balancedAppr_le_pow (z : ℤ_[p]) (n : ℕ) :
    2 * balancedAppr p z n ≤ (p : ℤ) ^ n := by
  rw [balancedAppr_def]
  have hlt : (z.appr n : ℤ) < (p : ℤ) ^ n := by exact_mod_cast PadicInt.appr_lt z n
  split_ifs with h
  · have h' : 2 * (z.appr n : ℤ) ≤ (p : ℤ) ^ n := by exact_mod_cast h
    omega
  · omega

/-- `z - (balancedAppr p z n : ℤ_[p])` lies in the ideal generated by `p ^ n`. -/
theorem sub_balancedAppr_mem_span_pow (z : ℤ_[p]) (n : ℕ) :
    z - (balancedAppr p z n : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  have hspec := PadicInt.appr_spec n z
  rw [balancedAppr_def]
  split_ifs with h
  · simpa using hspec
  · rw [show z - (((z.appr n : ℤ) - (p ^ n : ℤ) : ℤ) : ℤ_[p]) =
      (z - (z.appr n : ℤ_[p])) + (p : ℤ_[p]) ^ n by push_cast; ring]
    exact Ideal.add_mem _ hspec (Ideal.subset_span rfl)

/-- The balanced approximation satisfies `‖z - (balancedAppr p z n : ℤ_[p])‖ ≤ p ^ (-n)`. -/
theorem norm_sub_balancedAppr_le (z : ℤ_[p]) (n : ℕ) :
    ‖z - (balancedAppr p z n : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) :=
  (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr (sub_balancedAppr_mem_span_pow z n)

/-- For an odd prime $p$, `2 * |balancedAppr p z n| < p ^ n`. -/
theorem two_mul_abs_balancedAppr_lt (hp2 : p ≠ 2) (z : ℤ_[p]) (n : ℕ) :
    2 * |balancedAppr p z n| < (p : ℤ) ^ n := by
  have hlo := neg_pow_lt_two_mul_balancedAppr z n
  have hhi := two_mul_balancedAppr_le_pow z n
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := by exact_mod_cast (hp.out.odd_of_ne_two hp2).pow (n := n)
  rcases le_or_gt 0 (balancedAppr p z n) with h0 | h0 <;>
    [rw [abs_of_nonneg h0]; rw [abs_of_neg h0]] <;> omega

/-- For an odd prime $p$, `|(balancedAppr p z n : ℚ)| < p ^ n / 2`. -/
theorem abs_balancedAppr_lt_pow_div_two (hp2 : p ≠ 2) (z : ℤ_[p]) (n : ℕ) :
    |(balancedAppr p z n : ℚ)| < (p : ℚ) ^ n / 2 := by
  have h : 2 * |(balancedAppr p z n : ℚ)| < (p : ℚ) ^ n := by
    exact_mod_cast two_mul_abs_balancedAppr_lt hp2 z n
  linarith

/-- Uniqueness of the balanced approximation modulo $p^n$: any integer $m \in (-p^n/2, p^n/2]$
satisfying $\|z - m\|_p \le p^{-n}$ equals `balancedAppr p z n`. -/
theorem balancedAppr_eq_of_norm_sub_le {z : ℤ_[p]} {n : ℕ} {m : ℤ}
    (hlo : -((p : ℤ) ^ n) < 2 * m) (hhi : 2 * m ≤ (p : ℤ) ^ n)
    (hnorm : ‖z - (m : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) : balancedAppr p z n = m := by
  have hsub_norm : ‖((balancedAppr p z n - m : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [show ((balancedAppr p z n - m : ℤ) : ℤ_[p]) =
      (z - (m : ℤ_[p])) + -(z - (balancedAppr p z n : ℤ_[p])) by push_cast; ring]
    exact (PadicInt.nonarchimedean _ _).trans
      (max_le hnorm (by rw [norm_neg]; exact norm_sub_balancedAppr_le z n))
  have hdvd : (p : ℤ) ^ n ∣ balancedAppr p z n - m := by
    simpa [Nat.cast_pow] using
      (PadicInt.norm_int_le_pow_iff_dvd (k := balancedAppr p z n - m) (n := n)).mp hsub_norm
  have hlo' := neg_pow_lt_two_mul_balancedAppr z n
  have hhi' := two_mul_balancedAppr_le_pow z n
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_abs_lt hdvd (abs_lt.mpr ⟨by omega, by omega⟩))

@[simp] lemma balancedAppr_zero (n : ℕ) : balancedAppr p (0 : ℤ_[p]) n = 0 := by
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (Nat.cast_pos.mpr hp.out.pos) n
  exact balancedAppr_eq_of_norm_sub_le (by omega) (by omega)
    (by rw [Int.cast_zero, sub_zero, norm_zero]; exact zpow_nonneg (Nat.cast_nonneg p) _)

/-- For an odd prime $p$, `balancedAppr p` is odd in $z$. -/
theorem balancedAppr_neg (hp2 : p ≠ 2) (z : ℤ_[p]) (n : ℕ) :
    balancedAppr p (-z) n = -balancedAppr p z n := by
  have h2 : |2 * balancedAppr p z n| < (p : ℤ) ^ n := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    exact two_mul_abs_balancedAppr_lt hp2 z n
  refine balancedAppr_eq_of_norm_sub_le (by linarith [(abs_lt.mp h2).2])
    (by linarith [(abs_lt.mp h2).1]) ?_
  rw [show -z - ((-balancedAppr p z n : ℤ) : ℤ_[p]) = -(z - (balancedAppr p z n : ℤ_[p])) by
    push_cast; ring, norm_neg]
  exact norm_sub_balancedAppr_le z n

/-- For an odd prime $p$, the first balanced approximation lies in
`PaperLib.Padic.balancedDigitSet p`. -/
theorem balancedAppr_one_mem_balancedDigitSet (hp2 : p ≠ 2) (z : ℤ_[p]) :
    balancedAppr p z 1 ∈ Padic.balancedDigitSet p := by
  rw [Padic.mem_balancedDigitSet_iff_two_mul_abs_lt]
  simpa using two_mul_abs_balancedAppr_lt hp2 z 1

end BalancedAppr

end PaperLib.PadicInt

/-! ### Pole order, shifted $p$-adic integer, and Browkin floor functions -/

namespace PaperLib.Padic

section PoleOrderAndShiftedInt

/-- The pole order $\max(0, -v_p(x))$ of a $p$-adic number $x \in \mathbb{Q}_p$, vanishing at
$x = 0$ and on $\mathbb{Z}_p$. -/
noncomputable def poleOrder (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℕ :=
  Int.toNat (-x.valuation)

private lemma norm_mul_pow_poleOrder_le_one (p : ℕ) [hp : Fact p.Prime] (x : ℚ_[p]) :
    ‖x * (p : ℚ_[p]) ^ (poleOrder p x)‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    have hexp : -x.valuation + -(poleOrder p x : ℤ) ≤ 0 := by
      change -x.valuation + -(Int.toNat (-x.valuation) : ℤ) ≤ 0
      have := Int.self_le_toNat (-x.valuation); omega
    simpa using (zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).mpr hexp

/-- The shifted $p$-adic integer $p^{k} x \in \mathbb{Z}_p$ where $k$ is `poleOrder p x`. -/
noncomputable def shiftedInt (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℤ_[p] :=
  ⟨x * (p : ℚ_[p]) ^ (poleOrder p x), norm_mul_pow_poleOrder_le_one p x⟩

variable {p : ℕ} [hp : Fact p.Prime]

lemma poleOrder_def (x : ℚ_[p]) : poleOrder p x = Int.toNat (-x.valuation) := by rfl

@[simp] lemma poleOrder_zero : poleOrder p (0 : ℚ_[p]) = 0 := by
  simp [poleOrder_def, Padic.valuation_zero]

/-- The pole order of $x \in \mathbb{Q}_p$ vanishes if and only if $\|x\|_p \le 1$. -/
theorem poleOrder_eq_zero_iff {x : ℚ_[p]} : poleOrder p x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [poleOrder_def, Int.toNat_eq_zero, Padic.norm_le_one_iff_val_nonneg]; omega

/-- The pole order of $x \in \mathbb{Q}_p$ is strictly positive if and only if $\|x\|_p > 1$. -/
theorem poleOrder_pos_iff {x : ℚ_[p]} : 0 < poleOrder p x ↔ 1 < ‖x‖ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, poleOrder_eq_zero_iff, not_le]

@[simp] lemma poleOrder_neg (x : ℚ_[p]) : poleOrder p (-x) = poleOrder p x := by
  rw [poleOrder_def, poleOrder_def]
  by_cases hx : x = 0
  · simp [hx]
  · have hnorm : ‖-x‖ = ‖x‖ := norm_neg x
    rw [Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx),
      Padic.norm_eq_zpow_neg_valuation hx] at hnorm
    rw [(zpow_right_strictMono₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).injective hnorm]

lemma coe_shiftedInt (x : ℚ_[p]) :
    (shiftedInt p x : ℚ_[p]) = x * (p : ℚ_[p]) ^ (poleOrder p x) := by rfl

/-- Every $x \in \mathbb{Q}_p$ factors as `shiftedInt p x / p ^ poleOrder p x`. -/
theorem eq_shiftedInt_div_pow (x : ℚ_[p]) :
    x = (shiftedInt p x : ℚ_[p]) / (p : ℚ_[p]) ^ (poleOrder p x) := by
  rw [coe_shiftedInt, mul_div_cancel_right₀ _
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))]

@[simp] lemma shiftedInt_zero : shiftedInt p (0 : ℚ_[p]) = 0 := by
  apply Subtype.ext; simp [coe_shiftedInt]

@[simp] lemma shiftedInt_neg (x : ℚ_[p]) : shiftedInt p (-x) = -shiftedInt p x := by
  apply Subtype.ext; simp [coe_shiftedInt, poleOrder_neg]

end PoleOrderAndShiftedInt

/-! ### Browkin floor functions $s$, $t$, and $\tilde{t}$ -/

section BrowkinFloorFunctions

/-- Browkin's first floor function $s : \mathbb{Q}_p \to \mathbb{Q}$, returning the balanced
truncation of the $p$-adic expansion through the degree-$0$ term. -/
noncomputable def browkinS (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ :=
  (PadicInt.balancedAppr p (shiftedInt p x) (poleOrder p x + 1) : ℚ) / (p : ℚ) ^ (poleOrder p x)

/-- Browkin's second floor function $t : \mathbb{Q}_p \to \mathbb{Q}$, returning the balanced
principal part (terms of strictly negative valuation) of the $p$-adic expansion. -/
noncomputable def browkinT (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ :=
  (PadicInt.balancedAppr p (shiftedInt p x) (poleOrder p x) : ℚ) / (p : ℚ) ^ (poleOrder p x)

/-- Browkin's sign-modified second floor function
$\tilde{t}(x) = t(x) - \mathrm{sign}(t(x)) : \mathbb{Q}_p \to \mathbb{Q}$. -/
noncomputable def browkinTMod (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ :=
  browkinT p x - (SignType.sign (browkinT p x) : ℚ)

variable {p : ℕ} [hp : Fact p.Prime]

lemma browkinS_def (x : ℚ_[p]) :
    browkinS p x = (PadicInt.balancedAppr p (shiftedInt p x) (poleOrder p x + 1) : ℚ) /
      (p : ℚ) ^ (poleOrder p x) := by rfl

lemma browkinT_def (x : ℚ_[p]) :
    browkinT p x = (PadicInt.balancedAppr p (shiftedInt p x) (poleOrder p x) : ℚ) /
      (p : ℚ) ^ (poleOrder p x) := by rfl

lemma browkinTMod_def (x : ℚ_[p]) :
    browkinTMod p x = browkinT p x - (SignType.sign (browkinT p x) : ℚ) := by rfl

@[simp] lemma browkinS_zero : browkinS p (0 : ℚ_[p]) = 0 := by simp [browkinS_def]

@[simp] lemma browkinT_zero : browkinT p (0 : ℚ_[p]) = 0 := by simp [browkinT_def]

@[simp] lemma browkinTMod_zero : browkinTMod p (0 : ℚ_[p]) = 0 := by simp [browkinTMod_def]

/-- If $\|x\|_p < 1$, then $s(x) = 0$. -/
theorem browkinS_eq_zero_of_norm_lt_one {x : ℚ_[p]} (hx : ‖x‖ < 1) : browkinS p x = 0 := by
  have hk : poleOrder p x = 0 := poleOrder_eq_zero_iff.mpr hx.le
  rw [browkinS_def, hk, pow_zero, div_one, zero_add]
  have hnorm : ‖shiftedInt p x - (0 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    rw [sub_zero, PadicInt.norm_def, coe_shiftedInt, hk, pow_zero, mul_one]
    simpa using norm_le_inv_p_of_norm_lt_one hx
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ 1 := pow_pos (Nat.cast_pos.mpr hp.out.pos) 1
  have happr : PadicInt.balancedAppr p (shiftedInt p x) 1 = 0 :=
    PadicInt.balancedAppr_eq_of_norm_sub_le (by omega) (by omega) (by simpa using hnorm)
  simp [happr]

/-- If $\|x\|_p \le 1$, then $t(x) = 0$. -/
theorem browkinT_eq_zero_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : browkinT p x = 0 := by
  simp [browkinT_def, poleOrder_eq_zero_iff.mpr hx]

/-- If $\|x\|_p \le 1$, then $\tilde{t}(x) = 0$. -/
theorem browkinTMod_eq_zero_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : browkinTMod p x = 0 := by
  simp [browkinTMod_def, browkinT_eq_zero_of_norm_le_one hx]

private lemma norm_sub_balancedAppr_div_pow_le (x : ℚ_[p]) (d : ℕ) :
    ‖x - (((PadicInt.balancedAppr p (shiftedInt p x) d : ℚ) /
      (p : ℚ) ^ (poleOrder p x) : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ ((poleOrder p x : ℤ) - d) := by
  set k := poleOrder p x; set z := shiftedInt p x; set m := PadicInt.balancedAppr p z d
  have hrew : x - (((m : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p]) =
      ((z : ℚ_[p]) - (m : ℚ_[p])) / (p : ℚ_[p]) ^ k := by
    calc x - (((m : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p])
        = (z : ℚ_[p]) / (p : ℚ_[p]) ^ k - (m : ℚ_[p]) / (p : ℚ_[p]) ^ k := by
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_natCast,
            ← eq_shiftedInt_div_pow x]
      _ = ((z : ℚ_[p]) - (m : ℚ_[p])) / (p : ℚ_[p]) ^ k := (sub_div _ _ _).symm
  rw [hrew, norm_div, Padic.norm_p_pow, div_le_iff₀ (zpow_pos (Nat.cast_pos.mpr hp.out.pos) _)]
  have hsub : ‖(z : ℚ_[p]) - (m : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(d : ℤ)) := by
    have hnorm := PadicInt.norm_sub_balancedAppr_le z d
    rwa [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast] at hnorm
  calc ‖(z : ℚ_[p]) - (m : ℚ_[p])‖
      ≤ (p : ℝ) ^ (-(d : ℤ)) := hsub
    _ = (p : ℝ) ^ ((k : ℤ) - d) * (p : ℝ) ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]; congr 1; omega

/-- For every $x \in \mathbb{Q}_p$, $\|x - s(x)\|_p \le p^{-1}$. -/
theorem norm_sub_browkinS_le_inv_p (x : ℚ_[p]) : ‖x - (browkinS p x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have h := norm_sub_balancedAppr_div_pow_le x (poleOrder p x + 1)
  rwa [show (poleOrder p x : ℤ) - ((poleOrder p x + 1 : ℕ) : ℤ) = -1 by omega, zpow_neg_one] at h

/-- For every $x \in \mathbb{Q}_p$, $\|x - s(x)\|_p < 1$. -/
theorem norm_sub_browkinS_lt_one (x : ℚ_[p]) : ‖x - (browkinS p x : ℚ_[p])‖ < 1 :=
  (norm_sub_browkinS_le_inv_p x).trans_lt
    (inv_lt_one_iff₀.mpr (Or.inr (Nat.one_lt_cast.mpr hp.out.one_lt)))

/-- For every $x \in \mathbb{Q}_p$, $\|x - t(x)\|_p \le 1$. -/
theorem norm_sub_browkinT_le_one (x : ℚ_[p]) : ‖x - (browkinT p x : ℚ_[p])‖ ≤ 1 := by
  simpa [browkinT_def] using norm_sub_balancedAppr_div_pow_le x (poleOrder p x)

/-- For every $x \in \mathbb{Q}_p$, $\|x - \tilde{t}(x)\|_p \le 1$. -/
theorem norm_sub_browkinTMod_le_one (x : ℚ_[p]) : ‖x - (browkinTMod p x : ℚ_[p])‖ ≤ 1 := by
  have hsign : ((SignType.sign (browkinT p x) : ℚ) : ℚ_[p]) =
      ((SignType.sign (browkinT p x) : ℤ) : ℚ_[p]) := by
    cases SignType.sign (browkinT p x) <;> simp
  rw [show x - (browkinTMod p x : ℚ_[p]) =
    (x - (browkinT p x : ℚ_[p])) + (((SignType.sign (browkinT p x) : ℤ) : ℚ_[p])) by
    rw [browkinTMod_def, Rat.cast_sub, hsign]; ring]
  exact (Padic.nonarchimedean _ _).trans
    (max_le (norm_sub_browkinT_le_one x) (Padic.norm_int_le_one _))

/-- For an odd prime $p$, $s(x)$ lies in $J_p$. -/
theorem browkinS_mem_browkinSetJ (hp2 : p ≠ 2) (x : ℚ_[p]) : browkinS p x ∈ browkinSetJ p := by
  have hlt := PadicInt.abs_balancedAppr_lt_pow_div_two hp2 (shiftedInt p x) (poleOrder p x + 1)
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ (poleOrder p x) := pow_pos (Nat.cast_pos.mpr hp.out.pos) _
  have habs : |browkinS p x| < (p : ℚ) / 2 := by
    rw [browkinS_def, abs_div, abs_of_pos hpow_pos, div_lt_iff₀ hpow_pos]
    calc |(PadicInt.balancedAppr p (shiftedInt p x) (poleOrder p x + 1) : ℚ)|
        < (p : ℚ) ^ (poleOrder p x + 1) / 2 := hlt
      _ = (p : ℚ) / 2 * (p : ℚ) ^ (poleOrder p x) := by rw [pow_succ]; ring
  exact ⟨⟨PadicInt.balancedAppr p (shiftedInt p x) (poleOrder p x + 1), poleOrder p x, rfl⟩,
    by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩

/-- For an odd prime $p$, $t(x)$ lies in $K_p$. -/
theorem browkinT_mem_browkinSetK (hp2 : p ≠ 2) (x : ℚ_[p]) : browkinT p x ∈ browkinSetK p := by
  have hlt := PadicInt.abs_balancedAppr_lt_pow_div_two hp2 (shiftedInt p x) (poleOrder p x)
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ (poleOrder p x) := pow_pos (Nat.cast_pos.mpr hp.out.pos) _
  have habs : |browkinT p x| < 1 / 2 := by
    rw [browkinT_def, abs_div, abs_of_pos hpow_pos, div_lt_iff₀ hpow_pos]
    simpa [one_div, inv_mul_eq_div] using hlt
  exact ⟨⟨PadicInt.balancedAppr p (shiftedInt p x) (poleOrder p x), poleOrder p x, rfl⟩,
    by linarith [(abs_lt.mp habs).1], (abs_lt.mp habs).2⟩

/-- For an odd prime $p$, $|s(x)| < p / 2$. -/
theorem abs_browkinS_lt (hp2 : p ≠ 2) (x : ℚ_[p]) : |browkinS p x| < (p : ℚ) / 2 :=
  abs_lt_of_mem_browkinSetJ (browkinS_mem_browkinSetJ hp2 x)

/-- For an odd prime $p$, $|t(x)| < 1 / 2$. -/
theorem abs_browkinT_lt_half (hp2 : p ≠ 2) (x : ℚ_[p]) : |browkinT p x| < 1 / 2 :=
  abs_lt_of_mem_browkinSetK (browkinT_mem_browkinSetK hp2 x)

/-- For an odd prime $p$, $s(x)$ is the unique element $q \in J_p$ satisfying $\|x - q\|_p < 1$. -/
theorem browkinS_eq_of_mem_browkinSetJ (hp2 : p ≠ 2) {x : ℚ_[p]} {q : ℚ}
    (hq : q ∈ browkinSetJ p) (h : ‖x - (q : ℚ_[p])‖ < 1) : browkinS p x = q := by
  refine eq_of_mem_browkinSetJ_of_norm_sub_lt_one (browkinS_mem_browkinSetJ hp2 x) hq ?_
  rw [show (browkinS p x : ℚ_[p]) - (q : ℚ_[p]) =
    (x - (q : ℚ_[p])) + -(x - (browkinS p x : ℚ_[p])) by ring]
  exact (Padic.nonarchimedean _ _).trans_lt
    (max_lt h (by rw [norm_neg]; exact norm_sub_browkinS_lt_one x))

/-- For an odd prime $p$, $t(x)$ is the unique element $q \in K_p$ satisfying
$\|x - q\|_p \le 1$. -/
theorem browkinT_eq_of_mem_browkinSetK (hp2 : p ≠ 2) {x : ℚ_[p]} {q : ℚ}
    (hq : q ∈ browkinSetK p) (h : ‖x - (q : ℚ_[p])‖ ≤ 1) : browkinT p x = q := by
  refine eq_of_mem_browkinSetK_of_norm_sub_le_one (browkinT_mem_browkinSetK hp2 x) hq ?_
  rw [show (browkinT p x : ℚ_[p]) - (q : ℚ_[p]) =
    (x - (q : ℚ_[p])) + -(x - (browkinT p x : ℚ_[p])) by ring]
  exact (Padic.nonarchimedean _ _).trans
    (max_le h (by rw [norm_neg]; exact norm_sub_browkinT_le_one x))

/-- For an odd prime $p$, $s$ restricts to the identity on $J_p$. -/
theorem browkinS_ratCast_of_mem_browkinSetJ (hp2 : p ≠ 2) {q : ℚ} (hq : q ∈ browkinSetJ p) :
    browkinS p (q : ℚ_[p]) = q :=
  browkinS_eq_of_mem_browkinSetJ hp2 hq (by simp)

/-- For an odd prime $p$, $t$ restricts to the identity on $K_p$. -/
theorem browkinT_ratCast_of_mem_browkinSetK (hp2 : p ≠ 2) {q : ℚ} (hq : q ∈ browkinSetK p) :
    browkinT p (q : ℚ_[p]) = q :=
  browkinT_eq_of_mem_browkinSetK hp2 hq (by simp)

/-- For an odd prime $p$, the range of $s : \mathbb{Q}_p \to \mathbb{Q}$ is $J_p$. -/
theorem range_browkinS (hp2 : p ≠ 2) : Set.range (browkinS p) = browkinSetJ p :=
  Set.ext fun q ↦ ⟨by rintro ⟨x, rfl⟩; exact browkinS_mem_browkinSetJ hp2 x,
    fun hq ↦ ⟨(q : ℚ_[p]), browkinS_ratCast_of_mem_browkinSetJ hp2 hq⟩⟩

/-- For an odd prime $p$, the range of $t : \mathbb{Q}_p \to \mathbb{Q}$ is $K_p$. -/
theorem range_browkinT (hp2 : p ≠ 2) : Set.range (browkinT p) = browkinSetK p :=
  Set.ext fun q ↦ ⟨by rintro ⟨x, rfl⟩; exact browkinT_mem_browkinSetK hp2 x,
    fun hq ↦ ⟨(q : ℚ_[p]), browkinT_ratCast_of_mem_browkinSetK hp2 hq⟩⟩

/-- If $\|x\|_p \ge 1$, then $\|s(x)\|_p = \|x\|_p$. -/
theorem norm_browkinS_eq_of_one_le {x : ℚ_[p]} (hx : 1 ≤ ‖x‖) : ‖(browkinS p x : ℚ_[p])‖ = ‖x‖ :=
  Padic.norm_eq_of_norm_sub_lt_right <| by
    rw [norm_sub_rev]; exact (norm_sub_browkinS_lt_one x).trans_le hx

/-- If $\|x\|_p > 1$, then $\|t(x)\|_p = \|x\|_p$. -/
theorem norm_browkinT_eq_of_one_lt {x : ℚ_[p]} (hx : 1 < ‖x‖) : ‖(browkinT p x : ℚ_[p])‖ = ‖x‖ :=
  Padic.norm_eq_of_norm_sub_lt_right <| by
    rw [norm_sub_rev]; exact (norm_sub_browkinT_le_one x).trans_lt hx

/-- If $\|x\|_p > 1$, then $\|\tilde{t}(x)\|_p = \|x\|_p$. -/
theorem norm_browkinTMod_eq_of_one_lt {x : ℚ_[p]} (hx : 1 < ‖x‖) :
    ‖(browkinTMod p x : ℚ_[p])‖ = ‖x‖ :=
  Padic.norm_eq_of_norm_sub_lt_right <| by
    rw [norm_sub_rev]; exact (norm_sub_browkinTMod_le_one x).trans_lt hx

/-- $s(x) \ne 0$ if and only if $\|x\|_p \ge 1$. -/
theorem browkinS_ne_zero_iff {x : ℚ_[p]} : browkinS p x ≠ 0 ↔ 1 ≤ ‖x‖ :=
  ⟨fun hne ↦ by_contra fun hlt ↦ hne (browkinS_eq_zero_of_norm_lt_one (lt_of_not_ge hlt)),
    fun hle h0 ↦ by have h := norm_browkinS_eq_of_one_le hle; simp [h0] at h; linarith⟩

/-- $t(x) \ne 0$ if and only if $\|x\|_p > 1$. -/
theorem browkinT_ne_zero_iff {x : ℚ_[p]} : browkinT p x ≠ 0 ↔ 1 < ‖x‖ :=
  ⟨fun hne ↦ by_contra fun hle ↦ hne (browkinT_eq_zero_of_norm_le_one (le_of_not_gt hle)),
    fun hlt h0 ↦ by have h := norm_browkinT_eq_of_one_lt hlt; simp [h0] at h; linarith⟩

/-- $\tilde{t}(x) \ne 0$ if and only if $\|x\|_p > 1$. -/
theorem browkinTMod_ne_zero_iff {x : ℚ_[p]} : browkinTMod p x ≠ 0 ↔ 1 < ‖x‖ :=
  ⟨fun hne ↦ by_contra fun hle ↦ hne (browkinTMod_eq_zero_of_norm_le_one (le_of_not_gt hle)),
    fun hlt h0 ↦ by have h := norm_browkinTMod_eq_of_one_lt hlt; simp [h0] at h; linarith⟩

private lemma abs_sub_sign_eq {q : ℚ} (hq : q ≠ 0) (hlt : |q| < 1 / 2) :
    |q - (SignType.sign q : ℚ)| = 1 - |q| := by
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · rw [sign_neg hneg, SignType.coe_neg_one]; rw [abs_of_neg hneg] at hlt ⊢
    rw [abs_of_pos (by linarith)]; ring
  · rw [sign_pos hpos, SignType.coe_one]; rw [abs_of_pos hpos] at hlt ⊢
    rw [abs_of_neg (by linarith)]; ring

/-- For an odd prime $p$ and $\|x\|_p > 1$, $1/2 < |\tilde{t}(x)|$. -/
theorem half_lt_abs_browkinTMod (hp2 : p ≠ 2) {x : ℚ_[p]} (hx : 1 < ‖x‖) :
    1 / 2 < |browkinTMod p x| := by
  have hlt := abs_browkinT_lt_half hp2 x
  rw [browkinTMod_def, abs_sub_sign_eq (browkinT_ne_zero_iff.mpr hx) hlt]; linarith

/-- For an odd prime $p$ and any $x \in \mathbb{Q}_p$, $|\tilde{t}(x)| < 1$. -/
theorem abs_browkinTMod_lt_one (hp2 : p ≠ 2) (x : ℚ_[p]) : |browkinTMod p x| < 1 := by
  by_cases h0 : browkinT p x = 0
  · simp [browkinTMod_def, h0]
  · rw [browkinTMod_def, abs_sub_sign_eq h0 (abs_browkinT_lt_half hp2 x)]
    linarith [abs_pos.mpr h0]

/-- For every $x \in \mathbb{Q}_p$, $\|s(x) - t(x)\|_p \le 1$. -/
theorem norm_browkinS_sub_browkinT_le_one (x : ℚ_[p]) :
    ‖(browkinS p x : ℚ_[p]) - (browkinT p x : ℚ_[p])‖ ≤ 1 := by
  rw [show (browkinS p x : ℚ_[p]) - (browkinT p x : ℚ_[p]) =
    (x - (browkinT p x : ℚ_[p])) + -(x - (browkinS p x : ℚ_[p])) by ring]
  exact (Padic.nonarchimedean _ _).trans
    (max_le (norm_sub_browkinT_le_one x) (by rw [norm_neg]; exact (norm_sub_browkinS_lt_one x).le))

/-- For an odd prime $p$ and any $x \in \mathbb{Q}_p$, $s(x) - t(x)$ is a balanced integer digit
in `balancedDigitSet p`. -/
theorem browkinS_sub_browkinT_mem_balancedDigitSet (hp2 : p ≠ 2) (x : ℚ_[p]) :
    ∃ c ∈ balancedDigitSet p, browkinS p x = browkinT p x + (c : ℚ) := by
  let z' : ℤ_[p] := ⟨x - (browkinT p x : ℚ_[p]), norm_sub_browkinT_le_one x⟩
  let c : ℤ := PadicInt.balancedAppr p z' 1
  have hc : c ∈ balancedDigitSet p := PadicInt.balancedAppr_one_mem_balancedDigitSet hp2 z'
  refine ⟨c, hc, browkinS_eq_of_mem_browkinSetJ hp2 ?_ ?_⟩
  · rcases browkinT_mem_browkinSetK hp2 x with ⟨⟨m, k, hmk⟩, hlo, hhi⟩
    have hc_le : 2 * |(c : ℚ)| ≤ (p : ℚ) - 1 := by
      have h2 := mem_balancedDigitSet_iff_two_mul_abs_lt.mp hc
      obtain ⟨r, hr⟩ := hp.out.odd_of_ne_two hp2
      have h2' : 2 * |c| ≤ (p : ℤ) - 1 := by
        rcases le_or_gt 0 c with h0 | h0
        · rw [abs_of_nonneg h0] at h2 ⊢; omega
        · rw [abs_of_neg h0] at h2 ⊢; omega
      exact_mod_cast h2'
    have hcb := abs_le.mp (show |(c : ℚ)| ≤ ((p : ℚ) - 1) / 2 by linarith)
    refine ⟨⟨m + c * (p : ℤ) ^ k, k, ?_⟩, by linarith, by linarith⟩
    rw [hmk]; push_cast
    rw [add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
  · have hnorm : ‖z' - (c : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      simpa using PadicInt.norm_sub_balancedAppr_le z' 1
    have hlt : ‖z' - (c : ℤ_[p])‖ < 1 :=
      hnorm.trans_lt (inv_lt_one_iff₀.mpr (Or.inr (Nat.one_lt_cast.mpr hp.out.one_lt)))
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast] at hlt
    simpa [z', sub_sub] using hlt

/-- For an odd prime $p$, $s(-x) = -s(x)$. -/
theorem browkinS_neg (hp2 : p ≠ 2) (x : ℚ_[p]) : browkinS p (-x) = -browkinS p x := by
  refine browkinS_eq_of_mem_browkinSetJ hp2
    (neg_mem_browkinSetJ_iff.mpr (browkinS_mem_browkinSetJ hp2 x)) ?_
  rw [show -x - ((-browkinS p x : ℚ) : ℚ_[p]) = -(x - (browkinS p x : ℚ_[p])) by push_cast; ring,
    norm_neg]
  exact norm_sub_browkinS_lt_one x

/-- For an odd prime $p$, $t(-x) = -t(x)$. -/
theorem browkinT_neg (hp2 : p ≠ 2) (x : ℚ_[p]) : browkinT p (-x) = -browkinT p x := by
  refine browkinT_eq_of_mem_browkinSetK hp2
    (neg_mem_browkinSetK_iff.mpr (browkinT_mem_browkinSetK hp2 x)) ?_
  rw [show -x - ((-browkinT p x : ℚ) : ℚ_[p]) = -(x - (browkinT p x : ℚ_[p])) by push_cast; ring,
    norm_neg]
  exact norm_sub_browkinT_le_one x

/-- For an odd prime $p$, $\tilde{t}(-x) = -\tilde{t}(x)$. -/
theorem browkinTMod_neg (hp2 : p ≠ 2) (x : ℚ_[p]) : browkinTMod p (-x) = -browkinTMod p x := by
  rw [browkinTMod_def, browkinTMod_def, browkinT_neg hp2, Left.sign_neg, SignType.coe_neg]; ring

/-- For an odd prime $p$, $t$ is constant on unit balls: $\|x - y\|_p \le 1 \to t(x) = t(y)$. -/
theorem browkinT_eq_of_norm_sub_le_one (hp2 : p ≠ 2) {x y : ℚ_[p]} (h : ‖x - y‖ ≤ 1) :
    browkinT p x = browkinT p y := by
  refine browkinT_eq_of_mem_browkinSetK hp2 (browkinT_mem_browkinSetK hp2 y) ?_
  rw [show x - (browkinT p y : ℚ_[p]) = (x - y) + (y - (browkinT p y : ℚ_[p])) by ring]
  exact (Padic.nonarchimedean _ _).trans (max_le h (norm_sub_browkinT_le_one y))

/-- For an odd prime $p$, $t$ is invariant under integer translations: $t(x + m) = t(x)$. -/
theorem browkinT_add_intCast (hp2 : p ≠ 2) (x : ℚ_[p]) (m : ℤ) :
    browkinT p (x + (m : ℚ_[p])) = browkinT p x :=
  browkinT_eq_of_norm_sub_le_one hp2 (by simpa using Padic.norm_int_le_one (p := p) m)

/-- For an odd prime $p$, $s$ is constant on open unit balls: $\|x - y\|_p < 1 \to s(x) = s(y)$. -/
theorem browkinS_eq_of_norm_sub_lt_one (hp2 : p ≠ 2) {x y : ℚ_[p]} (h : ‖x - y‖ < 1) :
    browkinS p x = browkinS p y := by
  refine browkinS_eq_of_mem_browkinSetJ hp2 (browkinS_mem_browkinSetJ hp2 y) ?_
  rw [show x - (browkinS p y : ℚ_[p]) = (x - y) + (y - (browkinS p y : ℚ_[p])) by ring]
  exact (Padic.nonarchimedean _ _).trans_lt (max_lt h (norm_sub_browkinS_lt_one y))

/-- For an odd prime $p$ and balanced digit $c$, $\|x - c\|_p < 1 \implies s(x) = c$. -/
theorem browkinS_eq_intCast_of_norm_sub_lt_one (hp2 : p ≠ 2) {x : ℚ_[p]} {c : ℤ}
    (hc : c ∈ balancedDigitSet p) (h : ‖x - (c : ℚ_[p])‖ < 1) : browkinS p x = (c : ℚ) :=
  browkinS_eq_of_mem_browkinSetJ hp2 (intCast_mem_browkinSetJ_iff.mpr hc) (by simpa using h)

end BrowkinFloorFunctions

/-! ### Non-vacuity witnesses on $\mathbb{Q}_5$ -/

section Witnesses

/-- Non-vacuity and non-tautology witness for `balancedDigitSet` at $p = 5$. -/
private theorem balancedDigitSet_five_nonvacuity :
    (2 : ℤ) ∈ balancedDigitSet 5 ∧ (3 : ℤ) ∉ balancedDigitSet 5 := by
  constructor <;> rw [mem_balancedDigitSet_iff_two_mul_abs_lt] <;> norm_num

/-- Non-vacuity and strict-inclusion witness for `browkinSetJ` and `browkinSetK` at $p = 5$. -/
private theorem browkinSets_five_nonvacuity :
    (2 / 5 : ℚ) ∈ browkinSetK 5 ∧ (7 / 5 : ℚ) ∈ browkinSetJ 5 ∧
      (7 / 5 : ℚ) ∉ browkinSetK 5 ∧ (3 : ℚ) ∉ browkinSetJ 5 :=
  ⟨⟨⟨2, 1, by norm_num⟩, by norm_num, by norm_num⟩,
    ⟨⟨7, 1, by norm_num⟩, by norm_num, by norm_num⟩,
    fun h ↦ by linarith [h.2.2], fun h ↦ by linarith [h.2.2]⟩

/-- Concrete evaluation of $s, t, \tilde{t}$ on $7/5 \in \mathbb{Q}_5$ (non-vacuity witness). -/
private theorem browkinFloor_five_witness :
    ∃ _ : Fact (Nat.Prime 5), browkinS 5 ((7 / 5 : ℚ) : ℚ_[5]) = 7 / 5 ∧
      browkinT 5 ((7 / 5 : ℚ) : ℚ_[5]) = 2 / 5 ∧ browkinTMod 5 ((7 / 5 : ℚ) : ℚ_[5]) = -3 / 5 := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp2 : (5 : ℕ) ≠ 2 := by decide
  have hT : browkinT 5 ((7 / 5 : ℚ) : ℚ_[5]) = 2 / 5 :=
    browkinT_eq_of_mem_browkinSetK hp2 ⟨⟨2, 1, by norm_num⟩, by norm_num, by norm_num⟩ (by
      rw [show ((7 / 5 : ℚ) : ℚ_[5]) - ((2 / 5 : ℚ) : ℚ_[5]) = (1 : ℚ_[5]) by
        rw [← Rat.cast_sub]; norm_num, norm_one])
  refine ⟨h5,
    browkinS_ratCast_of_mem_browkinSetJ hp2 ⟨⟨7, 1, by norm_num⟩, by norm_num, by norm_num⟩, hT, ?_⟩
  rw [browkinTMod_def, hT, sign_pos (by norm_num : (0 : ℚ) < 2 / 5), SignType.coe_one]; norm_num

end Witnesses

end PaperLib.Padic
