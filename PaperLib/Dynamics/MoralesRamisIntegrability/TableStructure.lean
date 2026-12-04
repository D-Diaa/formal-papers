module

public import PaperLib.Dynamics.MoralesRamisIntegrability.KimuraTable

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Structural Properties, Duality, and Degree Classifications of the Morales–Ramis–Simó Table

This module develops (under standard Lean axioms) structural properties of the 18-family
Morales–Ramis–Simó arithmetic
table defined in `PaperLib.Dynamics.MoralesRamisIntegrability.KimuraTable`:

1. **Degree-Zero Exclusion and Universal Memberships**: exclusion of degree $k = 0$
   (`Dynamics.not_inMoralesRamisFieldTable_zero`, `Dynamics.not_inMoralesRamisTable_zero`,
   `Dynamics.not_inRealMoralesRamisTable_zero`) and universal membership of $\lambda = 0$ and
   $\lambda = 1$ for every nonzero integer degree $k \ne 0$
   (`Dynamics.inMoralesRamisFieldTable_zero_val`, `Dynamics.inMoralesRamisFieldTable_one_val`, and
   their real and complex specializations).
2. **Degree-Negation Duality and Discriminant Invariance**: invariance of the normalized
   Yoshida–Morales–Ramis discriminant $\Delta_{\mathrm{MR}}(k, \lambda) = (k + 2)^2 +
   8k(\lambda - 1)$ under $(k, \lambda) \mapsto (-k, 1 - \lambda)$
   (`Dynamics.moralesRamisDiscriminant_neg_one_sub`) and exact table duality
   (`Dynamics.inMoralesRamisFieldTable_neg_iff`, `Dynamics.inMoralesRamisTable_neg_iff`,
   `Dynamics.inRealMoralesRamisTable_neg_iff`).
3. **Imaginary-Part Exclusion, Sign Bounds, and Strict Shibayama Bounds**: vanishing imaginary part
   for $k \ne \pm 2$ (`Dynamics.im_eq_zero_of_inMoralesRamisTable`,
   `Dynamics.not_inMoralesRamisTable_of_im_ne_zero`), sharp sign bounds $\lambda \ge 0$ for
   $k > 0, k \ne 2$ (`Dynamics.nonneg_of_inRealMoralesRamisTable_of_pos`) and $\lambda \le 1$ for
   $k < 0, k \ne -2$ (`Dynamics.le_one_of_inRealMoralesRamisTable_of_neg`), strict positivity of
   the real discriminant (`Dynamics.moralesRamisDiscriminant_real_pos`), and the strict Shibayama
   inequality $-\frac{1}{8}(k + 2)^2 < (\lambda - 1)k$
   (`Dynamics.strict_shibayama_bound_of_inRealMoralesRamisTable`) with contrapositive exclusions.
4. **Explicit Special-Degree and General $|k| \ge 6$ Table Characterizations**: explicit
   classifications for $k = 1$, $k = \pm 3$, $k = -4$, $k = \pm 5$, and all integers $|k| > 5$
   (`Dynamics.inMoralesRamisFieldTable_one_iff`, `Dynamics.inMoralesRamisFieldTable_three_iff`,
   `Dynamics.inMoralesRamisFieldTable_neg_three_iff`,
   `Dynamics.inMoralesRamisFieldTable_neg_four_iff`,
   `Dynamics.inMoralesRamisFieldTable_five_iff`,
   `Dynamics.inMoralesRamisFieldTable_neg_five_iff`,
   `Dynamics.inMoralesRamisFieldTable_iff_of_five_lt_natAbs`, and real/complex specializations).

## Main declarations

- `Dynamics.not_inMoralesRamisFieldTable_zero`, `Dynamics.inMoralesRamisFieldTable_zero_val`,
  `Dynamics.inMoralesRamisFieldTable_one_val`: degree-zero exclusion and universal memberships
  $\lambda \in \{0, 1\}$.
- `Dynamics.moralesRamisDiscriminant_neg_one_sub`, `Dynamics.inMoralesRamisFieldTable_neg_iff`,
  `Dynamics.inMoralesRamisTable_neg_iff`, `Dynamics.inRealMoralesRamisTable_neg_iff`:
  degree-negation duality $(k, \lambda) \mapsto (-k, 1 - \lambda)$ and discriminant invariance.
- `Dynamics.im_eq_zero_of_inMoralesRamisTable`,
  `Dynamics.nonneg_of_inRealMoralesRamisTable_of_pos`,
  `Dynamics.le_one_of_inRealMoralesRamisTable_of_neg`,
  `Dynamics.moralesRamisDiscriminant_real_pos`,
  `Dynamics.strict_shibayama_bound_of_inRealMoralesRamisTable`: imaginary-part exclusion, sign
  bounds, strict discriminant positivity, and strict Shibayama bound for $k \ne \pm 2$.
- `Dynamics.inMoralesRamisFieldTable_one_iff`, `Dynamics.inMoralesRamisFieldTable_three_iff`,
  `Dynamics.inMoralesRamisFieldTable_neg_three_iff`,
  `Dynamics.inMoralesRamisFieldTable_neg_four_iff`,
  `Dynamics.inMoralesRamisFieldTable_five_iff`,
  `Dynamics.inMoralesRamisFieldTable_neg_five_iff`,
  `Dynamics.inMoralesRamisFieldTable_iff_of_five_lt_natAbs`: explicit classifications at
  $k \in \{1, \pm 3, -4, \pm 5\}$ and $|k| > 5$.
-/

@[expose] public section

namespace Dynamics

section DegreeZeroAndUniversalMemberships

/-- Over any characteristic-zero field $K$, no scalar $\lambda \in K$ belongs to
`InMoralesRamisFieldTable 0`. -/
theorem not_inMoralesRamisFieldTable_zero {K : Type*} [Field K] [CharZero K] (lam : K) :
    ¬ InMoralesRamisFieldTable 0 lam :=
  fun h ↦ (inMoralesRamisFieldTable_iff.mp h).1 rfl

/-- No complex scalar $\lambda \in \mathbb{C}$ belongs to `InMoralesRamisTable 0`. -/
theorem not_inMoralesRamisTable_zero (lam : ℂ) : ¬ InMoralesRamisTable 0 lam :=
  not_inMoralesRamisFieldTable_zero lam

/-- No real scalar $\lambda \in \mathbb{R}$ belongs to `InRealMoralesRamisTable 0`. -/
theorem not_inRealMoralesRamisTable_zero (lam : ℝ) : ¬ InRealMoralesRamisTable 0 lam :=
  not_inMoralesRamisFieldTable_zero lam

/-- Over any characteristic-zero field $K$, for every nonzero integer $k \ne 0$, the scalar $0$
belongs unconditionally to `InMoralesRamisFieldTable k` (reducible family at $p = 0$). -/
theorem inMoralesRamisFieldTable_zero_val {K : Type*} [Field K] [CharZero K] {k : ℤ}
    (hk : k ≠ 0) : InMoralesRamisFieldTable k (0 : K) :=
  inMoralesRamisFieldTable_iff.mpr ⟨hk, Or.inl ⟨0, by push_cast; ring⟩⟩

/-- For every nonzero integer $k \ne 0$, the complex scalar $0$ belongs unconditionally to
`InMoralesRamisTable k`. -/
theorem inMoralesRamisTable_zero_val {k : ℤ} (hk : k ≠ 0) : InMoralesRamisTable k 0 :=
  inMoralesRamisFieldTable_zero_val hk

/-- For every nonzero integer $k \ne 0$, the real scalar $0$ belongs unconditionally to
`InRealMoralesRamisTable k`. -/
theorem inRealMoralesRamisTable_zero_val {k : ℤ} (hk : k ≠ 0) : InRealMoralesRamisTable k 0 :=
  inMoralesRamisFieldTable_zero_val hk

/-- Over any characteristic-zero field $K$, for every nonzero integer $k \ne 0$, the scalar $1$
belongs unconditionally to `InMoralesRamisFieldTable k` (reducible family at $p = 1$). -/
theorem inMoralesRamisFieldTable_one_val {K : Type*} [Field K] [CharZero K] {k : ℤ}
    (hk : k ≠ 0) : InMoralesRamisFieldTable k (1 : K) :=
  inMoralesRamisFieldTable_iff.mpr ⟨hk, Or.inl ⟨1, by push_cast; ring⟩⟩

/-- For every nonzero integer $k \ne 0$, the complex scalar $1$ belongs unconditionally to
`InMoralesRamisTable k`. -/
theorem inMoralesRamisTable_one_val {k : ℤ} (hk : k ≠ 0) : InMoralesRamisTable k 1 :=
  inMoralesRamisFieldTable_one_val hk

/-- For every nonzero integer $k \ne 0$, the real scalar $1$ belongs unconditionally to
`InRealMoralesRamisTable k`. -/
theorem inRealMoralesRamisTable_one_val {k : ℤ} (hk : k ≠ 0) : InRealMoralesRamisTable k 1 :=
  inMoralesRamisFieldTable_one_val hk

end DegreeZeroAndUniversalMemberships

section DegreeNegationDuality

/-- **Discriminant Duality Invariance**: over any commutative ring $R$, the normalized
Yoshida–Morales–Ramis discriminant satisfies
$\Delta_{\mathrm{MR}}(-k, 1 - \lambda) = \Delta_{\mathrm{MR}}(k, \lambda)$. -/
theorem moralesRamisDiscriminant_neg_one_sub {R : Type*} [CommRing R] (k : ℤ) (lam : R) :
    moralesRamisDiscriminant (-k) (1 - lam) = moralesRamisDiscriminant k lam := by
  simp only [moralesRamisDiscriminant_apply, Int.cast_neg]
  ring

private lemma inMoralesRamisFieldTable_neg_one_sub {K : Type*} [Field K] [CharZero K]
    {k : ℤ} {lam : K} (h : InMoralesRamisFieldTable k lam) :
    InMoralesRamisFieldTable (-k) (1 - lam) := by
  rw [inMoralesRamisFieldTable_iff] at h ⊢
  rcases h with ⟨hk, hrow⟩
  have hkK : (k : K) ≠ 0 := Int.cast_ne_zero.mpr hk
  refine ⟨neg_ne_zero.mpr hk, ?_⟩
  rcases hrow with ⟨p, hp⟩ | ⟨p, hp⟩ | rfl | rfl |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩
  · exact Or.inl ⟨1 - p, by rw [hp]; push_cast; ring⟩
  · exact Or.inr (Or.inl ⟨p, by rw [hp]; push_cast; field_simp [hkK]; ring⟩)
  · (iterate 3 right); exact Or.inl rfl
  · (iterate 2 right); exact Or.inl rfl
  · (iterate 8 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 9 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 10 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 11 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 4 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 5 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 6 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 7 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 13 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 12 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 16 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 17 right); exact ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 14 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩
  · (iterate 15 right); exact Or.inl ⟨rfl, p, by rw [hp]; ring⟩

/-- **Degree-Negation Duality over Characteristic-Zero Fields**: for any characteristic-zero
field $K$, $k \in \mathbb{Z}$, and $\lambda \in K$, $(-k, 1 - \lambda)$ belongs to
`InMoralesRamisFieldTable` if and only if $(k, \lambda)$ does. -/
theorem inMoralesRamisFieldTable_neg_iff {K : Type*} [Field K] [CharZero K] {k : ℤ} {lam : K} :
    InMoralesRamisFieldTable (-k) (1 - lam) ↔ InMoralesRamisFieldTable k lam :=
  ⟨fun h ↦ by simpa only [neg_neg, sub_sub_cancel] using inMoralesRamisFieldTable_neg_one_sub h,
    inMoralesRamisFieldTable_neg_one_sub⟩

/-- **Complex Degree-Negation Duality**: for $k \in \mathbb{Z}$ and $\lambda \in \mathbb{C}$,
$(-k, 1 - \lambda)$ belongs to `InMoralesRamisTable` if and only if $(k, \lambda)$ does. -/
theorem inMoralesRamisTable_neg_iff {k : ℤ} {lam : ℂ} :
    InMoralesRamisTable (-k) (1 - lam) ↔ InMoralesRamisTable k lam :=
  inMoralesRamisFieldTable_neg_iff

/-- **Real Degree-Negation Duality**: for $k \in \mathbb{Z}$ and $\lambda \in \mathbb{R}$,
$(-k, 1 - \lambda)$ belongs to `InRealMoralesRamisTable` if and only if $(k, \lambda)$ does. -/
theorem inRealMoralesRamisTable_neg_iff {k : ℤ} {lam : ℝ} :
    InRealMoralesRamisTable (-k) (1 - lam) ↔ InRealMoralesRamisTable k lam :=
  inMoralesRamisFieldTable_neg_iff

end DegreeNegationDuality

section ImaginarySignAndShibayamaBounds

/-- For every integer $k \ne \pm 2$, every complex Yoshida coefficient $\lambda \in \mathbb{C}$ in
`InMoralesRamisTable k` is real ($\mathrm{Im} \lambda = 0$). -/
theorem im_eq_zero_of_inMoralesRamisTable {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2) {lam : ℂ}
    (h : InMoralesRamisTable k lam) : lam.im = 0 := by
  obtain ⟨q, rfl⟩ := exists_rat_of_inMoralesRamisTable hk2 hkm2 h
  simp

/-- For every integer $k \ne \pm 2$, no non-real complex scalar $\lambda \in \mathbb{C}$ with
$\mathrm{Im} \lambda \ne 0$ belongs to `InMoralesRamisTable k`. -/
theorem not_inMoralesRamisTable_of_im_ne_zero {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2) {lam : ℂ}
    (him : lam.im ≠ 0) : ¬ InMoralesRamisTable k lam :=
  fun h ↦ him (im_eq_zero_of_inMoralesRamisTable hk2 hkm2 h)

private lemma int_mul_add_one_nonneg (p : ℤ) : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1) := by
  have hz : (0 : ℤ) ≤ p * (p + 1) := by
    rcases le_or_gt 0 p with hp | hp
    · exact mul_nonneg hp (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact_mod_cast hz

private lemma int_mul_sub_one_nonneg (p : ℤ) : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
  have h := int_mul_add_one_nonneg (p - 1)
  push_cast at h
  linarith

private lemma sq_le_sq_add_mul {a m : ℤ} (ha : 0 < a) (hm : 2 * a ≤ m) (p : ℤ) :
    ((a : ℝ) ^ 2) ≤ ((a : ℝ) + (m : ℝ) * (p : ℝ)) ^ 2 := by
  have hz : a ^ 2 ≤ (a + m * p) ^ 2 := by
    rcases le_or_gt 0 p with hp | hp
    · have h1 : a ≤ a + m * p := by nlinarith
      nlinarith
    · have h1 : a + m * p ≤ -a := by nlinarith
      nlinarith
  exact_mod_cast hz

/-- **Universal Nonnegativity for Positive Non-Quadratic Degrees**: for every positive integer
$k > 0$ with $k \ne 2$, every real entry $\lambda \in \mathbb{R}$ of `InRealMoralesRamisTable k`
satisfies $0 \le \lambda$. -/
theorem nonneg_of_inRealMoralesRamisTable_of_pos {k : ℤ} (hk : 0 < k) (hk2 : k ≠ 2) {lam : ℝ}
    (h : InRealMoralesRamisTable k lam) : 0 ≤ lam := by
  rw [inRealMoralesRamisTable_iff, inMoralesRamisFieldTable_iff] at h
  rcases h with ⟨_, hrow⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases hrow with ⟨p, hp⟩ | ⟨p, hp⟩ | rfl | rfl |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ |
    ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩ | ⟨rfl, p, hp⟩
  · have h1 := int_mul_add_one_nonneg p
    have h2 := int_mul_sub_one_nonneg p
    have h3 : (0 : ℝ) ≤ ((k : ℝ) - 1) / 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by nlinarith
    linarith [show lam = (1 / 2 : ℝ) * ((p : ℝ) * ((p : ℝ) + 1)) +
      ((k : ℝ) - 1) / 2 * ((p : ℝ) * ((p : ℝ) - 1)) by rw [hp]; ring]
  · have h1 := int_mul_add_one_nonneg p
    have h2 : (0 : ℝ) ≤ ((k : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) (by linarith)
    rw [hp]
    nlinarith
  · exact absurd rfl hk2
  · omega
  · have hs := sq_le_sq_add_mul (a := 1) (m := 3) (by omega) (by omega) p
    push_cast at hs; linarith
  · have hs := sq_le_sq_add_mul (a := 1) (m := 4) (by omega) (by omega) p
    push_cast at hs; linarith
  · have hs := sq_le_sq_add_mul (a := 1) (m := 5) (by omega) (by omega) p
    push_cast at hs; linarith
  · have hs := sq_le_sq_add_mul (a := 2) (m := 5) (by omega) (by omega) p
    push_cast at hs; linarith
  · omega
  · omega
  · omega
  · omega
  · have hs := sq_le_sq_add_mul (a := 1) (m := 3) (by omega) (by omega) p
    push_cast at hs; linarith
  · omega
  · have hs := sq_le_sq_add_mul (a := 1) (m := 3) (by omega) (by omega) p
    push_cast at hs; linarith
  · have hs := sq_le_sq_add_mul (a := 2) (m := 5) (by omega) (by omega) p
    push_cast at hs; linarith
  · omega
  · omega

/-- **Universal Upper Bound for Negative Non-Quadratic Degrees**: for every negative integer
$k < 0$ with $k \ne -2$, every real entry $\lambda \in \mathbb{R}$ of `InRealMoralesRamisTable k`
satisfies $\lambda \le 1$. -/
theorem le_one_of_inRealMoralesRamisTable_of_neg {k : ℤ} (hk : k < 0) (hkm2 : k ≠ -2) {lam : ℝ}
    (h : InRealMoralesRamisTable k lam) : lam ≤ 1 := by
  have hpos := nonneg_of_inRealMoralesRamisTable_of_pos (k := -k) (by omega) (by omega)
    (inRealMoralesRamisTable_neg_iff.mpr h)
  linarith

/-- For every positive integer $k > 0$ with $k \ne 2$, no strictly negative real scalar
$\lambda < 0$ belongs to `InRealMoralesRamisTable k`. -/
theorem not_inRealMoralesRamisTable_of_neg_of_pos {k : ℤ} (hk : 0 < k) (hk2 : k ≠ 2) {lam : ℝ}
    (hlam : lam < 0) : ¬ InRealMoralesRamisTable k lam :=
  fun h ↦ not_lt_of_ge (nonneg_of_inRealMoralesRamisTable_of_pos hk hk2 h) hlam

/-- For every negative integer $k < 0$ with $k \ne -2$, no real scalar $\lambda > 1$ belongs to
`InRealMoralesRamisTable k`. -/
theorem not_inRealMoralesRamisTable_of_one_lt_of_neg {k : ℤ} (hk : k < 0) (hkm2 : k ≠ -2)
    {lam : ℝ} (hlam : 1 < lam) : ¬ InRealMoralesRamisTable k lam :=
  fun h ↦ not_lt_of_ge (le_one_of_inRealMoralesRamisTable_of_neg hk hkm2 h) hlam

/-- **Strict Positivity of the Real Discriminant**: for every integer $k \ne \pm 2$ and every
real scalar $\lambda \in \mathbb{R}$ in `InRealMoralesRamisTable k`, the normalized discriminant
$(k + 2)^2 + 8k(\lambda - 1)$ is strictly positive. -/
theorem moralesRamisDiscriminant_real_pos {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2) {lam : ℝ}
    (h : InRealMoralesRamisTable k lam) : 0 < moralesRamisDiscriminant k lam := by
  have hk0 : k ≠ 0 := (inMoralesRamisFieldTable_iff.mp h).1
  rw [moralesRamisDiscriminant_apply]
  rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
  · have hlam : lam ≤ 1 := le_one_of_inRealMoralesRamisTable_of_neg hkneg hkm2 h
    have hkR : (k : ℝ) < 0 := by exact_mod_cast hkneg
    have hne : (k : ℝ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    have hsq : 0 < ((k : ℝ) + 2) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith
  · have hlam : 0 ≤ lam := nonneg_of_inRealMoralesRamisTable_of_pos hkpos hk2 h
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hne : (k : ℝ) - 2 ≠ 0 := by exact_mod_cast (by omega : k - 2 ≠ 0)
    have hsq : 0 < ((k : ℝ) - 2) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith

/-- **Strict Shibayama Inequality**: for every integer $k \ne \pm 2$ and every real scalar
$\lambda \in \mathbb{R}$ in `InRealMoralesRamisTable k`, the strict inequality
$-\frac{1}{8}(k + 2)^2 < (\lambda - 1)k$ holds unconditionally. -/
theorem strict_shibayama_bound_of_inRealMoralesRamisTable {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {lam : ℝ} (h : InRealMoralesRamisTable k lam) :
    -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2 < (lam - 1) * (k : ℝ) := by
  have hdisc := moralesRamisDiscriminant_real_pos hk2 hkm2 h
  rw [moralesRamisDiscriminant_apply] at hdisc
  linarith

/-- For every integer $k \ne \pm 2$, any real scalar $\lambda \in \mathbb{R}$ with nonpositive
discriminant $\Delta_{\mathrm{MR}}(k, \lambda) \le 0$ is excluded from
`InRealMoralesRamisTable k`. -/
theorem not_inRealMoralesRamisTable_of_moralesRamisDiscriminant_nonpos {k : ℤ} (hk2 : k ≠ 2)
    (hkm2 : k ≠ -2) {lam : ℝ} (hd : moralesRamisDiscriminant k lam ≤ 0) :
    ¬ InRealMoralesRamisTable k lam :=
  fun h ↦ not_lt_of_ge hd (moralesRamisDiscriminant_real_pos hk2 hkm2 h)

/-- For every integer $k \ne \pm 2$, any real scalar $\lambda \in \mathbb{R}$ satisfying
$(\lambda - 1)k \le -\frac{1}{8}(k + 2)^2$ is excluded from `InRealMoralesRamisTable k`. -/
theorem not_inRealMoralesRamisTable_of_le_shibayama {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {lam : ℝ} (hle : (lam - 1) * (k : ℝ) ≤ -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2) :
    ¬ InRealMoralesRamisTable k lam :=
  fun h ↦ not_lt_of_ge hle (strict_shibayama_bound_of_inRealMoralesRamisTable hk2 hkm2 h)

end ImaginarySignAndShibayamaBounds

section DegreeClassifications

private lemma inMoralesRamisFieldTable_neg_eq_iff {K : Type*} [Field K] [CharZero K]
    {k : ℤ} {lam : K} :
    InMoralesRamisFieldTable (-k) lam ↔ InMoralesRamisFieldTable k (1 - lam) := by
  simpa only [sub_sub_cancel] using inMoralesRamisFieldTable_neg_iff (k := k) (lam := 1 - lam)

private lemma exists_one_sub_eq_iff {K : Type*} [Ring K] {lam : K} {f g : ℤ → K}
    (hfg : ∀ p : ℤ, 1 - f p = g p) :
    (∃ p : ℤ, 1 - lam = f p) ↔ ∃ p : ℤ, lam = g p :=
  exists_congr fun p ↦ ⟨fun h ↦ by rw [← hfg p, ← h, sub_sub_cancel],
    fun h ↦ by rw [h, ← hfg p, sub_sub_cancel]⟩

private lemma exists_one_sub_eq_shift_iff {K : Type*} [Ring K] {lam : K} {f g : ℤ → K}
    (hfg : ∀ p : ℤ, 1 - f (1 - p) = g p) :
    (∃ p : ℤ, 1 - lam = f p) ↔ ∃ p : ℤ, lam = g p :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨1 - p, by rw [← hfg (1 - p), sub_sub_cancel, ← hp, sub_sub_cancel]⟩,
    fun ⟨p, hp⟩ ↦ ⟨1 - p, by rw [hp, ← hfg p, sub_sub_cancel]⟩⟩

/-- **Degree $k = 1$ Field Classification**: over any characteristic-zero field $K$,
$\lambda \in K$ belongs to `InMoralesRamisFieldTable 1` if and only if
$\lambda = \frac{1}{2} p(p + 1)$ for some $p \in \mathbb{Z}$. -/
theorem inMoralesRamisFieldTable_one_iff {K : Type*} [Field K] [CharZero K] {lam : K} :
    InMoralesRamisFieldTable 1 lam ↔ ∃ p : ℤ, lam = (1 / 2 : K) * (p : K) * ((p : K) + 1) := by
  rw [← inMoralesRamisFieldTable_neg_iff (k := 1), inMoralesRamisFieldTable_neg_one_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p - 2, by push_cast; linear_combination -hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p + 2, by push_cast; linear_combination -hp⟩⟩

/-- **Degree $k = 1$ Real Classification**: $\lambda \in \mathbb{R}$ belongs to
`InRealMoralesRamisTable 1` if and only if $\lambda = \frac{1}{2} p(p + 1)$
($p \in \mathbb{Z}$). -/
theorem inRealMoralesRamisTable_one_iff {lam : ℝ} :
    InRealMoralesRamisTable 1 lam ↔ ∃ p : ℤ, lam = (1 / 2 : ℝ) * (p : ℝ) * ((p : ℝ) + 1) :=
  inMoralesRamisFieldTable_one_iff

/-- **Degree $k = 1$ Complex Classification**: $\lambda \in \mathbb{C}$ belongs to
`InMoralesRamisTable 1` if and only if $\lambda = \frac{1}{2} p(p + 1)$
($p \in \mathbb{Z}$). -/
theorem inMoralesRamisTable_one_iff {lam : ℂ} :
    InMoralesRamisTable 1 lam ↔ ∃ p : ℤ, lam = (1 / 2 : ℂ) * (p : ℂ) * ((p : ℂ) + 1) :=
  inMoralesRamisFieldTable_one_iff

/-- **Degree $k = -4$ Field Classification**: over any characteristic-zero field $K$,
$\lambda \in K$ belongs to `InMoralesRamisFieldTable (-4)` if and only if
$\lambda = p - 2p(p - 1)$, $\lambda = \frac{5}{8} - 2p(p + 1)$, or
$\lambda = \frac{9}{8} - \frac{2}{9}(1 + 3p)^2$ for some $p \in \mathbb{Z}$. -/
theorem inMoralesRamisFieldTable_neg_four_iff {K : Type*} [Field K] [CharZero K] {lam : K} :
    InMoralesRamisFieldTable (-4) lam ↔
      (∃ p : ℤ, lam = (p : K) - 2 * (p : K) * ((p : K) - 1)) ∨
        (∃ p : ℤ, lam = (5 / 8 : K) - 2 * (p : K) * ((p : K) + 1)) ∨
        (∃ p : ℤ, lam = (9 / 8 : K) - (2 / 9 : K) * (1 + 3 * (p : K)) ^ 2) := by
  rw [inMoralesRamisFieldTable_neg_eq_iff, inMoralesRamisFieldTable_four_iff]
  refine or_congr (exists_one_sub_eq_shift_iff fun p ↦ by push_cast; ring)
    (or_congr (exists_one_sub_eq_iff fun p ↦ by ring)
      (exists_one_sub_eq_iff fun p ↦ by ring))

/-- **Degree $k = -4$ Real Classification**: $\lambda \in \mathbb{R}$ belongs to
`InRealMoralesRamisTable (-4)` if and only if $\lambda = p - 2p(p - 1)$,
$\lambda = \frac{5}{8} - 2p(p + 1)$, or $\lambda = \frac{9}{8} - \frac{2}{9}(1 + 3p)^2$
($p \in \mathbb{Z}$). -/
theorem inRealMoralesRamisTable_neg_four_iff {lam : ℝ} :
    InRealMoralesRamisTable (-4) lam ↔
      (∃ p : ℤ, lam = (p : ℝ) - 2 * (p : ℝ) * ((p : ℝ) - 1)) ∨
        (∃ p : ℤ, lam = (5 / 8 : ℝ) - 2 * (p : ℝ) * ((p : ℝ) + 1)) ∨
        (∃ p : ℤ, lam = (9 / 8 : ℝ) - (2 / 9 : ℝ) * (1 + 3 * (p : ℝ)) ^ 2) :=
  inMoralesRamisFieldTable_neg_four_iff

/-- **Degree $k = -4$ Complex Classification**: $\lambda \in \mathbb{C}$ belongs to
`InMoralesRamisTable (-4)` if and only if $\lambda = p - 2p(p - 1)$,
$\lambda = \frac{5}{8} - 2p(p + 1)$, or $\lambda = \frac{9}{8} - \frac{2}{9}(1 + 3p)^2$
($p \in \mathbb{Z}$). -/
theorem inMoralesRamisTable_neg_four_iff {lam : ℂ} :
    InMoralesRamisTable (-4) lam ↔
      (∃ p : ℤ, lam = (p : ℂ) - 2 * (p : ℂ) * ((p : ℂ) - 1)) ∨
        (∃ p : ℤ, lam = (5 / 8 : ℂ) - 2 * (p : ℂ) * ((p : ℂ) + 1)) ∨
        (∃ p : ℤ, lam = (9 / 8 : ℂ) - (2 / 9 : ℂ) * (1 + 3 * (p : ℂ)) ^ 2) :=
  inMoralesRamisFieldTable_neg_four_iff

/-- **Cubic Degree $k = 3$ Field Classification**: over any characteristic-zero field $K$,
$\lambda \in K$ belongs to `InMoralesRamisFieldTable 3` if and only if it belongs to the reducible
family $p + \frac{3}{2}p(p - 1)$, the dihedral family $\frac{1}{3} + \frac{3}{2}p(p + 1)$, or one
of the four Schwarz finite-group families at $k = 3$. -/
theorem inMoralesRamisFieldTable_three_iff {K : Type*} [Field K] [CharZero K] {lam : K} :
    InMoralesRamisFieldTable 3 lam ↔
      (∃ p : ℤ, lam = (p : K) + (3 / 2 : K) * (p : K) * ((p : K) - 1)) ∨
        (∃ p : ℤ, lam = (1 / 3 : K) + (3 / 2 : K) * (p : K) * ((p : K) + 1)) ∨
        (∃ p : ℤ, lam = -(1 / 24 : K) + (1 / 6 : K) * (1 + 3 * (p : K)) ^ 2) ∨
        (∃ p : ℤ, lam = -(1 / 24 : K) + (3 / 32 : K) * (1 + 4 * (p : K)) ^ 2) ∨
        (∃ p : ℤ, lam = -(1 / 24 : K) + (3 / 50 : K) * (1 + 5 * (p : K)) ^ 2) ∨
        (∃ p : ℤ, lam = -(1 / 24 : K) + (3 / 50 : K) * (2 + 5 * (p : K)) ^ 2) := by
  rw [inMoralesRamisFieldTable_iff]
  constructor
  · rintro ⟨_, ⟨p, hp⟩ | ⟨p, hp⟩ | h2 | hm2 | ⟨_, p, hp⟩ | ⟨_, p, hp⟩ | ⟨_, p, hp⟩ | ⟨_, p, hp⟩ |
      ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨h4, _⟩ | ⟨hm4, _⟩ |
      ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨hm5, _⟩ | ⟨hm5, _⟩⟩
    · exact Or.inl ⟨p, by rw [hp]; push_cast; ring⟩
    · exact Or.inr (Or.inl ⟨p, by rw [hp]; push_cast; ring⟩)
    all_goals try omega
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp⟩))))
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨by decide, Or.inl ⟨p, by rw [hp]; push_cast; ring⟩⟩
    · exact ⟨by decide, Or.inr (Or.inl ⟨p, by rw [hp]; push_cast; ring⟩)⟩
    · refine ⟨by decide, ?_⟩; (iterate 4 right); exact Or.inl ⟨rfl, p, hp⟩
    · refine ⟨by decide, ?_⟩; (iterate 5 right); exact Or.inl ⟨rfl, p, hp⟩
    · refine ⟨by decide, ?_⟩; (iterate 6 right); exact Or.inl ⟨rfl, p, hp⟩
    · refine ⟨by decide, ?_⟩; (iterate 7 right); exact Or.inl ⟨rfl, p, hp⟩

/-- **Degree $k = -3$ Field Classification**: over any characteristic-zero field $K$,
$\lambda \in K$ belongs to `InMoralesRamisFieldTable (-3)` if and only if it belongs to the
reducible family $p - \frac{3}{2}p(p - 1)$, the dihedral family
$\frac{2}{3} - \frac{3}{2}p(p + 1)$, or one of the four Schwarz finite-group families at
$k = -3$. -/
theorem inMoralesRamisFieldTable_neg_three_iff {K : Type*} [Field K] [CharZero K] {lam : K} :
    InMoralesRamisFieldTable (-3) lam ↔
      (∃ p : ℤ, lam = (p : K) - (3 / 2 : K) * (p : K) * ((p : K) - 1)) ∨
        (∃ p : ℤ, lam = (2 / 3 : K) - (3 / 2 : K) * (p : K) * ((p : K) + 1)) ∨
        (∃ p : ℤ, lam = (25 / 24 : K) - (1 / 6 : K) * (1 + 3 * (p : K)) ^ 2) ∨
        (∃ p : ℤ, lam = (25 / 24 : K) - (3 / 32 : K) * (1 + 4 * (p : K)) ^ 2) ∨
        (∃ p : ℤ, lam = (25 / 24 : K) - (3 / 50 : K) * (1 + 5 * (p : K)) ^ 2) ∨
        (∃ p : ℤ, lam = (25 / 24 : K) - (3 / 50 : K) * (2 + 5 * (p : K)) ^ 2) := by
  rw [inMoralesRamisFieldTable_neg_eq_iff, inMoralesRamisFieldTable_three_iff]
  refine or_congr (exists_one_sub_eq_shift_iff fun p ↦ by push_cast; ring)
    (or_congr (exists_one_sub_eq_iff fun p ↦ by ring)
      (or_congr (exists_one_sub_eq_iff fun p ↦ by ring)
        (or_congr (exists_one_sub_eq_iff fun p ↦ by ring)
          (or_congr (exists_one_sub_eq_iff fun p ↦ by ring)
            (exists_one_sub_eq_iff fun p ↦ by ring)))))

/-- **Quintic Degree $k = 5$ Field Classification**: over any characteristic-zero field $K$,
$\lambda \in K$ belongs to `InMoralesRamisFieldTable 5` if and only if it belongs to the reducible
family $p + \frac{5}{2}p(p - 1)$, the dihedral family $\frac{2}{5} + \frac{5}{2}p(p + 1)$, or one
of the two Schwarz finite-group families at $k = 5$. -/
theorem inMoralesRamisFieldTable_five_iff {K : Type*} [Field K] [CharZero K] {lam : K} :
    InMoralesRamisFieldTable 5 lam ↔
      (∃ p : ℤ, lam = (p : K) + (5 / 2 : K) * (p : K) * ((p : K) - 1)) ∨
        (∃ p : ℤ, lam = (2 / 5 : K) + (5 / 2 : K) * (p : K) * ((p : K) + 1)) ∨
        (∃ p : ℤ, lam = -(9 / 40 : K) + (5 / 18 : K) * (1 + 3 * (p : K)) ^ 2) ∨
        (∃ p : ℤ, lam = -(9 / 40 : K) + (1 / 10 : K) * (2 + 5 * (p : K)) ^ 2) := by
  rw [inMoralesRamisFieldTable_iff]
  constructor
  · rintro ⟨_, ⟨p, hp⟩ | ⟨p, hp⟩ | h2 | hm2 | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ |
      ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨hm3, _⟩ | ⟨h4, _⟩ | ⟨hm4, _⟩ |
      ⟨_, p, hp⟩ | ⟨_, p, hp⟩ | ⟨hm5, _⟩ | ⟨hm5, _⟩⟩
    · exact Or.inl ⟨p, by rw [hp]; push_cast; ring⟩
    · exact Or.inr (Or.inl ⟨p, by rw [hp]; push_cast; ring⟩)
    all_goals try omega
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, hp⟩))
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨by decide, Or.inl ⟨p, by rw [hp]; push_cast; ring⟩⟩
    · exact ⟨by decide, Or.inr (Or.inl ⟨p, by rw [hp]; push_cast; ring⟩)⟩
    · refine ⟨by decide, ?_⟩; (iterate 14 right); exact Or.inl ⟨rfl, p, hp⟩
    · refine ⟨by decide, ?_⟩; (iterate 15 right); exact Or.inl ⟨rfl, p, hp⟩

/-- **Degree $k = -5$ Field Classification**: over any characteristic-zero field $K$,
$\lambda \in K$ belongs to `InMoralesRamisFieldTable (-5)` if and only if it belongs to the
reducible family $p - \frac{5}{2}p(p - 1)$, the dihedral family
$\frac{3}{5} - \frac{5}{2}p(p + 1)$, or one of the two Schwarz finite-group families at
$k = -5$. -/
theorem inMoralesRamisFieldTable_neg_five_iff {K : Type*} [Field K] [CharZero K] {lam : K} :
    InMoralesRamisFieldTable (-5) lam ↔
      (∃ p : ℤ, lam = (p : K) - (5 / 2 : K) * (p : K) * ((p : K) - 1)) ∨
        (∃ p : ℤ, lam = (3 / 5 : K) - (5 / 2 : K) * (p : K) * ((p : K) + 1)) ∨
        (∃ p : ℤ, lam = (49 / 40 : K) - (5 / 18 : K) * (1 + 3 * (p : K)) ^ 2) ∨
        (∃ p : ℤ, lam = (49 / 40 : K) - (1 / 10 : K) * (2 + 5 * (p : K)) ^ 2) := by
  rw [inMoralesRamisFieldTable_neg_eq_iff, inMoralesRamisFieldTable_five_iff]
  refine or_congr (exists_one_sub_eq_shift_iff fun p ↦ by push_cast; ring)
    (or_congr (exists_one_sub_eq_iff fun p ↦ by ring)
      (or_congr (exists_one_sub_eq_iff fun p ↦ by ring)
        (exists_one_sub_eq_iff fun p ↦ by ring)))

/-- **High-Degree Field Classification ($|k| \ge 6$)**: over any characteristic-zero field $K$ and
for every integer $k$ with $|k| > 5$, $\lambda \in K$ belongs to `InMoralesRamisFieldTable k` if
and only if it belongs to the reducible Borel family $p + \frac{k}{2}p(p - 1)$ or the imprimitive
dihedral family $\frac{1}{2}(\frac{k - 1}{k} + p(p + 1)k)$. -/
theorem inMoralesRamisFieldTable_iff_of_five_lt_natAbs {K : Type*} [Field K] [CharZero K]
    {k : ℤ} (hk : 5 < k.natAbs) {lam : K} :
    InMoralesRamisFieldTable k lam ↔
      (∃ p : ℤ, lam = (p : K) + ((k : K) / 2) * (p : K) * ((p : K) - 1)) ∨
        (∃ p : ℤ, lam = (1 / 2 : K) * (((k : K) - 1) / (k : K) +
          (p : K) * ((p : K) + 1) * (k : K))) := by
  have hk0 : k ≠ 0 := by omega
  rw [inMoralesRamisFieldTable_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨hk0, Or.inl h1⟩) (fun h2 ↦ ⟨hk0, Or.inr (Or.inl h2)⟩)⟩
  rintro ⟨_, h1 | h2 | rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩⟩
  · exact Or.inl h1
  · exact Or.inr h2
  all_goals omega

/-- **High-Degree Real Classification ($|k| \ge 6$)**: for every integer $k$ with $|k| > 5$,
$\lambda \in \mathbb{R}$ belongs to `InRealMoralesRamisTable k` if and only if it belongs to the
reducible or dihedral family. -/
theorem inRealMoralesRamisTable_iff_of_five_lt_natAbs {k : ℤ} (hk : 5 < k.natAbs) {lam : ℝ} :
    InRealMoralesRamisTable k lam ↔
      (∃ p : ℤ, lam = (p : ℝ) + ((k : ℝ) / 2) * (p : ℝ) * ((p : ℝ) - 1)) ∨
        (∃ p : ℤ, lam = (1 / 2 : ℝ) * (((k : ℝ) - 1) / (k : ℝ) +
          (p : ℝ) * ((p : ℝ) + 1) * (k : ℝ))) :=
  inMoralesRamisFieldTable_iff_of_five_lt_natAbs hk

/-- **High-Degree Complex Classification ($|k| \ge 6$)**: for every integer $k$ with $|k| > 5$,
$\lambda \in \mathbb{C}$ belongs to `InMoralesRamisTable k` if and only if it belongs to the
reducible or dihedral family. -/
theorem inMoralesRamisTable_iff_of_five_lt_natAbs {k : ℤ} (hk : 5 < k.natAbs) {lam : ℂ} :
    InMoralesRamisTable k lam ↔
      (∃ p : ℤ, lam = (p : ℂ) + ((k : ℂ) / 2) * (p : ℂ) * ((p : ℂ) - 1)) ∨
        (∃ p : ℤ, lam = (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) +
          (p : ℂ) * ((p : ℂ) + 1) * (k : ℂ))) :=
  inMoralesRamisFieldTable_iff_of_five_lt_natAbs hk

end DegreeClassifications

end Dynamics
