module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.ZetaValue.QuadCongCount

/-!
# Zagier-Reduced Quadratic Forms and the Divisor-Sum Identity

For a positive non-square discriminant $D > 0$ with $D \equiv 0, 1 \pmod{4}$, Zagier's reduction
theory associates to $D$ the finite set $S_{\mathrm{red}}(D)$ of binary quadratic forms
$(a, b, c) \in \mathbb{Z}^3$ satisfying $a > 0$, $b > 0$, $c > 0$, $b^2 - 4ac = D$, $D < b^2$, and
$(b - 2a)^2 < D$. This module establishes the two purely arithmetic pillars of Zagier's proof of
the Siegel--Zagier formula for $\zeta_K(-1)$:

1. For every fundamental discriminant $D > 0$ that is not a perfect square and every $n \ge 1$,
   $$\sum_{d \mid n} \chi_D(d) = \sum_{(a, b, c) \in S_{\mathrm{red}}(D)}
       \#\bigl\{(p, q) \in \mathbb{N}^2 : 1 \le p \le n,\; 0 \le q \le n,\;
         a p^2 + b p q + c q^2 = n\bigr\}.$$
2. For every non-square integer $D > 0$ with $D \equiv 0$ or $1 \pmod{4}$,
   $$\sum_{(a, b, c) \in S_{\mathrm{red}}(D)}
       \left(\frac{b^3 - 6abc}{1440\,a^2} + \frac{b^3 - 6abc}{1440\,c^2} + \frac{b}{144}\right)
     = \frac{1}{60}
       \sum_{\substack{k \in \mathbb{Z},\; k^2 < D \\ k^2 \equiv D \pmod{4}}}
         \sigma_1\!\left(\frac{D - k^2}{4}\right).$$

## Main definitions

- `PaperLib.NumberTheory.reducedFormFinset`: the finite set $S_{\mathrm{red}}(D)$ of
  Zagier-reduced binary quadratic forms of discriminant $D$.

## Main results

- `PaperLib.NumberTheory.mem_reducedFormFinset`: membership characterization for
  `PaperLib.NumberTheory.reducedFormFinset`.
- `PaperLib.NumberTheory.sum_divisors_fundamentalDiscriminantChar_eq_card_reducedForm_repr`:
  Dirichlet-coefficient bijection decomposing $\sum_{d \mid n} \chi_D(d)$ over reduced forms.
- `PaperLib.NumberTheory.sum_reducedForm_shintaniNegOne_eq_siegelZagier`: finite telescoping
  identity converting the reduced-form Shintani sum at $s = -1$ into the Siegel--Zagier divisor
  sum.

## References

- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, §§2–3, DOI `10.5169/seals-48175`,
  zbMATH `0327.12008`.
- D. Zagier, *Zetafunktionen und quadratische Körper*, Springer-Verlag, Berlin, 1981, §§8–9,
  ISBN `978-3-540-10603-6`, zbMATH `0459.10001`.
-/

public section

open TauCeti.Multiquadratic

namespace PaperLib.NumberTheory

/-! ### 1. Finite Set of Zagier-Reduced Binary Quadratic Forms -/

/-- The finite set $S_{\mathrm{red}}(D)$ of Zagier-reduced indefinite binary quadratic forms
$(a, b, c) \in \mathbb{Z}^3$ of discriminant $D$: $a, b, c > 0$, $b^2 - 4ac = D$, $D < b^2$, and
$(b - 2a)^2 < D$. -/
def reducedFormFinset (D : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  ((((Finset.Icc (1 : ℤ) D) ×ˢ (Finset.Icc (1 : ℤ) (2 * D))) ×ˢ
    (Finset.Icc (1 : ℤ) (D ^ 2))).map
      ⟨fun t ↦ (t.1.1, t.1.2, t.2), fun t₁ t₂ h ↦ by
        rcases t₁ with ⟨⟨a₁, b₁⟩, c₁⟩
        rcases t₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2⟩).filter fun f ↦
    f.2.1 ^ 2 - 4 * f.1 * f.2.2 = D ∧ D < f.2.1 ^ 2 ∧ (f.2.1 - 2 * f.1) ^ 2 < D

/-- Membership characterization for `PaperLib.NumberTheory.reducedFormFinset`: for $D > 0$,
$(a, b, c) \in S_{\mathrm{red}}(D)$ if and only if $a, b, c > 0$, $b^2 - 4ac = D$, $D < b^2$,
and $(b - 2a)^2 < D$. -/
theorem mem_reducedFormFinset {D a b c : ℤ} (hD : 0 < D) :
    (a, b, c) ∈ reducedFormFinset D ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ b ^ 2 - 4 * a * c = D ∧
        D < b ^ 2 ∧ (b - 2 * a) ^ 2 < D := by
  unfold reducedFormFinset
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨a', b'⟩, c'⟩, ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, ⟨hc1, _⟩⟩, heq⟩, hdisc, hb2, hba⟩
    cases heq
    exact ⟨by omega, by omega, by omega, hdisc, hb2, hba⟩
  · rintro ⟨ha, hb, hc, hdisc, hb2, hba⟩
    have h4a_le : 4 * a ≤ D := by
      have hid : 4 * a * (b - a - c) = D - (b - 2 * a) ^ 2 := by
        linear_combination hdisc
      have hpos : 0 < b - a - c := by nlinarith
      nlinarith
    have ha_le : a ≤ D := by omega
    have hba_le : b - 2 * a ≤ D := by nlinarith
    have hb_le : b ≤ 2 * D := by omega
    have hc_le : c ≤ D ^ 2 := by nlinarith
    refine ⟨⟨((a, b), c),
        ⟨⟨⟨by dsimp; omega, ha_le⟩, ⟨by dsimp; omega, hb_le⟩⟩,
          ⟨by dsimp; omega, hc_le⟩⟩, rfl⟩,
      hdisc, hb2, hba⟩

/-! ### 2. Integer Square-Root Bounds and Reduction-Step Bijection -/

private lemma intSqrt_sq_lt {D : ℤ} (hD_pos : 0 < D) (hD_nsq : ¬ IsSquare D) :
    ((Nat.sqrt D.toNat : ℕ) : ℤ) ^ 2 < D ∧
      D < (((Nat.sqrt D.toNat : ℕ) : ℤ) + 1) ^ 2 := by
  set s : ℕ := Nat.sqrt D.toNat
  have hle : s * s ≤ D.toNat := Nat.sqrt_le D.toNat
  have hlt : D.toNat < (s + 1) * (s + 1) := Nat.lt_succ_sqrt D.toNat
  have hD_eq : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD_pos.le
  have hleZ : (s : ℤ) ^ 2 ≤ D := by
    have : ((s * s : ℕ) : ℤ) ≤ (D.toNat : ℤ) := Nat.cast_le.mpr hle
    rw [hD_eq] at this; push_cast at this; linarith
  have hne : (s : ℤ) ^ 2 ≠ D := fun h ↦ hD_nsq ⟨(s : ℤ), by linarith⟩
  have hltZ : D < ((s : ℤ) + 1) ^ 2 := by
    have : (D.toNat : ℤ) < (((s + 1) * (s + 1) : ℕ) : ℤ) := Nat.cast_lt.mpr hlt
    rw [hD_eq] at this; push_cast at this; linarith
  exact ⟨lt_of_le_of_ne hleZ hne, hltZ⟩

private lemma sq_lt_iff_abs_le_sqrt {D x : ℤ} (hD_pos : 0 < D) (hD_nsq : ¬ IsSquare D) :
    x ^ 2 < D ↔
      -((Nat.sqrt D.toNat : ℕ) : ℤ) ≤ x ∧ x ≤ ((Nat.sqrt D.toNat : ℕ) : ℤ) := by
  obtain ⟨hs_lt, hs_gt⟩ := intSqrt_sq_lt hD_pos hD_nsq
  set s : ℤ := ((Nat.sqrt D.toNat : ℕ) : ℤ)
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  constructor
  · intro hx
    constructor <;> by_contra h <;> nlinarith
  · intro ⟨h1, h2⟩
    have : x ^ 2 ≤ s ^ 2 := by nlinarith
    linarith

private lemma miracle_red_identity {a b c D : ℤ} (hdisc : b ^ 2 - 4 * a * c = D) :
    (2 * a) ^ 2 * (D - (b - 2 * c) ^ 2) = (b ^ 2 - D) * (D - (b - 2 * a) ^ 2) := by
  rw [← hdisc]; ring

private def stepN (D a b : ℤ) : ℤ :=
  (b + ((Nat.sqrt D.toNat : ℕ) : ℤ)) / (2 * a) + 1

private def redStep (D : ℤ) (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let a := f.1
  let b := f.2.1
  let c := f.2.2
  let n := stepN D a b
  (a * n ^ 2 - b * n + c, 2 * a * n - b, a)

private lemma stepN_bounds {D a b : ℤ} (ha : 0 < a) :
    2 * a * (stepN D a b - 1) ≤ b + ((Nat.sqrt D.toNat : ℕ) : ℤ) ∧
      b + ((Nat.sqrt D.toNat : ℕ) : ℤ) < 2 * a * stepN D a b := by
  unfold stepN
  have h2a : 0 < 2 * a := by omega
  have hdiv := Int.mul_ediv_add_emod (b + ((Nat.sqrt D.toNat : ℕ) : ℤ)) (2 * a)
  have hmod_nn := Int.emod_nonneg (b + ((Nat.sqrt D.toNat : ℕ) : ℤ)) h2a.ne'
  have hmod_lt := Int.emod_lt_of_pos (b + ((Nat.sqrt D.toNat : ℕ) : ℤ)) h2a
  set q := (b + ((Nat.sqrt D.toNat : ℕ) : ℤ)) / (2 * a)
  constructor <;> nlinarith

private lemma stepN_ge_two {D a b c : ℤ} (hD_pos : 0 < D) (hD_nsq : ¬ IsSquare D)
    (hf : (a, b, c) ∈ reducedFormFinset D) : 2 ≤ stepN D a b := by
  obtain ⟨ha, _, _, _, _, hba⟩ := (mem_reducedFormFinset hD_pos).mp hf
  obtain ⟨hlo, _⟩ := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mp hba
  have ⟨_, hhi⟩ := stepN_bounds (D := D) (b := b) ha
  nlinarith

private lemma swap_mem_reducedFormFinset {D a b c : ℤ} (hD_pos : 0 < D)
    (hf : (a, b, c) ∈ reducedFormFinset D) : (c, b, a) ∈ reducedFormFinset D := by
  obtain ⟨ha, hb, hc, hdisc, hb2, hba⟩ := (mem_reducedFormFinset hD_pos).mp hf
  rw [mem_reducedFormFinset hD_pos]
  have hmir := miracle_red_identity hdisc
  have hbc : (b - 2 * c) ^ 2 < D := by nlinarith
  exact ⟨hc, hb, ha, by linarith, hb2, hbc⟩

private lemma redStep_mem_reducedFormFinset {D a b c : ℤ} (hD_pos : 0 < D)
    (hD_nsq : ¬ IsSquare D) (hf : (a, b, c) ∈ reducedFormFinset D) :
    redStep D (a, b, c) ∈ reducedFormFinset D := by
  obtain ⟨ha, hb, hc, hdisc, hb2, hba⟩ := (mem_reducedFormFinset hD_pos).mp hf
  set s : ℤ := ((Nat.sqrt D.toNat : ℕ) : ℤ)
  set n := stepN D a b
  have hn2 : 2 ≤ n := stepN_ge_two hD_pos hD_nsq hf
  obtain ⟨hn_lo, hn_hi⟩ := stepN_bounds (D := D) (b := b) ha
  obtain ⟨hs_lt, hs_gt⟩ := intSqrt_sq_lt hD_pos hD_nsq
  obtain ⟨hba_lo, hba_hi⟩ := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mp hba
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  dsimp only [redStep]
  rw [mem_reducedFormFinset hD_pos]
  have hb2_gt_s : s < 2 * a * n - b := by linarith
  have hb2_pos : 0 < 2 * a * n - b := by linarith
  have hb2_sq : D < (2 * a * n - b) ^ 2 := by nlinarith
  have hdisc2 : (2 * a * n - b) ^ 2 - 4 * (a * n ^ 2 - b * n + c) * a = D := by
    linear_combination hdisc
  have ha2_pos : 0 < a * n ^ 2 - b * n + c := by nlinarith
  have hba2_le : (2 * a * n - b) - 2 * a ≤ s := by nlinarith
  have hba2_ge : -s ≤ (2 * a * n - b) - 2 * a := by nlinarith
  have hba2_sq : ((2 * a * n - b) - 2 * a) ^ 2 < D :=
    (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mpr ⟨hba2_ge, hba2_le⟩
  have hmir := miracle_red_identity (a := a) (b := 2 * a * n - b)
    (c := a * n ^ 2 - b * n + c) (D := D) (by linarith)
  have hred2 : ((2 * a * n - b) - 2 * (a * n ^ 2 - b * n + c)) ^ 2 < D := by
    nlinarith only [hmir, ha, hb2_sq, hba2_sq]
  exact ⟨ha2_pos, hb2_pos, ha, hdisc2, hb2_sq, hred2⟩

private lemma swap_redStep_involutive {D : ℤ} (hD_pos : 0 < D) (hD_nsq : ¬ IsSquare D)
    {f : ℤ × ℤ × ℤ} (hf : f ∈ reducedFormFinset D) :
    let g := redStep D f
    redStep D (g.2.2, g.2.1, g.1) = (f.2.2, f.2.1, f.1) := by
  rcases f with ⟨a, b, c⟩
  obtain ⟨ha, hb, hc, hdisc, hb2, hba⟩ := (mem_reducedFormFinset hD_pos).mp hf
  set s : ℤ := ((Nat.sqrt D.toNat : ℕ) : ℤ)
  set n := stepN D a b
  obtain ⟨hs_lt, hs_gt⟩ := intSqrt_sq_lt hD_pos hD_nsq
  obtain ⟨hba_lo, hba_hi⟩ := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mp hba
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have hb_gt_s : s < b := by nlinarith
  dsimp only [redStep]
  have hn'_eq : stepN D a (2 * a * n - b) = n := by
    obtain ⟨hlo, hhi⟩ := stepN_bounds (D := D) (b := 2 * a * n - b) ha
    have h2a_pos : 0 < 2 * a := by omega
    have h1 : 2 * a * (n - 1) ≤ (2 * a * n - b) + s := by nlinarith
    have h2 : (2 * a * n - b) + s < 2 * a * n := by nlinarith
    have hlt1 : stepN D a (2 * a * n - b) - 1 < n := by nlinarith
    have hlt2 : n - 1 < stepN D a (2 * a * n - b) := by nlinarith
    omega
  rw [hn'_eq]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

private lemma redStep_bijOn {D : ℤ} (hD_pos : 0 < D) (hD_nsq : ¬ IsSquare D) :
    Set.BijOn (redStep D) (reducedFormFinset D : Set (ℤ × ℤ × ℤ))
      (reducedFormFinset D : Set (ℤ × ℤ × ℤ)) := by
  refine ⟨fun f hf ↦ ?_, fun f₁ hf₁ f₂ hf₂ heq ↦ ?_, fun g hg ↦ ?_⟩
  · rcases f with ⟨a, b, c⟩
    exact redStep_mem_reducedFormFinset hD_pos hD_nsq hf
  · have h1 := swap_redStep_involutive hD_pos hD_nsq hf₁
    have h2 := swap_redStep_involutive hD_pos hD_nsq hf₂
    rw [heq] at h1
    have hsw : (f₁.2.2, f₁.2.1, f₁.1) = (f₂.2.2, f₂.2.1, f₂.1) := h1.symm.trans h2
    rcases f₁ with ⟨a₁, b₁, c₁⟩; rcases f₂ with ⟨a₂, b₂, c₂⟩
    simp only [Prod.mk.injEq] at hsw
    exact Prod.ext hsw.2.2 (Prod.ext hsw.2.1 hsw.1)
  · rcases g with ⟨a, b, c⟩
    have hg_sw : (c, b, a) ∈ reducedFormFinset D := swap_mem_reducedFormFinset hD_pos hg
    let f' := redStep D (c, b, a)
    have hf'_mem : f' ∈ reducedFormFinset D := redStep_mem_reducedFormFinset hD_pos hD_nsq hg_sw
    let f := (f'.2.2, f'.2.1, f'.1)
    have hf_mem : f ∈ reducedFormFinset D := swap_mem_reducedFormFinset hD_pos hf'_mem
    refine ⟨f, hf_mem, ?_⟩
    exact swap_redStep_involutive hD_pos hD_nsq hg_sw

/-! ### 3. Finite Telescoping Identity at $s = -1$ -/

private lemma sum_Ico_one_poly (a b c : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    6 * ∑ j ∈ Finset.Ico 1 n, (a + b * (j : ℚ) - a * (j : ℚ) ^ 2 - c) =
      6 * (a - c) * ((n : ℚ) - 1) + 3 * b * (n : ℚ) * ((n : ℚ) - 1) -
        a * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, mul_add, ih]
    push_cast
    ring

private lemma telescoping_form_step {a b c n : ℚ} (ha : a ≠ 0) :
    let b₂ := 2 * a * n - b
    let a₂ := a * n ^ 2 - b * n + c
    let c₂ := a
    let P := (b ^ 3 - 6 * a * b * c) / (1440 * a ^ 2) +
      (b₂ ^ 3 - 6 * a₂ * b₂ * c₂) / (1440 * c₂ ^ 2) + b / 144
    (6 * (a - c) * (n - 1) + 3 * b * n * (n - 1) - a * n * (n - 1) * (2 * n - 1)) / 720 - P =
      (3 * (a₂ - a) + 3 * (c - c₂) + (5 / 2 : ℚ) * (b₂ - b)) / 720 := by
  dsimp only
  field_simp [ha]
  ring

private lemma sum_div_divisors_eq_sigma (M : ℕ) :
    ∑ a ∈ M.divisors, (M / a : ℚ) = (ArithmeticFunction.sigma 1 M : ℚ) := by
  rw [ArithmeticFunction.sigma_apply]
  push_cast
  refine Finset.sum_bij (fun a _ ↦ M / a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Nat.mem_divisors] at ha ⊢
    exact ⟨Nat.div_dvd_of_dvd ha.1, ha.2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Nat.mem_divisors] at ha₁ ha₂
    have h1 : a₁ * (M / a₁) = M := Nat.mul_div_cancel' ha₁.1
    have h2 : a₂ * (M / a₂) = M := Nat.mul_div_cancel' ha₂.1
    have hq_pos : 0 < M / a₁ :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₁.2) ha₁.1)
        (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ha₁))
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨M / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩, ?_⟩
    exact Nat.div_div_self hd.1 hd.2
  · intro a ha
    rw [Nat.mem_divisors] at ha
    have ha_pos : 0 < a := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ha)
    rw [pow_one, Nat.cast_div ha.1 (Nat.cast_ne_zero.mpr ha_pos.ne')]

/-- **Finite telescoping identity at $s = -1$** (Zagier 1976, §2): for every positive non-square
integer $D > 0$ with $D \equiv 0$ or $1 \pmod{4}$,
$$\sum_{(a, b, c) \in S_{\mathrm{red}}(D)}
    \left(\frac{b^3 - 6abc}{1440\,a^2} + \frac{b^3 - 6abc}{1440\,c^2} + \frac{b}{144}\right)
  = \frac{1}{60}
    \sum_{\substack{k \in [-D, D],\; k^2 < D \\ k^2 \equiv D \pmod{4}}}
      \sigma_1\!\left(\frac{D - k^2}{4}\right).$$ -/
theorem sum_reducedForm_shintaniNegOne_eq_siegelZagier {D : ℤ} (hD_pos : 0 < D)
    (hD_nsq : ¬ IsSquare D) :
    ∑ f ∈ reducedFormFinset D,
        (((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
            (1440 * (f.1 : ℚ) ^ 2) +
          ((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
            (1440 * (f.2.2 : ℚ) ^ 2) +
          (f.2.1 : ℚ) / 144) =
      (1 / 60 : ℚ) *
        ∑ k ∈ (Finset.Icc (-D) D).filter (fun k : ℤ ↦ k ^ 2 < D ∧ k ^ 2 ≡ D [ZMOD 4]),
          (ArithmeticFunction.sigma 1 ((D - k ^ 2) / 4).toNat : ℚ) := by
  set S := reducedFormFinset D
  set s : ℤ := ((Nat.sqrt D.toNat : ℕ) : ℤ)
  have hbij := redStep_bijOn hD_pos hD_nsq
  -- Step 1: Reindex the 1/c^2 term by redStep D
  have hshift_c :
      ∑ f ∈ S, ((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
          (1440 * (f.2.2 : ℚ) ^ 2) =
      ∑ f ∈ S, (((redStep D f).2.1 : ℚ) ^ 3 -
          6 * ((redStep D f).1 : ℚ) * ((redStep D f).2.1 : ℚ) * ((redStep D f).2.2 : ℚ)) /
          (1440 * ((redStep D f).2.2 : ℚ) ^ 2) := by
    refine (Finset.sum_bij (fun f _ ↦ redStep D f) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro f hf; exact hbij.1 hf
    · intro f₁ hf₁ f₂ hf₂ heq; exact hbij.2.1 hf₁ hf₂ heq
    · intro g hg; obtain ⟨f, hf, rfl⟩ := hbij.2.2 hg; exact ⟨f, hf, rfl⟩
  -- Step 2: Reindex telescoping difference sums to 0
  have htel :
      ∑ f ∈ S, (3 * (((redStep D f).1 : ℚ) - (f.1 : ℚ)) +
        3 * ((f.2.2 : ℚ) - ((redStep D f).2.2 : ℚ)) +
        (5 / 2 : ℚ) * (((redStep D f).2.1 : ℚ) - (f.2.1 : ℚ))) / 720 = 0 := by
    have hsum_eq : ∀ g : ℤ × ℤ × ℤ → ℚ,
        ∑ f ∈ S, g (redStep D f) = ∑ f ∈ S, g f := by
      intro g
      refine Finset.sum_bij (fun f _ ↦ redStep D f) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro f hf; exact hbij.1 hf
      · intro f₁ hf₁ f₂ hf₂ heq; exact hbij.2.1 hf₁ hf₂ heq
      · intro y hy; obtain ⟨f, hf, rfl⟩ := hbij.2.2 hy; exact ⟨f, hf, rfl⟩
    have h1 := hsum_eq (fun f ↦ (f.1 : ℚ))
    have h2 := hsum_eq (fun f ↦ (f.2.2 : ℚ))
    have h3 := hsum_eq (fun f ↦ (f.2.1 : ℚ))
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  -- Step 3: Express LHS as (1/120) * ∑_{f ∈ S} ∑_{1 ≤ j < n(f)} (a + b*j - a*j^2 - c)
  have hlhs_eq :
      ∑ f ∈ S,
        (((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
            (1440 * (f.1 : ℚ) ^ 2) +
          ((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
            (1440 * (f.2.2 : ℚ) ^ 2) +
          (f.2.1 : ℚ) / 144) =
      (1 / 120 : ℚ) *
        ∑ f ∈ S, ∑ j ∈ Finset.Ico 1 (stepN D f.1 f.2.1).toNat,
          ((f.1 : ℚ) + (f.2.1 : ℚ) * (j : ℚ) -
            (f.1 : ℚ) * (j : ℚ) ^ 2 - (f.2.2 : ℚ)) := by
    have hcomb :
        ∑ f ∈ S,
          (((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
              (1440 * (f.1 : ℚ) ^ 2) +
            ((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
              (1440 * (f.2.2 : ℚ) ^ 2) +
            (f.2.1 : ℚ) / 144) =
        ∑ f ∈ S,
          (((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
              (1440 * (f.1 : ℚ) ^ 2) +
            (((redStep D f).2.1 : ℚ) ^ 3 -
              6 * ((redStep D f).1 : ℚ) * ((redStep D f).2.1 : ℚ) * ((redStep D f).2.2 : ℚ)) /
              (1440 * ((redStep D f).2.2 : ℚ) ^ 2) +
            (f.2.1 : ℚ) / 144) := by
      simp only [Finset.sum_add_distrib]
      rw [hshift_c]
    rw [hcomb, ← sub_eq_zero, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← neg_eq_zero, ← Finset.sum_neg_distrib, ← htel]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rcases f with ⟨a, b, c⟩
    obtain ⟨ha, _, _, _, _, _⟩ := (mem_reducedFormFinset hD_pos).mp hf
    have hn2 : 2 ≤ stepN D a b := stepN_ge_two hD_pos hD_nsq hf
    have hn_nat : 1 ≤ (stepN D a b).toNat := by omega
    have hn_cast : (((stepN D a b).toNat : ℕ) : ℚ) = (stepN D a b : ℚ) := by
      have : ((stepN D a b).toNat : ℤ) = stepN D a b := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hpoly := sum_Ico_one_poly (a : ℚ) (b : ℚ) (c : ℚ) (stepN D a b).toNat hn_nat
    rw [hn_cast] at hpoly
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hstep := telescoping_form_step (a := (a : ℚ)) (b := (b : ℚ)) (c := (c : ℚ))
      (n := (stepN D a b : ℚ)) haQ
    dsimp only [redStep] at hstep ⊢
    push_cast
    linarith
  rw [hlhs_eq]
  -- Step 4: Biject {(f, j) : f ∈ S, 1 ≤ j < n(f)} onto {(k, a) : k ∈ K, a ∣ M_k}
  set K := (Finset.Icc (-D) D).filter (fun k : ℤ ↦ k ^ 2 < D ∧ k ^ 2 ≡ D [ZMOD 4])
  have hsigma :
      ∑ f ∈ S, ∑ j ∈ Finset.Ico 1 (stepN D f.1 f.2.1).toNat,
          ((f.1 : ℚ) + (f.2.1 : ℚ) * (j : ℚ) - (f.1 : ℚ) * (j : ℚ) ^ 2 - (f.2.2 : ℚ)) =
      ∑ k ∈ K, ∑ a ∈ ((D - k ^ 2) / 4).toNat.divisors,
          (((a : ℕ) : ℚ) + ((((D - k ^ 2) / 4).toNat / a : ℕ) : ℚ)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.1.2.1 - 2 * x.1.1 * (x.2 : ℤ), x.1.1.toNat⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨⟨a, b, c⟩, j⟩
      rw [Finset.mem_sigma, Finset.mem_Ico] at hx
      dsimp only at hx
      obtain ⟨ha, hb, hc, hdisc, hb2, hba⟩ := (mem_reducedFormFinset hD_pos).mp hx.1
      obtain ⟨hn_lo, hn_hi⟩ := stepN_bounds (D := D) (b := b) ha
      obtain ⟨hba_lo, hba_hi⟩ := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mp hba
      have hn2 : 2 ≤ stepN D a b := stepN_ge_two hD_pos hD_nsq hx.1
      have hj_lt : (j : ℤ) ≤ stepN D a b - 1 := by omega
      have hj_ge : (1 : ℤ) ≤ (j : ℤ) := by omega
      set k := b - 2 * a * (j : ℤ)
      have hk_lo : -s ≤ k := by dsimp only [k]; nlinarith only [ha, hn_lo, hj_lt]
      have hk_hi : k ≤ s := by dsimp only [k]; nlinarith only [ha, hba_hi, hj_ge]
      have hk_sq : k ^ 2 < D := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mpr ⟨hk_lo, hk_hi⟩
      have hk_Icc : k ∈ Finset.Icc (-D) D := by
        rw [Finset.mem_Icc]
        constructor <;> nlinarith only [hD_pos, hk_sq]
      have hdiff : D - k ^ 2 = 4 * a * (b * (j : ℤ) - a * (j : ℤ) ^ 2 - c) := by
        dsimp only [k]; linear_combination -hdisc
      have hk_mod : k ^ 2 ≡ D [ZMOD 4] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨a * (b * (j : ℤ) - a * (j : ℤ) ^ 2 - c), by linarith⟩
      have hM_eq : (D - k ^ 2) / 4 = a * (b * (j : ℤ) - a * (j : ℤ) ^ 2 - c) := by
        rw [hdiff, mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
      have hM_mul : 4 * ((D - k ^ 2) / 4) = D - k ^ 2 := by rw [hM_eq, hdiff]; ring
      have hM_pos : 0 < (D - k ^ 2) / 4 := by omega
      rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
      dsimp only
      refine ⟨⟨hk_Icc, hk_sq, hk_mod⟩, ?_, by omega⟩
      have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
      have hdivZ : (a.toNat : ℤ) ∣ (((D - k ^ 2) / 4).toNat : ℤ) := by
        rw [ha_cast, Int.toNat_of_nonneg hM_pos.le, hM_eq]
        exact dvd_mul_right _ _
      exact Int.ofNat_dvd.mp hdivZ
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases x₁ with ⟨⟨a₁, b₁, c₁⟩, j₁⟩
      rcases x₂ with ⟨⟨a₂, b₂, c₂⟩, j₂⟩
      rw [Finset.mem_sigma, Finset.mem_Ico] at hx₁ hx₂
      dsimp only at hx₁ hx₂
      obtain ⟨ha₁, hb₁, hc₁, hdisc₁, hb2₁, hba₁⟩ :=
        (mem_reducedFormFinset hD_pos).mp hx₁.1
      obtain ⟨ha₂, hb₂, hc₂, hdisc₂, hb2₂, hba₂⟩ :=
        (mem_reducedFormFinset hD_pos).mp hx₂.1
      have hk_eq : b₁ - 2 * a₁ * (j₁ : ℤ) = b₂ - 2 * a₂ * (j₂ : ℤ) :=
        congrArg Sigma.fst heq
      have ha_nat_eq : a₁.toNat = a₂.toNat := by
        have h := congrArg Sigma.snd heq
        simpa using h
      have ha_eq : a₁ = a₂ := by omega
      subst ha_eq
      obtain ⟨hs_lt, hs_gt⟩ := intSqrt_sq_lt hD_pos hD_nsq
      have hs_nn : 0 ≤ s := Nat.cast_nonneg _
      have hb1_gt : s < b₁ := by nlinarith only [hs_lt, hs_nn, hb₁, hb2₁]
      have hb2_gt : s < b₂ := by nlinarith only [hs_lt, hs_nn, hb₂, hb2₂]
      obtain ⟨_, hba1_hi⟩ := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mp hba₁
      obtain ⟨_, hba2_hi⟩ := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mp hba₂
      have hj_eqZ : (j₁ : ℤ) = (j₂ : ℤ) := by
        have hlt1 : 2 * a₁ * ((j₁ : ℤ) - (j₂ : ℤ)) < 2 * a₁ := by linarith
        have hlt2 : -(2 * a₁) < 2 * a₁ * ((j₁ : ℤ) - (j₂ : ℤ)) := by linarith
        nlinarith only [ha₁, hlt1, hlt2]
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq
      have hb_eq : b₁ = b₂ := by linarith
      subst hb_eq
      have hc_eq : c₁ = c₂ := by nlinarith only [ha₁, hdisc₁, hdisc₂]
      subst hc_eq
      rfl
    · intro y hy
      rcases y with ⟨k, a⟩
      rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hy
      dsimp only at hy
      obtain ⟨⟨_, hk_sq, hk_mod⟩, ha_dvd, hM_ne⟩ := hy
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨ha_dvd, hM_ne⟩)
      obtain ⟨hk_lo, hk_hi⟩ := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mp hk_sq
      have h4_dvd : (4 : ℤ) ∣ D - k ^ 2 := Int.modEq_iff_dvd.mp hk_mod
      have hM_mul : 4 * ((D - k ^ 2) / 4) = D - k ^ 2 := by omega
      have hM_pos : 0 < (D - k ^ 2) / 4 := by omega
      have hM_cast : (((D - k ^ 2) / 4).toNat : ℤ) = (D - k ^ 2) / 4 :=
        Int.toNat_of_nonneg hM_pos.le
      have ha_dvdZ : (a : ℤ) ∣ (D - k ^ 2) / 4 := by
        rw [← hM_cast]; exact Int.ofNat_dvd.mpr ha_dvd
      obtain ⟨q, hq⟩ := ha_dvdZ
      set jZ : ℤ := (s - k) / (2 * (a : ℤ)) + 1
      have h2a_pos : 0 < 2 * (a : ℤ) := by omega
      have hj_div := Int.mul_ediv_add_emod (s - k) (2 * (a : ℤ))
      have hj_mod_nn := Int.emod_nonneg (s - k) h2a_pos.ne'
      have hj_mod_lt := Int.emod_lt_of_pos (s - k) h2a_pos
      have hj_lo : 2 * (a : ℤ) * (jZ - 1) ≤ s - k := by
        dsimp only [jZ]; linarith
      have hj_hi : s - k < 2 * (a : ℤ) * jZ := by
        dsimp only [jZ]; linarith
      have hj_ge1 : 1 ≤ jZ := by nlinarith only [h2a_pos, hk_hi, hj_hi]
      set b : ℤ := k + 2 * (a : ℤ) * jZ
      set c : ℤ := (a : ℤ) * jZ ^ 2 + k * jZ - q
      obtain ⟨hs_lt, hs_gt⟩ := intSqrt_sq_lt hD_pos hD_nsq
      have hs_nn : 0 ≤ s := Nat.cast_nonneg _
      have hb_gt_s : s < b := by dsimp only [b]; linarith
      have hb_pos : 0 < b := by linarith
      have hb_sq : D < b ^ 2 := by nlinarith only [hs_gt, hs_nn, hb_gt_s]
      have hba_le : b - 2 * (a : ℤ) ≤ s := by dsimp only [b]; linarith
      have hba_ge : -s ≤ b - 2 * (a : ℤ) := by
        dsimp only [b]; nlinarith only [hk_lo, h2a_pos, hj_ge1]
      have hba_sq : (b - 2 * (a : ℤ)) ^ 2 < D :=
        (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mpr ⟨hba_ge, hba_le⟩
      have hdisc : b ^ 2 - 4 * (a : ℤ) * c = D := by
        dsimp only [b, c]
        linear_combination hM_mul - 4 * hq
      have hc_pos : 0 < c := by nlinarith only [h2a_pos, hb_sq, hdisc]
      have hf_mem : ((a : ℤ), b, c) ∈ S :=
        (mem_reducedFormFinset hD_pos).mpr ⟨by omega, hb_pos, hc_pos, hdisc, hb_sq, hba_sq⟩
      have hj_lt_n : jZ < stepN D (a : ℤ) b := by
        obtain ⟨_, hn_hi⟩ := stepN_bounds (D := D) (b := b) (by omega : (0 : ℤ) < (a : ℤ))
        have : 2 * (a : ℤ) * jZ ≤ b + s := by dsimp only [b]; linarith
        nlinarith only [h2a_pos, hn_hi, this]
      have hn_pos : 0 ≤ stepN D (a : ℤ) b := by omega
      refine ⟨⟨((a : ℤ), b, c), jZ.toNat⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Ico]
        dsimp only
        exact ⟨hf_mem, by omega, by omega⟩
      · have hj_cast : (jZ.toNat : ℤ) = jZ := Int.toNat_of_nonneg (by omega)
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · dsimp only [b]; rw [hj_cast]; ring
        · simp
    · intro x hx
      rcases x with ⟨⟨a, b, c⟩, j⟩
      rw [Finset.mem_sigma, Finset.mem_Ico] at hx
      dsimp only at hx
      obtain ⟨ha, hb, hc, hdisc, hb2, hba⟩ := (mem_reducedFormFinset hD_pos).mp hx.1
      set k := b - 2 * a * (j : ℤ)
      have hdiff : D - k ^ 2 = 4 * a * (b * (j : ℤ) - a * (j : ℤ) ^ 2 - c) := by
        dsimp only [k]; linear_combination -hdisc
      have hM_eq : (D - k ^ 2) / 4 = a * (b * (j : ℤ) - a * (j : ℤ) ^ 2 - c) := by
        rw [hdiff, mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
      have hq_nn : 0 ≤ b * (j : ℤ) - a * (j : ℤ) ^ 2 - c := by
        obtain ⟨hn_lo, _⟩ := stepN_bounds (D := D) (b := b) ha
        obtain ⟨hba_lo, hba_hi⟩ := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mp hba
        have hn2 : 2 ≤ stepN D a b := stepN_ge_two hD_pos hD_nsq hx.1
        have hj_le : (j : ℤ) ≤ stepN D a b - 1 := by omega
        have hj_ge : (1 : ℤ) ≤ (j : ℤ) := by omega
        have hk_lo : -s ≤ k := by dsimp only [k]; nlinarith only [ha, hn_lo, hj_le]
        have hk_hi : k ≤ s := by dsimp only [k]; nlinarith only [ha, hba_hi, hj_ge]
        have hk_sq : k ^ 2 < D := (sq_lt_iff_abs_le_sqrt hD_pos hD_nsq).mpr ⟨hk_lo, hk_hi⟩
        nlinarith only [ha, hk_sq, hdiff]
      have hdiv_nat : ((D - k ^ 2) / 4).toNat / a.toNat =
          (b * (j : ℤ) - a * (j : ℤ) ^ 2 - c).toNat := by
        have hprod : ((D - k ^ 2) / 4).toNat =
            a.toNat * (b * (j : ℤ) - a * (j : ℤ) ^ 2 - c).toNat := by
          have : (((D - k ^ 2) / 4).toNat : ℤ) =
              ((a.toNat * (b * (j : ℤ) - a * (j : ℤ) ^ 2 - c).toNat : ℕ) : ℤ) := by
            push_cast
            rw [Int.toNat_of_nonneg (by nlinarith only [hM_eq, ha, hq_nn]),
              Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hq_nn, hM_eq]
          exact Int.ofNat.inj this
        rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
      have ha_Q : (a.toNat : ℚ) = (a : ℚ) := by
        have : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
        exact_mod_cast this
      have hq_Q : (((b * (j : ℤ) - a * (j : ℤ) ^ 2 - c).toNat : ℕ) : ℚ) =
          (b : ℚ) * (j : ℚ) - (a : ℚ) * (j : ℚ) ^ 2 - (c : ℚ) := by
        have : ((b * (j : ℤ) - a * (j : ℤ) ^ 2 - c).toNat : ℤ) =
            b * (j : ℤ) - a * (j : ℤ) ^ 2 - c := Int.toNat_of_nonneg hq_nn
        have hQ : (((b * (j : ℤ) - a * (j : ℤ) ^ 2 - c).toNat : ℕ) : ℚ) =
            ((b * (j : ℤ) - a * (j : ℤ) ^ 2 - c : ℤ) : ℚ) := by exact_mod_cast this
        rw [hQ]; push_cast; ring
      dsimp only
      rw [hdiv_nat, ha_Q, hq_Q]
      ring
  rw [hsigma]
  have hdouble :
      ∑ k ∈ K, ∑ a ∈ ((D - k ^ 2) / 4).toNat.divisors,
          (((a : ℕ) : ℚ) + ((((D - k ^ 2) / 4).toNat / a : ℕ) : ℚ)) =
      2 * ∑ k ∈ K, (ArithmeticFunction.sigma 1 ((D - k ^ 2) / 4).toNat : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_add_distrib]
    have hdiv_sum :
        ∑ x ∈ ((D - k ^ 2) / 4).toNat.divisors, ((((D - k ^ 2) / 4).toNat / x : ℕ) : ℚ) =
        ∑ x ∈ ((D - k ^ 2) / 4).toNat.divisors,
          ((((D - k ^ 2) / 4).toNat : ℕ) : ℚ) / ((x : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_dvd := (Nat.mem_divisors.mp hx).1
      have hx_ne : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hx).ne'
      exact Nat.cast_div hx_dvd hx_ne
    rw [hdiv_sum, sum_div_divisors_eq_sigma]
    have hsig : ∑ a ∈ ((D - k ^ 2) / 4).toNat.divisors, ((a : ℕ) : ℚ) =
        (ArithmeticFunction.sigma 1 ((D - k ^ 2) / 4).toNat : ℚ) := by
      rw [ArithmeticFunction.sigma_apply]; simp
    rw [hsig]; ring
  rw [hdouble]; ring

/-! ### 4. Primitive Representations and Reduced-Basis Bijection -/

private lemma not_isSquare_mul_sq_eq_sq {D x y : ℤ} (hD_nsq : ¬ IsSquare D)
    (hy : y ≠ 0) (heq : x ^ 2 = D * y ^ 2) : False := by
  have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  set q : ℚ := (x : ℚ) / (y : ℚ)
  have hq2 : q ^ 2 = (D : ℚ) := by
    dsimp only [q]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hyQ)]
    exact_mod_cast heq
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum_eq : (q.num : ℤ) ^ 2 = D * (q.den : ℤ) ^ 2 := by
    have h : (q.num : ℚ) ^ 2 = (D : ℚ) * (q.den : ℚ) ^ 2 := by
      rw [← hq2, ← mul_pow, Rat.mul_den_eq_num]
    exact_mod_cast h
  have hdvd : (q.den : ℤ) ∣ (q.num : ℤ) ^ 2 := ⟨D * (q.den : ℤ), by linarith⟩
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 2 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_pow] using h1
  have hden_dvd_one : q.den ∣ 1 := by
    have hcop2 : Nat.Coprime q.den (q.num.natAbs ^ 2) := (hcop.symm).pow_right 2
    exact hcop2.dvd_of_dvd_mul_right (by simpa using hdvd_nat)
  have hden_one : q.den = 1 := Nat.eq_one_of_dvd_one hden_dvd_one
  rw [hden_one] at hnum_eq
  exact hD_nsq ⟨q.num, by simp only [sq, Nat.cast_one, mul_one] at hnum_eq; linarith⟩

private def quadForm (m : ℕ) (B C : ℤ) (v : ℤ × ℤ) : ℤ :=
  (m : ℤ) * v.1 ^ 2 + B * v.1 * v.2 + C * v.2 ^ 2

private def bilinForm (m : ℕ) (B C : ℤ) (u v : ℤ × ℤ) : ℤ :=
  2 * (m : ℤ) * u.1 * v.1 + B * (u.1 * v.2 + u.2 * v.1) + 2 * C * u.2 * v.2

private noncomputable def linPlus (D : ℤ) (m : ℕ) (B : ℤ) (v : ℤ × ℤ) : ℝ :=
  2 * (m : ℝ) * (v.1 : ℝ) + ((B : ℝ) + Real.sqrt (D : ℝ)) * (v.2 : ℝ)

private noncomputable def linMinus (D : ℤ) (m : ℕ) (B : ℤ) (v : ℤ × ℤ) : ℝ :=
  2 * (m : ℝ) * (v.1 : ℝ) + ((B : ℝ) - Real.sqrt (D : ℝ)) * (v.2 : ℝ)

private lemma linPlus_mul_linMinus {D B C : ℤ} {m : ℕ} (hD : 0 < D)
    (hdisc : B ^ 2 - 4 * (m : ℤ) * C = D) (v : ℤ × ℤ) :
    linPlus D m B v * linMinus D m B v = 4 * (m : ℝ) * (quadForm m B C v : ℝ) := by
  unfold linPlus linMinus quadForm
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by positivity)
  have hdiscR : (B : ℝ) ^ 2 - 4 * (m : ℝ) * (C : ℝ) = (D : ℝ) := by exact_mod_cast hdisc
  push_cast
  linear_combination -(v.2 : ℝ) ^ 2 * hsq + (v.2 : ℝ) ^ 2 * hdiscR

private lemma lin_cross_add {D B C : ℤ} {m : ℕ} (hD : 0 < D)
    (hdisc : B ^ 2 - 4 * (m : ℤ) * C = D) (u v : ℤ × ℤ) :
    linPlus D m B u * linMinus D m B v + linMinus D m B u * linPlus D m B v =
      4 * (m : ℝ) * (bilinForm m B C u v : ℝ) := by
  unfold linPlus linMinus bilinForm
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by positivity)
  have hdiscR : (B : ℝ) ^ 2 - 4 * (m : ℝ) * (C : ℝ) = (D : ℝ) := by exact_mod_cast hdisc
  push_cast
  linear_combination -2 * (u.2 : ℝ) * (v.2 : ℝ) * hsq + 2 * (u.2 : ℝ) * (v.2 : ℝ) * hdiscR

private lemma lin_cross_sub {D B : ℤ} {m : ℕ} (u v : ℤ × ℤ) :
    linMinus D m B u * linPlus D m B v - linPlus D m B u * linMinus D m B v =
      4 * (m : ℝ) * Real.sqrt (D : ℝ) * ((u.1 * v.2 - u.2 * v.1 : ℤ) : ℝ) := by
  unfold linPlus linMinus
  push_cast
  ring

private lemma linPlus_sub_linMinus {D B : ℤ} {m : ℕ} (v : ℤ × ℤ) :
    linPlus D m B v - linMinus D m B v = 2 * Real.sqrt (D : ℝ) * (v.2 : ℝ) := by
  unfold linPlus linMinus
  ring

private lemma linPlus_ne_zero {D B C : ℤ} {m : ℕ} (hD_pos : 0 < D) (hD_nsq : ¬ IsSquare D)
    (hm : 0 < m) (hdisc : B ^ 2 - 4 * (m : ℤ) * C = D) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    linPlus D m B v ≠ 0 ∧ linMinus D m B v ≠ 0 := by
  have hQ_ne : quadForm m B C v ≠ 0 := by
    intro h0
    have hid : (2 * (m : ℤ) * v.1 + B * v.2) ^ 2 = D * v.2 ^ 2 := by
      have : 4 * (m : ℤ) * quadForm m B C v =
          (2 * (m : ℤ) * v.1 + B * v.2) ^ 2 - D * v.2 ^ 2 := by
        unfold quadForm; linear_combination -v.2 ^ 2 * hdisc
      rw [h0, mul_zero] at this
      linarith
    by_cases hv2 : v.2 = 0
    · rw [hv2] at hid
      have h0' : 2 * (m : ℤ) * v.1 = 0 := sq_eq_zero_iff.mp (by simpa using hid)
      have hv1 : v.1 = 0 := by
        rcases mul_eq_zero.mp h0' with h2m | hv1
        · omega
        · exact hv1
      exact hv (Prod.ext hv1 hv2)
    · exact not_isSquare_mul_sq_eq_sq hD_nsq hv2 hid
  have hprod := linPlus_mul_linMinus hD_pos hdisc v
  have hne : 4 * (m : ℝ) * (quadForm m B C v : ℝ) ≠ 0 := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hQR : (quadForm m B C v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hQ_ne
    positivity
  rw [← hprod] at hne
  exact mul_ne_zero_iff.mp hne

private def IsReducedBasis (D : ℤ) (m : ℕ) (B : ℤ) (u v : ℤ × ℤ) : Prop :=
  u.1 * v.2 - u.2 * v.1 = 1 ∧ u.2 ≤ 0 ∧ 1 ≤ v.2 ∧
    0 < linPlus D m B u ∧ linPlus D m B u < linPlus D m B v ∧
    0 < linMinus D m B v ∧ linMinus D m B v < linMinus D m B u

private lemma exists_isReducedBasis {D B C : ℤ} {m : ℕ} (hD_pos : 0 < D)
    (hD_nsq : ¬ IsSquare D) (hm : 0 < m) (hdisc : B ^ 2 - 4 * (m : ℤ) * C = D) :
    ∃ u v : ℤ × ℤ, IsReducedBasis D m B u v := by
  have hstep : ∀ N : ℕ, ∀ u v : ℤ × ℤ,
      (quadForm m B C u + quadForm m B C v).toNat ≤ N →
      u.1 * v.2 - u.2 * v.1 = 1 → u.2 ≤ 0 → 1 ≤ v.2 →
      0 < linPlus D m B u → 0 < linMinus D m B u →
      0 < linPlus D m B v → 0 < linMinus D m B v →
      ∃ u' v' : ℤ × ℤ, IsReducedBasis D m B u' v' := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u v hN hdet hu2 hv2 hpu hmu hpv hmv
      have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hpu_le_mu : linPlus D m B u ≤ linMinus D m B u := by
        have h := linPlus_sub_linMinus (D := D) (m := m) (B := B) u
        have hu2R : (u.2 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hu2
        nlinarith
      have hmv_lt_pv : linMinus D m B v < linPlus D m B v := by
        have h := linPlus_sub_linMinus (D := D) (m := m) (B := B) v
        have hv2R : (1 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hv2
        nlinarith
      have hQu_pos : 0 < quadForm m B C u := by
        have h := linPlus_mul_linMinus hD_pos hdisc u
        have : (0 : ℝ) < (quadForm m B C u : ℝ) := by nlinarith
        exact_mod_cast this
      have hQv_pos : 0 < quadForm m B C v := by
        have h := linPlus_mul_linMinus hD_pos hdisc v
        have : (0 : ℝ) < (quadForm m B C v : ℝ) := by nlinarith
        exact_mod_cast this
      by_cases h1 : linPlus D m B u < linPlus D m B v
      · by_cases h2 : linMinus D m B v < linMinus D m B u
        · exact ⟨u, v, hdet, hu2, hv2, hpu, h1, hmv, h2⟩
        · have hv_ne_u : (v.1 - u.1, v.2 - u.2) ≠ (0, 0) := by
            intro heq; simp only [Prod.mk.injEq] at heq; omega
          have hsub_ne := (linPlus_ne_zero hD_pos hD_nsq hm hdisc hv_ne_u).2
          have hmv'_eq : linMinus D m B (v.1 - u.1, v.2 - u.2) =
              linMinus D m B v - linMinus D m B u := by
            unfold linMinus; push_cast; ring
          have hpv'_eq : linPlus D m B (v.1 - u.1, v.2 - u.2) =
              linPlus D m B v - linPlus D m B u := by
            unfold linPlus; push_cast; ring
          have hmv' : 0 < linMinus D m B (v.1 - u.1, v.2 - u.2) := by
            rw [hmv'_eq] at hsub_ne ⊢
            have : linMinus D m B u ≤ linMinus D m B v := not_lt.mp h2
            exact lt_of_le_of_ne (by linarith) hsub_ne.symm
          have hpv' : 0 < linPlus D m B (v.1 - u.1, v.2 - u.2) := by rw [hpv'_eq]; linarith
          have hQv'_lt : quadForm m B C (v.1 - u.1, v.2 - u.2) < quadForm m B C v := by
            have h1 := linPlus_mul_linMinus hD_pos hdisc (v.1 - u.1, v.2 - u.2)
            have h2 := linPlus_mul_linMinus hD_pos hdisc v
            rw [hpv'_eq, hmv'_eq] at h1
            have : (quadForm m B C (v.1 - u.1, v.2 - u.2) : ℝ) < (quadForm m B C v : ℝ) := by
              nlinarith
            exact_mod_cast this
          have hQv'_pos : 0 < quadForm m B C (v.1 - u.1, v.2 - u.2) := by
            have h := linPlus_mul_linMinus hD_pos hdisc (v.1 - u.1, v.2 - u.2)
            have : (0 : ℝ) < (quadForm m B C (v.1 - u.1, v.2 - u.2) : ℝ) := by nlinarith
            exact_mod_cast this
          exact ih (quadForm m B C u + quadForm m B C (v.1 - u.1, v.2 - u.2)).toNat
            (by omega) u (v.1 - u.1, v.2 - u.2) le_rfl (by dsimp only; linear_combination hdet)
            hu2 (by dsimp only; omega) hpu hmu hpv' hmv'
      · have hu_ne_v : (u.1 - v.1, u.2 - v.2) ≠ (0, 0) := by
          intro heq; simp only [Prod.mk.injEq] at heq; omega
        have hsub_ne := (linPlus_ne_zero hD_pos hD_nsq hm hdisc hu_ne_v).1
        have hpu'_eq : linPlus D m B (u.1 - v.1, u.2 - v.2) =
            linPlus D m B u - linPlus D m B v := by
          unfold linPlus; push_cast; ring
        have hmu'_eq : linMinus D m B (u.1 - v.1, u.2 - v.2) =
            linMinus D m B u - linMinus D m B v := by
          unfold linMinus; push_cast; ring
        have hpu' : 0 < linPlus D m B (u.1 - v.1, u.2 - v.2) := by
          rw [hpu'_eq] at hsub_ne ⊢
          have : linPlus D m B v ≤ linPlus D m B u := not_lt.mp h1
          exact lt_of_le_of_ne (by linarith) hsub_ne.symm
        have hmu' : 0 < linMinus D m B (u.1 - v.1, u.2 - v.2) := by rw [hmu'_eq]; linarith
        have hQu'_lt : quadForm m B C (u.1 - v.1, u.2 - v.2) < quadForm m B C u := by
          have h1 := linPlus_mul_linMinus hD_pos hdisc (u.1 - v.1, u.2 - v.2)
          have h2 := linPlus_mul_linMinus hD_pos hdisc u
          rw [hpu'_eq, hmu'_eq] at h1
          have : (quadForm m B C (u.1 - v.1, u.2 - v.2) : ℝ) < (quadForm m B C u : ℝ) := by
            nlinarith
          exact_mod_cast this
        have hQu'_pos : 0 < quadForm m B C (u.1 - v.1, u.2 - v.2) := by
          have h := linPlus_mul_linMinus hD_pos hdisc (u.1 - v.1, u.2 - v.2)
          have : (0 : ℝ) < (quadForm m B C (u.1 - v.1, u.2 - v.2) : ℝ) := by nlinarith
          exact_mod_cast this
        exact ih (quadForm m B C (u.1 - v.1, u.2 - v.2) + quadForm m B C v).toNat
          (by omega) (u.1 - v.1, u.2 - v.2) v le_rfl (by dsimp only; linear_combination hdet)
          (by dsimp only; omega) hv2 hpu' hmu' hpv hmv
  -- Construct initial basis u₀ = (1, 0), v₀ = (|B| + s + 1, 1)
  set s : ℤ := ((Nat.sqrt D.toNat : ℕ) : ℤ)
  let u₀ : ℤ × ℤ := (1, 0)
  let v₀ : ℤ × ℤ := (|B| + s + 1, 1)
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_lt : Real.sqrt (D : ℝ) < (s : ℝ) + 1 := by
    have hs_gt := (intSqrt_sq_lt hD_pos hD_nsq).2
    have hDR : (D : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast hs_gt
    rw [Real.sqrt_lt' (by positivity)]
    exact hDR
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
  have hpu0 : 0 < linPlus D m B u₀ := by unfold linPlus; dsimp only [u₀]; push_cast; linarith
  have hmu0 : 0 < linMinus D m B u₀ := by unfold linMinus; dsimp only [u₀]; push_cast; linarith
  have hmv0 : 0 < linMinus D m B v₀ := by
    unfold linMinus; dsimp only [v₀]; push_cast
    have hB : -(abs (B : ℝ)) ≤ (B : ℝ) := neg_abs_le (B : ℝ)
    have hB_nn : 0 ≤ |(B : ℝ)| := abs_nonneg _
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    nlinarith [hmR, hB, hB_nn, hs_nn, hsqrt_lt]
  have hpv0 : 0 < linPlus D m B v₀ := by
    have h := linPlus_sub_linMinus (D := D) (m := m) (B := B) v₀
    dsimp only [v₀] at h
    push_cast at h
    linarith
  exact hstep (quadForm m B C u₀ + quadForm m B C v₀).toNat u₀ v₀ le_rfl
    (by norm_num [u₀, v₀]) (by norm_num [u₀]) (by norm_num [v₀]) hpu0 hmu0 hpv0 hmv0

private lemma isReducedBasis_unique {D B : ℤ} {m : ℕ} {u v u' v' : ℤ × ℤ}
    (h1 : IsReducedBasis D m B u v) (h2 : IsReducedBasis D m B u' v') :
    u' = u ∧ v' = v := by
  rcases h1 with ⟨hdet, hu2, hv2, hpu, hpu_lt, hmv, hmv_lt⟩
  rcases h2 with ⟨hdet', hu2', hv2', hpu', hpu'_lt, hmv', hmv'_lt⟩
  let x₀ : ℤ := u'.1 * v.2 - u'.2 * v.1
  let y₀ : ℤ := u.1 * u'.2 - u.2 * u'.1
  let x₁ : ℤ := v'.1 * v.2 - v'.2 * v.1
  let y₁ : ℤ := u.1 * v'.2 - u.2 * v'.1
  have hu'_eq1 : u'.1 = x₀ * u.1 + y₀ * v.1 := by
    dsimp only [x₀, y₀]; linear_combination -u'.1 * hdet
  have hu'_eq2 : u'.2 = x₀ * u.2 + y₀ * v.2 := by
    dsimp only [x₀, y₀]; linear_combination -u'.2 * hdet
  have hv'_eq1 : v'.1 = x₁ * u.1 + y₁ * v.1 := by
    dsimp only [x₁, y₁]; linear_combination -v'.1 * hdet
  have hv'_eq2 : v'.2 = x₁ * u.2 + y₁ * v.2 := by
    dsimp only [x₁, y₁]; linear_combination -v'.2 * hdet
  have hxy_det : x₀ * y₁ - y₀ * x₁ = 1 := by
    dsimp only [x₀, y₀, x₁, y₁]
    linear_combination (u'.1 * v'.2 - u'.2 * v'.1) * hdet + hdet'
  have hpu'_lin : linPlus D m B u' =
      (x₀ : ℝ) * linPlus D m B u + (y₀ : ℝ) * linPlus D m B v := by
    unfold linPlus; rw [hu'_eq1, hu'_eq2]; push_cast; ring
  have hmu'_lin : linMinus D m B u' =
      (x₀ : ℝ) * linMinus D m B u + (y₀ : ℝ) * linMinus D m B v := by
    unfold linMinus; rw [hu'_eq1, hu'_eq2]; push_cast; ring
  have hpv'_lin : linPlus D m B v' =
      (x₁ : ℝ) * linPlus D m B u + (y₁ : ℝ) * linPlus D m B v := by
    unfold linPlus; rw [hv'_eq1, hv'_eq2]; push_cast; ring
  have hmv'_lin : linMinus D m B v' =
      (x₁ : ℝ) * linMinus D m B u + (y₁ : ℝ) * linMinus D m B v := by
    unfold linMinus; rw [hv'_eq1, hv'_eq2]; push_cast; ring
  have hx0_pos : 1 ≤ x₀ := by
    by_contra hx0
    have hx0' : x₀ ≤ 0 := by omega
    by_cases hy0 : y₀ ≤ 0
    · have : (x₀ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hx0'
      have : (y₀ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hy0
      nlinarith only [this, ‹(x₀ : ℝ) ≤ 0›, hpu, hpu_lt, hpu', hpu'_lin]
    · have hy0' : 1 ≤ y₀ := by omega
      nlinarith only [hu2, hv2, hu2', hu'_eq2, hx0', hy0']
  have hy1_pos : 1 ≤ y₁ := by
    by_contra hy1
    have hy1' : y₁ ≤ 0 := by omega
    by_cases hx1 : x₁ ≤ 0
    · have : (x₁ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hx1
      have : (y₁ : ℝ) ≤ 0 := Int.cast_nonpos.mpr hy1'
      nlinarith only [this, ‹(x₁ : ℝ) ≤ 0›, hmv, hmv_lt, hmv', hmv'_lin]
    · have hx1' : 1 ≤ x₁ := by omega
      nlinarith only [hu2, hv2, hv2', hv'_eq2, hx1', hy1']
  have hy0_zero : y₀ = 0 := by
    by_contra hy0_ne
    rcases lt_or_gt_of_ne hy0_ne with hy0_neg | hy0_pos
    · have hx1_le : x₁ ≤ 0 := by nlinarith only [hx0_pos, hy1_pos, hy0_neg, hxy_det]
      by_cases hx1_z : x₁ = 0
      · have hprod1 : x₀ * y₁ = 1 := by
          rw [hx1_z, mul_zero, sub_zero] at hxy_det; exact hxy_det
        have hx0_one : x₀ = 1 := by nlinarith only [hx0_pos, hy1_pos, hprod1]
        have hx0R : (x₀ : ℝ) = 1 := by exact_mod_cast hx0_one
        have hy0R : (y₀ : ℝ) ≤ -1 := by exact_mod_cast (show y₀ ≤ -1 by omega)
        nlinarith only [hx0R, hy0R, hpu, hpu_lt, hpu', hpu'_lin]
      · have hx1_neg : x₁ ≤ -1 := by omega
        have hx0y0 : 1 ≤ x₀ + y₀ := by
          have h1 : (0 : ℝ) < ((x₀ + y₀ : ℤ) : ℝ) := by
            push_cast
            have hx0R : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hx0_pos
            have hy0R : (y₀ : ℝ) < 0 := by exact_mod_cast hy0_neg
            nlinarith only [hx0R, hy0R, hpu, hpu_lt, hpu', hpu'_lin]
          have h2 : (0 : ℤ) < x₀ + y₀ := by exact_mod_cast h1
          omega
        have hx1y1 : 1 ≤ x₁ + y₁ := by
          have h1 : (0 : ℝ) < ((x₁ + y₁ : ℤ) : ℝ) := by
            push_cast
            have hy1R : (1 : ℝ) ≤ (y₁ : ℝ) := by exact_mod_cast hy1_pos
            have hx1R : (x₁ : ℝ) < 0 := by exact_mod_cast (show x₁ < 0 by omega)
            nlinarith only [hy1R, hx1R, hmv, hmv_lt, hmv', hmv'_lin]
          have h2 : (0 : ℤ) < x₁ + y₁ := by exact_mod_cast h1
          omega
        nlinarith only [hx0y0, hx1y1, hy0_neg, hx1_neg, hxy_det]
    · have hx1_nn : 0 ≤ x₁ := by nlinarith only [hx0_pos, hy1_pos, hy0_pos, hxy_det]
      by_cases hx1_z : x₁ = 0
      · have hprod1 : x₀ * y₁ = 1 := by
          rw [hx1_z, mul_zero, sub_zero] at hxy_det; exact hxy_det
        have hx0_one : x₀ = 1 := by nlinarith only [hx0_pos, hy1_pos, hprod1]
        have hy1_one : y₁ = 1 := by nlinarith only [hx0_pos, hy1_pos, hprod1]
        have hx0R : (x₀ : ℝ) = 1 := by exact_mod_cast hx0_one
        have hy1R : (y₁ : ℝ) = 1 := by exact_mod_cast hy1_one
        have hx1R : (x₁ : ℝ) = 0 := by exact_mod_cast hx1_z
        have hy0R : (1 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast (show 1 ≤ y₀ by omega)
        nlinarith only [hx0R, hy1R, hx1R, hy0R, hpu, hpu_lt, hpu'_lt, hpu'_lin, hpv'_lin]
      · have hx1_pos : 1 ≤ x₁ := by omega
        have hy1_gt : y₀ + 1 ≤ y₁ := by
          by_contra h
          have hle : y₁ ≤ y₀ := by omega
          have hleR : (y₁ : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hle
          have hdiff : ((x₀ - x₁ : ℤ) : ℝ) < 0 := by
            push_cast
            nlinarith only [hleR, hpu, hpu_lt, hpu'_lt, hpu'_lin, hpv'_lin]
          have hx_lt : x₀ - x₁ < 0 := by exact_mod_cast hdiff
          nlinarith only [hx0_pos, hy1_pos, hy0_pos, hx1_pos, hle, hx_lt, hxy_det]
        have hx0_gt : x₁ + 1 ≤ x₀ := by
          by_contra h
          have hle : x₀ ≤ x₁ := by omega
          have hleR : (x₀ : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hle
          have hy_gtR : (y₀ : ℝ) < (y₁ : ℝ) := by exact_mod_cast (show y₀ < y₁ by omega)
          nlinarith only [hleR, hy_gtR, hmv, hmv_lt, hmv'_lt, hmu'_lin, hmv'_lin]
        nlinarith only [hy1_gt, hx0_gt, hy0_pos, hx1_pos, hxy_det]
  have hprod1 : x₀ * y₁ = 1 := by
    rw [hy0_zero, zero_mul, sub_zero] at hxy_det; exact hxy_det
  have hx0_one : x₀ = 1 := by nlinarith only [hx0_pos, hy1_pos, hprod1]
  have hy1_one : y₁ = 1 := by nlinarith only [hx0_pos, hy1_pos, hprod1]
  have hx1_zero : x₁ = 0 := by
    by_contra hx1_ne
    have hx0R : (x₀ : ℝ) = 1 := by exact_mod_cast hx0_one
    have hy0R : (y₀ : ℝ) = 0 := by exact_mod_cast hy0_zero
    have hy1R : (y₁ : ℝ) = 1 := by exact_mod_cast hy1_one
    rcases lt_or_gt_of_ne hx1_ne with hx1_neg | hx1_pos
    · have hx1R : (x₁ : ℝ) ≤ -1 := by exact_mod_cast (show x₁ ≤ -1 by omega)
      nlinarith only [hx0R, hy0R, hy1R, hx1R, hmv, hmv_lt, hmv', hmv'_lin]
    · have hx1R : (1 : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast (show 1 ≤ x₁ by omega)
      nlinarith only [hx0R, hy0R, hy1R, hx1R, hmv, hmv_lt, hmv'_lt, hmu'_lin, hmv'_lin]
  constructor
  · exact Prod.ext (by rw [hu'_eq1, hx0_one, hy0_zero]; ring)
      (by rw [hu'_eq2, hx0_one, hy0_zero]; ring)
  · exact Prod.ext (by rw [hv'_eq1, hx1_zero, hy1_one]; ring)
      (by rw [hv'_eq2, hx1_zero, hy1_one]; ring)

private def quadCongFinset (D : ℤ) (m : ℕ) : Finset ℕ :=
  (Finset.range (2 * m)).filter fun B : ℕ ↦ ((B : ℤ) ^ 2 - D) % (4 * (m : ℤ)) = 0

private def primReprFinset (D : ℤ) (m : ℕ) : Finset ((ℤ × ℤ × ℤ) × (ℕ × ℕ)) :=
  (reducedFormFinset D ×ˢ (Finset.Icc 1 m ×ˢ Finset.range (m + 1))).filter fun t ↦
    t.1.1 * (t.2.1 : ℤ) ^ 2 + t.1.2.1 * (t.2.1 : ℤ) * (t.2.2 : ℤ) +
      t.1.2.2 * (t.2.2 : ℤ) ^ 2 = (m : ℤ) ∧ Nat.Coprime t.2.1 t.2.2

private def primReprToCong (m : ℕ) (t : (ℤ × ℤ × ℤ) × (ℕ × ℕ)) : ℕ :=
  let a := t.1.1
  let b := t.1.2.1
  let c := t.1.2.2
  let p : ℤ := (t.2.1 : ℤ)
  let q : ℤ := (t.2.2 : ℤ)
  let s := Int.gcdA p q
  let r := -Int.gcdB p q
  let B₀ := 2 * a * p * r + b * (p * s + q * r) + 2 * c * q * s
  (B₀ % (2 * (m : ℤ))).toNat

private lemma primReprToCong_eq_of_bezout {a b c p q r' s' B : ℤ} {m : ℕ}
    (hcop : Nat.Coprime p.toNat q.toNat) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hrep : a * p ^ 2 + b * p * q + c * q ^ 2 = (m : ℤ))
    (hdet' : p * s' - q * r' = 1)
    (hB_lt : 0 ≤ B ∧ B < 2 * (m : ℤ))
    (hB_eq : 2 * a * p * r' + b * (p * s' + q * r') + 2 * c * q * s' = B) :
    primReprToCong m ((a, b, c), (p.toNat, q.toNat)) = B.toNat := by
  unfold primReprToCong
  dsimp only
  have hp_eq : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
  have hq_eq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
  rw [hp_eq, hq_eq]
  set s := Int.gcdA p q
  set r := -Int.gcdB p q
  have hgcd : (Int.gcd p q : ℤ) = 1 := by
    have : Int.gcd p q = Nat.gcd p.toNat q.toNat := by
      rw [← hp_eq, ← hq_eq]; rfl
    rw [this, hcop.gcd_eq_one]; rfl
  have hdet : p * s - q * r = 1 := by
    have h := Int.gcd_eq_gcd_ab p q
    dsimp only [s, r]
    linarith
  let k : ℤ := r * s' - s * r'
  have hr_diff : r - r' = k * p := by
    dsimp only [k]; linear_combination -r * hdet' + r' * hdet
  have hs_diff : s - s' = k * q := by
    dsimp only [k]; linear_combination -s * hdet' + s' * hdet
  have hB0_eq : 2 * a * p * r + b * (p * s + q * r) + 2 * c * q * s =
      B + 2 * (m : ℤ) * k := by
    linear_combination hB_eq + (2 * a * p + b * q) * hr_diff +
      (b * p + 2 * c * q) * hs_diff + 2 * k * hrep
  rw [hB0_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hB_lt.1 hB_lt.2]

private lemma card_primReprFinset_eq_quadCongCount {D : ℤ} (hD_pos : 0 < D)
    (hD_nsq : ¬ IsSquare D) {m : ℕ} (hm : 0 < m) :
    (primReprFinset D m).card = quadCongCount D m := by
  rw [quadCongCount_def]
  change (primReprFinset D m).card = (quadCongFinset D m).card
  refine Finset.card_bij (fun t _ ↦ primReprToCong m t) ?_ ?_ ?_
  · intro t ht
    rcases t with ⟨⟨a, b, c⟩, ⟨p, q⟩⟩
    rw [primReprFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    dsimp only at ht
    obtain ⟨ha, hb, hc, hdisc, hb2, hba⟩ := (mem_reducedFormFinset hD_pos).mp ht.1.1
    obtain ⟨hrep, hcop⟩ := ht.2
    unfold primReprToCong quadCongFinset
    dsimp only
    set s := Int.gcdA (p : ℤ) (q : ℤ)
    set r := -Int.gcdB (p : ℤ) (q : ℤ)
    set B₀ := 2 * a * (p : ℤ) * r + b * ((p : ℤ) * s + (q : ℤ) * r) + 2 * c * (q : ℤ) * s
    set C₀ := a * r ^ 2 + b * r * s + c * s ^ 2
    have hdet : (p : ℤ) * s - (q : ℤ) * r = 1 := by
      have h := Int.gcd_eq_gcd_ab (p : ℤ) (q : ℤ)
      have hgcd : (Int.gcd (p : ℤ) (q : ℤ) : ℤ) = 1 := by
        have : Int.gcd (p : ℤ) (q : ℤ) = Nat.gcd p q := rfl
        rw [this, hcop.gcd_eq_one]; rfl
      dsimp only [s, r]; linarith
    have hdisc0 : B₀ ^ 2 - 4 * (m : ℤ) * C₀ = D := by
      dsimp only [B₀, C₀]
      rw [← hrep]
      linear_combination hdisc +
        (b ^ 2 - 4 * a * c) * ((p : ℤ) * s - (q : ℤ) * r + 1) * hdet
    have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
    have hmod_nn : 0 ≤ B₀ % (2 * (m : ℤ)) := Int.emod_nonneg B₀ h2m_pos.ne'
    have hmod_lt : B₀ % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos B₀ h2m_pos
    rw [Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨by omega, ?_⟩
    have hB_cast : (((B₀ % (2 * (m : ℤ))).toNat : ℕ) : ℤ) = B₀ % (2 * (m : ℤ)) :=
      Int.toNat_of_nonneg hmod_nn
    rw [hB_cast]
    have hdiv := Int.mul_ediv_add_emod B₀ (2 * (m : ℤ))
    set k := B₀ / (2 * (m : ℤ))
    set r₀ := B₀ % (2 * (m : ℤ))
    refine ⟨C₀ - k * (r₀ + (m : ℤ) * k), ?_⟩
    have hr₀ : r₀ = B₀ - 2 * (m : ℤ) * k := by linarith
    rw [← hdisc0, hr₀]
    ring
  · -- Injectivity via uniqueness of IsReducedBasis
    intro t₁ ht₁ t₂ ht₂ hB_eq
    have to_basis : ∀ t ∈ primReprFinset D m,
        let B : ℤ := (primReprToCong m t : ℤ)
        let C : ℤ := (B ^ 2 - D) / (4 * (m : ℤ))
        ∃ u v : ℤ × ℤ, IsReducedBasis D m B u v ∧
          t = ((quadForm m B C u, bilinForm m B C u v, quadForm m B C v),
            (v.2.toNat, (-u.2).toNat)) := by
      intro t ht
      rcases t with ⟨⟨a, b, c⟩, ⟨p, q⟩⟩
      rw [primReprFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
      dsimp only at ht
      obtain ⟨ha, hb, hc, hdisc, hb2, hba⟩ := (mem_reducedFormFinset hD_pos).mp ht.1.1
      obtain ⟨hp1, _⟩ := Finset.mem_Icc.mp ht.1.2.1
      obtain ⟨hrep, hcop⟩ := ht.2
      set s := Int.gcdA (p : ℤ) (q : ℤ)
      set r := -Int.gcdB (p : ℤ) (q : ℤ)
      set B₀ :=
        2 * a * (p : ℤ) * r + b * ((p : ℤ) * s + (q : ℤ) * r) + 2 * c * (q : ℤ) * s
      have hdet : (p : ℤ) * s - (q : ℤ) * r = 1 := by
        have h := Int.gcd_eq_gcd_ab (p : ℤ) (q : ℤ)
        have hgcd : (Int.gcd (p : ℤ) (q : ℤ) : ℤ) = 1 := by
          have : Int.gcd (p : ℤ) (q : ℤ) = Nat.gcd p q := rfl
          rw [this, hcop.gcd_eq_one]; rfl
        dsimp only [s, r]; linarith
      set B : ℤ := (primReprToCong m ((a, b, c), (p, q)) : ℤ)
      have hB_def : B = B₀ % (2 * (m : ℤ)) := by
        dsimp only [B, primReprToCong]
        exact Int.toNat_of_nonneg (Int.emod_nonneg B₀ (by omega))
      set k := B₀ / (2 * (m : ℤ))
      have hB0_split : B₀ = 2 * (m : ℤ) * k + B := by
        rw [hB_def]; exact (Int.mul_ediv_add_emod B₀ (2 * (m : ℤ))).symm
      let r' : ℤ := r - k * (p : ℤ)
      let s' : ℤ := s - k * (q : ℤ)
      have hdet' : (p : ℤ) * s' - (q : ℤ) * r' = 1 := by
        dsimp only [r', s']; linear_combination hdet
      have hB_form : 2 * a * (p : ℤ) * r' + b * ((p : ℤ) * s' + (q : ℤ) * r') +
          2 * c * (q : ℤ) * s' = B := by
        dsimp only [r', s']
        linear_combination hB0_split - 2 * k * hrep
      let C' : ℤ := a * r' ^ 2 + b * r' * s' + c * s' ^ 2
      have hdisc' : B ^ 2 - 4 * (m : ℤ) * C' = D := by
        dsimp only [C']
        rw [← hB_form, ← hrep]
        linear_combination hdisc +
          (b ^ 2 - 4 * a * c) * ((p : ℤ) * s' - (q : ℤ) * r' + 1) * hdet'
      have hC_eq : (B ^ 2 - D) / (4 * (m : ℤ)) = C' := by
        have : B ^ 2 - D = 4 * (m : ℤ) * C' := by linarith
        rw [this, Int.mul_ediv_cancel_left _ (by omega)]
      let u : ℤ × ℤ := (s', -(q : ℤ))
      let v : ℤ × ℤ := (-r', (p : ℤ))
      have hQu : quadForm m B C' u = a := by
        unfold quadForm; dsimp only [u, C']
        rw [← hrep, ← hB_form]
        linear_combination a * ((p : ℤ) * s' - (q : ℤ) * r' + 1) * hdet'
      have hQv : quadForm m B C' v = c := by
        unfold quadForm; dsimp only [v, C']
        rw [← hrep, ← hB_form]
        linear_combination c * ((p : ℤ) * s' - (q : ℤ) * r' + 1) * hdet'
      have hBuv : bilinForm m B C' u v = b := by
        unfold bilinForm; dsimp only [u, v, C']
        rw [← hrep, ← hB_form]
        linear_combination b * ((p : ℤ) * s' - (q : ℤ) * r' + 1) * hdet'
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
      have hlu_prod : linPlus D m B u * linMinus D m B u = 4 * (m : ℝ) * (a : ℝ) := by
        rw [linPlus_mul_linMinus hD_pos hdisc', hQu]
      have hlv_prod : linPlus D m B v * linMinus D m B v = 4 * (m : ℝ) * (c : ℝ) := by
        rw [linPlus_mul_linMinus hD_pos hdisc', hQv]
      have hcross_add : linPlus D m B u * linMinus D m B v +
          linMinus D m B u * linPlus D m B v = 4 * (m : ℝ) * (b : ℝ) := by
        rw [lin_cross_add hD_pos hdisc', hBuv]
      have hcross_sub : linMinus D m B u * linPlus D m B v -
          linPlus D m B u * linMinus D m B v = 4 * (m : ℝ) * Real.sqrt (D : ℝ) := by
        rw [lin_cross_sub]; dsimp only [u, v]
        have : s' * (p : ℤ) - -(q : ℤ) * -r' = 1 := by linear_combination hdet'
        rw [this]; push_cast; ring
      have hlin_comb :
          (p : ℝ) * linPlus D m B u + (q : ℝ) * linPlus D m B v = 2 * (m : ℝ) := by
        unfold linPlus; dsimp only [u, v]
        have hdetR : (p : ℝ) * (s' : ℝ) - (q : ℝ) * (r' : ℝ) = 1 := by exact_mod_cast hdet'
        push_cast; linear_combination 2 * (m : ℝ) * hdetR
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      have hpu_pos : 0 < linPlus D m B u := by
        by_contra h
        have hpu_le : linPlus D m B u ≤ 0 := not_lt.mp h
        have hmu_le : linMinus D m B u ≤ 0 := by nlinarith only [hpu_le, hlu_prod, hmR, haR]
        have hpv_pos : 0 < linPlus D m B v := by
          have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
          have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          nlinarith only [hpu_le, hpR, hqR, hlin_comb, hmR]
        have hmv_pos : 0 < linMinus D m B v := by nlinarith only [hpv_pos, hlv_prod, hmR, hcR]
        nlinarith only [hpu_le, hmu_le, hpv_pos, hmv_pos, hcross_add, hmR, hbR]
      have hmu_pos : 0 < linMinus D m B u := by nlinarith only [hpu_pos, hlu_prod, hmR, haR]
      have hpv_pos : 0 < linPlus D m B v := by
        by_contra h
        have hpv_le : linPlus D m B v ≤ 0 := not_lt.mp h
        have hmv_le : linMinus D m B v ≤ 0 := by nlinarith only [hpv_le, hlv_prod, hmR, hcR]
        nlinarith only [hpu_pos, hmu_pos, hpv_le, hmv_le, hcross_add, hmR, hbR]
      have hmv_pos : 0 < linMinus D m B v := by nlinarith only [hpv_pos, hlv_prod, hmR, hcR]
      have hba_R : ((b : ℝ) - 2 * (a : ℝ)) ^ 2 < (D : ℝ) := by exact_mod_cast hba
      have hba_lt : (b : ℝ) - 2 * (a : ℝ) < Real.sqrt (D : ℝ) := by
        have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith only [hba_R, hsq, hsqrt_pos]
      have hab_lt : 2 * (a : ℝ) - (b : ℝ) < Real.sqrt (D : ℝ) := by
        have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith only [hba_R, hsq, hsqrt_pos]
      have hpu_lt_pv : linPlus D m B u < linPlus D m B v := by
        have h1 : 2 * linMinus D m B u * linPlus D m B v =
            4 * (m : ℝ) * ((b : ℝ) + Real.sqrt (D : ℝ)) := by linarith
        have h2 : 2 * linMinus D m B u * linPlus D m B u = 8 * (m : ℝ) * (a : ℝ) := by linarith
        nlinarith only [h1, h2, hmu_pos, hmR, hab_lt]
      have hmv_lt_mu : linMinus D m B v < linMinus D m B u := by
        have h1 : 2 * linPlus D m B u * linMinus D m B v =
            4 * (m : ℝ) * ((b : ℝ) - Real.sqrt (D : ℝ)) := by linarith
        have h2 : 2 * linPlus D m B u * linMinus D m B u = 8 * (m : ℝ) * (a : ℝ) := by linarith
        nlinarith only [h1, h2, hpu_pos, hmR, hba_lt]
      refine ⟨u, v, ⟨by dsimp only [u, v]; linear_combination hdet', by dsimp only [u]; omega,
        by dsimp only [v]; omega, hpu_pos, hpu_lt_pv, hmv_pos, hmv_lt_mu⟩, ?_⟩
      rw [hC_eq, hQu, hBuv, hQv]
      dsimp only [u, v]
      simp
    obtain ⟨u₁, v₁, hbas₁, ht₁_eq⟩ := to_basis t₁ ht₁
    obtain ⟨u₂, v₂, hbas₂, ht₂_eq⟩ := to_basis t₂ ht₂
    rw [ht₁_eq, ht₂_eq]
    have hBZ : (primReprToCong m t₁ : ℤ) = (primReprToCong m t₂ : ℤ) := by
      exact_mod_cast hB_eq
    rw [hBZ] at hbas₁ ⊢
    obtain ⟨rfl, rfl⟩ := isReducedBasis_unique hbas₁ hbas₂
    rfl
  · -- Surjectivity via existence of IsReducedBasis
    intro B hB
    rw [quadCongFinset, Finset.mem_filter, Finset.mem_range, ← Int.dvd_iff_emod_eq_zero] at hB
    obtain ⟨hB_lt, hB_dvd⟩ := hB
    set C : ℤ := ((B : ℤ) ^ 2 - D) / (4 * (m : ℤ))
    have hdisc : (B : ℤ) ^ 2 - 4 * (m : ℤ) * C = D := by
      dsimp only [C]
      have := Int.mul_ediv_cancel' hB_dvd
      linarith
    obtain ⟨u, v, hdet, hu2, hv2, hpu, hpu_lt, hmv, hmv_lt⟩ :=
      exists_isReducedBasis hD_pos hD_nsq hm hdisc
    have hmu_pos : 0 < linMinus D m (B : ℤ) u := lt_trans hmv hmv_lt
    have hpv_pos : 0 < linPlus D m (B : ℤ) v := lt_trans hpu hpu_lt
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
    set a := quadForm m (B : ℤ) C u
    set b := bilinForm m (B : ℤ) C u v
    set c := quadForm m (B : ℤ) C v
    set p : ℕ := v.2.toNat
    set q : ℕ := (-u.2).toNat
    have hp_eq : (p : ℤ) = v.2 := Int.toNat_of_nonneg (by omega)
    have hq_eq : (q : ℤ) = -u.2 := Int.toNat_of_nonneg (by omega)
    have ha_pos : 0 < a := by
      have h := linPlus_mul_linMinus hD_pos hdisc u
      have : (0 : ℝ) < (a : ℝ) := by dsimp only [a]; nlinarith
      exact_mod_cast this
    have hc_pos : 0 < c := by
      have h := linPlus_mul_linMinus hD_pos hdisc v
      have : (0 : ℝ) < (c : ℝ) := by dsimp only [c]; nlinarith
      exact_mod_cast this
    have hb_pos : 0 < b := by
      have h := lin_cross_add hD_pos hdisc u v
      have : (0 : ℝ) < (b : ℝ) := by dsimp only [b]; nlinarith
      exact_mod_cast this
    have hdisc_abc : b ^ 2 - 4 * a * c = D := by
      dsimp only [a, b, c]
      unfold quadForm bilinForm
      linear_combination hdisc +
        ((B : ℤ) ^ 2 - 4 * (m : ℤ) * C) * (u.1 * v.2 - u.2 * v.1 + 1) * hdet
    have hcross_add := lin_cross_add hD_pos hdisc u v
    have hcross_sub := lin_cross_sub (D := D) (B := (B : ℤ)) (m := m) u v
    rw [hdet] at hcross_sub
    have hb_gt_sqrt : Real.sqrt (D : ℝ) < (b : ℝ) := by
      have : 2 * linPlus D m (B : ℤ) u * linMinus D m (B : ℤ) v =
          4 * (m : ℝ) * ((b : ℝ) - Real.sqrt (D : ℝ)) := by
        dsimp only [b]; push_cast at hcross_sub; linarith
      nlinarith
    have hb2 : D < b ^ 2 := by
      have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by positivity)
      have : (D : ℝ) < (b : ℝ) ^ 2 := by nlinarith
      exact_mod_cast this
    have hba : (b - 2 * a) ^ 2 < D := by
      have hlu_prod := linPlus_mul_linMinus hD_pos hdisc u
      have h1 : 2 * linMinus D m (B : ℤ) u * linPlus D m (B : ℤ) v =
          4 * (m : ℝ) * ((b : ℝ) + Real.sqrt (D : ℝ)) := by
        dsimp only [b]; push_cast at hcross_sub; linarith
      have h2 : 2 * linPlus D m (B : ℤ) u * linMinus D m (B : ℤ) v =
          4 * (m : ℝ) * ((b : ℝ) - Real.sqrt (D : ℝ)) := by
        dsimp only [b]; push_cast at hcross_sub; linarith
      have h3 : 2 * linMinus D m (B : ℤ) u * linPlus D m (B : ℤ) u =
          8 * (m : ℝ) * (a : ℝ) := by
        dsimp only [a]; linarith
      have hlt1 : 2 * (a : ℝ) < (b : ℝ) + Real.sqrt (D : ℝ) := by nlinarith
      have hlt2 : (b : ℝ) - Real.sqrt (D : ℝ) < 2 * (a : ℝ) := by nlinarith
      have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by positivity)
      have : ((b : ℝ) - 2 * (a : ℝ)) ^ 2 < (D : ℝ) := by nlinarith
      exact_mod_cast this
    have hrep : a * (p : ℤ) ^ 2 + b * (p : ℤ) * (q : ℤ) + c * (q : ℤ) ^ 2 = (m : ℤ) := by
      rw [hp_eq, hq_eq]
      dsimp only [a, b, c]; unfold quadForm bilinForm
      linear_combination (m : ℤ) * (u.1 * v.2 - u.2 * v.1 + 1) * hdet
    have hcop : Nat.Coprime p q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd : ((Nat.gcd p q : ℕ) : ℤ) ∣ 1 := by
        have hp_d : ((Nat.gcd p q : ℕ) : ℤ) ∣ (p : ℤ) :=
          Int.ofNat_dvd.mpr (Nat.gcd_dvd_left p q)
        have hq_d : ((Nat.gcd p q : ℕ) : ℤ) ∣ (q : ℤ) :=
          Int.ofNat_dvd.mpr (Nat.gcd_dvd_right p q)
        have h1 : (p : ℤ) * u.1 + (q : ℤ) * v.1 = 1 := by
          rw [hp_eq, hq_eq]; linear_combination hdet
        rw [← h1]
        exact dvd_add (dvd_mul_of_dvd_left hp_d _) (dvd_mul_of_dvd_left hq_d _)
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd)
    have ha1 : 1 ≤ a := by omega
    have hc1 : 1 ≤ c := by omega
    have hp_le : p ≤ m := by
      have hsq : (p : ℤ) ≤ (p : ℤ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) p
      have h1 : (p : ℤ) ^ 2 ≤ a * (p : ℤ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ha1
      have h2 : 0 ≤ b * (p : ℤ) * (q : ℤ) := by positivity
      have h3 : 0 ≤ c * (q : ℤ) ^ 2 := by positivity
      omega
    have hq_le : q ≤ m := by
      have hsq : (q : ℤ) ≤ (q : ℤ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) q
      have h1 : (q : ℤ) ^ 2 ≤ c * (q : ℤ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hc1
      have h2 : 0 ≤ a * (p : ℤ) ^ 2 := by positivity
      have h3 : 0 ≤ b * (p : ℤ) * (q : ℤ) := by positivity
      omega
    have ht_mem : ((a, b, c), (p, q)) ∈ primReprFinset D m := by
      rw [primReprFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_range]
      dsimp only
      exact ⟨⟨(mem_reducedFormFinset hD_pos).mpr
          ⟨ha_pos, hb_pos, hc_pos, hdisc_abc, hb2, hba⟩,
        ⟨by omega, hp_le⟩, by omega⟩, hrep, hcop⟩
    refine ⟨((a, b, c), (p, q)), ht_mem, ?_⟩
    have hB_bez : 2 * a * (p : ℤ) * (-v.1) + b * ((p : ℤ) * u.1 + (q : ℤ) * (-v.1)) +
        2 * c * (q : ℤ) * u.1 = (B : ℤ) := by
      rw [hp_eq, hq_eq]
      dsimp only [a, b, c]; unfold quadForm bilinForm
      linear_combination (B : ℤ) * (u.1 * v.2 - u.2 * v.1 + 1) * hdet
    have hres := primReprToCong_eq_of_bezout (a := a) (b := b) (c := c) (p := (p : ℤ))
      (q := (q : ℤ)) (r' := -v.1) (s' := u.1) (B := (B : ℤ))
      (by simpa using hcop) (Nat.cast_nonneg p) (Nat.cast_nonneg q) hrep
      (by rw [hp_eq, hq_eq]; linear_combination hdet)
      ⟨Nat.cast_nonneg B, by omega⟩ hB_bez
    simpa using hres

/-! ### 5. Dirichlet-Coefficient Decomposition over Reduced Forms -/

/-- **Dirichlet-coefficient decomposition over Zagier-reduced forms** (Zagier 1976, §2): for every
positive non-square fundamental discriminant $D > 0$ and every positive integer $n \ge 1$,
$$\sum_{d \mid n} \chi_D(d) = \sum_{(a, b, c) \in S_{\mathrm{red}}(D)}
    \#\bigl\{(p, q) \in \mathbb{N}^2 : 1 \le p \le n,\; 0 \le q \le n,\;
      a p^2 + b p q + c q^2 = n\bigr\}.$$ -/
theorem sum_divisors_fundamentalDiscriminantChar_eq_card_reducedForm_repr {D : ℤ}
    (hD_pos : 0 < D) (hD : Int.IsFundamentalDiscr D) (hD_nsq : ¬ IsSquare D)
    {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, fundamentalDiscriminantChar D hD d =
      ∑ f ∈ reducedFormFinset D,
        (((Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter fun pq ↦
          f.1 * (pq.1 : ℤ) ^ 2 + f.2.1 * (pq.1 : ℤ) * (pq.2 : ℤ) +
            f.2.2 * (pq.2 : ℤ) ^ 2 = (n : ℤ)).card : ℤ) := by
  rw [sum_divisors_fundamentalDiscriminantChar_eq_sum_quadCongCount hD hn]
  have hsum_prim :
      ∑ g ∈ n.divisors.filter (fun g ↦ g ^ 2 ∣ n), (quadCongCount D (n / g ^ 2) : ℤ) =
      ∑ g ∈ n.divisors.filter (fun g ↦ g ^ 2 ∣ n),
        ((primReprFinset D (n / g ^ 2)).card : ℤ) := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at hg
    have hm : 0 < n / g ^ 2 :=
      Nat.div_pos (Nat.le_of_dvd hn hg.2) (pow_pos (Nat.pos_of_mem_divisors
        (Nat.mem_divisors.mpr hg.1)) 2)
    rw [card_primReprFinset_eq_quadCongCount hD_pos hD_nsq hm]
  rw [hsum_prim]
  have hcard_lhs :
      ∑ g ∈ n.divisors.filter (fun g ↦ g ^ 2 ∣ n), (primReprFinset D (n / g ^ 2)).card =
      ((n.divisors.filter (fun g ↦ g ^ 2 ∣ n)).sigma
        (fun g ↦ primReprFinset D (n / g ^ 2))).card := by
    rw [Finset.card_sigma]
  have hcard_rhs :
      ∑ f ∈ reducedFormFinset D,
        ((Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter fun pq ↦
          f.1 * (pq.1 : ℤ) ^ 2 + f.2.1 * (pq.1 : ℤ) * (pq.2 : ℤ) +
            f.2.2 * (pq.2 : ℤ) ^ 2 = (n : ℤ)).card =
      ((reducedFormFinset D).sigma fun f ↦
        (Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter fun pq ↦
          f.1 * (pq.1 : ℤ) ^ 2 + f.2.1 * (pq.1 : ℤ) * (pq.2 : ℤ) +
            f.2.2 * (pq.2 : ℤ) ^ 2 = (n : ℤ)).card := by
    rw [Finset.card_sigma]
  rw [← Nat.cast_sum, ← Nat.cast_sum, hcard_lhs, hcard_rhs]
  congr 1
  refine Finset.card_bij
    (fun x _ ↦ ⟨x.2.1, (x.1 * x.2.2.1, x.1 * x.2.2.2)⟩) ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨g, ⟨⟨a, b, c⟩, ⟨p₀, q₀⟩⟩⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
    obtain ⟨⟨hg_dvd, _⟩, hg2⟩ := hx.1
    have hmem := hx.2
    rw [primReprFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hmem
    dsimp only at hmem
    obtain ⟨⟨hf, ⟨hp0_ge, hp0_le⟩, hq0_lt⟩, hrep0, _⟩ := hmem
    have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hg_dvd, hn.ne'⟩)
    have hmul_div : (g : ℤ) ^ 2 * ((n / g ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hg2
    have hrep : a * ((g * p₀ : ℕ) : ℤ) ^ 2 +
        b * ((g * p₀ : ℕ) : ℤ) * ((g * q₀ : ℕ) : ℤ) +
        c * ((g * q₀ : ℕ) : ℤ) ^ 2 = (n : ℤ) := by
      push_cast
      linear_combination (g : ℤ) ^ 2 * hrep0 + hmul_div
    obtain ⟨ha, hb, hc, _, _, _⟩ := (mem_reducedFormFinset hD_pos).mp hf
    have ha1 : 1 ≤ a := by omega
    have hc1 : 1 ≤ c := by omega
    have hp_le : g * p₀ ≤ n := by
      have hsq : ((g * p₀ : ℕ) : ℤ) ≤ ((g * p₀ : ℕ) : ℤ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (g * p₀)
      have h1 : ((g * p₀ : ℕ) : ℤ) ^ 2 ≤ a * ((g * p₀ : ℕ) : ℤ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) ha1
      have h2 : 0 ≤ b * ((g * p₀ : ℕ) : ℤ) * ((g * q₀ : ℕ) : ℤ) := by positivity
      have h3 : 0 ≤ c * ((g * q₀ : ℕ) : ℤ) ^ 2 := by positivity
      omega
    have hq_le : g * q₀ ≤ n := by
      have hsq : ((g * q₀ : ℕ) : ℤ) ≤ ((g * q₀ : ℕ) : ℤ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (g * q₀)
      have h1 : ((g * q₀ : ℕ) : ℤ) ^ 2 ≤ c * ((g * q₀ : ℕ) : ℤ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hc1
      have h2 : 0 ≤ a * ((g * p₀ : ℕ) : ℤ) ^ 2 := by positivity
      have h3 : 0 ≤ b * ((g * p₀ : ℕ) : ℤ) * ((g * q₀ : ℕ) : ℤ) := by positivity
      omega
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    dsimp only
    exact ⟨hf, ⟨⟨Nat.mul_pos hg_pos hp0_ge, hp_le⟩, by omega⟩, hrep⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨g₁, ⟨f₁, ⟨p₁, q₁⟩⟩⟩
    rcases x₂ with ⟨g₂, ⟨f₂, ⟨p₂, q₂⟩⟩⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx₁ hx₂
    have hf_eq : f₁ = f₂ := congrArg Sigma.fst heq
    have hpq_eq : (g₁ * p₁, g₁ * q₁) = (g₂ * p₂, g₂ * q₂) := by
      have h := congrArg Sigma.snd heq
      simpa using h
    have hp_eq : g₁ * p₁ = g₂ * p₂ := congrArg Prod.fst hpq_eq
    have hq_eq : g₁ * q₁ = g₂ * q₂ := congrArg Prod.snd hpq_eq
    have hcop₁ : Nat.Coprime p₁ q₁ := (Finset.mem_filter.mp hx₁.2).2.2
    have hcop₂ : Nat.Coprime p₂ q₂ := (Finset.mem_filter.mp hx₂.2).2.2
    have hg_eq : g₁ = g₂ := by
      have h1 : Nat.gcd (g₁ * p₁) (g₁ * q₁) = g₁ := by
        rw [Nat.gcd_mul_left, hcop₁.gcd_eq_one, mul_one]
      have h2 : Nat.gcd (g₂ * p₂) (g₂ * q₂) = g₂ := by
        rw [Nat.gcd_mul_left, hcop₂.gcd_eq_one, mul_one]
      rw [← h1, hp_eq, hq_eq, h2]
    subst hg_eq
    have hg_pos : 0 < g₁ := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr hx₁.1.1)
    have hp12 : p₁ = p₂ := Nat.eq_of_mul_eq_mul_left hg_pos hp_eq
    have hq12 : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left hg_pos hq_eq
    subst hf_eq; subst hp12; subst hq12
    rfl
  · intro y hy
    rcases y with ⟨⟨a, b, c⟩, ⟨p, q⟩⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hy
    dsimp only at hy
    obtain ⟨hf, ⟨⟨hp1, _⟩, _⟩, hrep⟩ := hy
    set g := Nat.gcd p q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (by omega)
    set p₀ := p / g
    set q₀ := q / g
    have hp_mul : g * p₀ = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
    have hq_mul : g * q₀ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
    have hcop : Nat.Coprime p₀ q₀ := Nat.coprime_div_gcd_div_gcd hg_pos
    have hrep_g : (g : ℤ) ^ 2 * (a * (p₀ : ℤ) ^ 2 + b * (p₀ : ℤ) * (q₀ : ℤ) +
        c * (q₀ : ℤ) ^ 2) = (n : ℤ) := by
      have hpZ : (g : ℤ) * (p₀ : ℤ) = (p : ℤ) := by exact_mod_cast hp_mul
      have hqZ : (g : ℤ) * (q₀ : ℤ) = (q : ℤ) := by exact_mod_cast hq_mul
      rw [← hrep, ← hpZ, ← hqZ]
      ring
    have hval_pos :
        0 < a * (p₀ : ℤ) ^ 2 + b * (p₀ : ℤ) * (q₀ : ℤ) + c * (q₀ : ℤ) ^ 2 := by
      have hnZ : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
      have hg2_pos : (0 : ℤ) < (g : ℤ) ^ 2 := pow_pos (Nat.cast_pos.mpr hg_pos) 2
      nlinarith only [hrep_g, hnZ, hg2_pos]
    have hg2_dvd : g ^ 2 ∣ n := by
      have hZ : ((g ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) :=
        ⟨a * (p₀ : ℤ) ^ 2 + b * (p₀ : ℤ) * (q₀ : ℤ) + c * (q₀ : ℤ) ^ 2, by
          push_cast; linarith⟩
      exact Int.ofNat_dvd.mp hZ
    have hg_dvd : g ∣ n := dvd_trans ⟨g, by ring⟩ hg2_dvd
    have hrep0 : a * (p₀ : ℤ) ^ 2 + b * (p₀ : ℤ) * (q₀ : ℤ) + c * (q₀ : ℤ) ^ 2 =
        ((n / g ^ 2 : ℕ) : ℤ) := by
      have hmul : (g : ℤ) ^ 2 * ((n / g ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hg2_dvd
      have hg2_ne : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
      exact mul_left_cancel₀ hg2_ne (hrep_g.trans hmul.symm)
    obtain ⟨ha, hb, hc, _, _, _⟩ := (mem_reducedFormFinset hD_pos).mp hf
    have ha1 : 1 ≤ a := by omega
    have hc1 : 1 ≤ c := by omega
    have hp0_pos : 1 ≤ p₀ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hp_mul
      omega
    have hp0_le : p₀ ≤ n / g ^ 2 := by
      have hsq : (p₀ : ℤ) ≤ (p₀ : ℤ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) p₀
      have h1 : (p₀ : ℤ) ^ 2 ≤ a * (p₀ : ℤ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) ha1
      have h2 : 0 ≤ b * (p₀ : ℤ) * (q₀ : ℤ) := by positivity
      have h3 : 0 ≤ c * (q₀ : ℤ) ^ 2 := by positivity
      omega
    have hq0_le : q₀ ≤ n / g ^ 2 := by
      have hsq : (q₀ : ℤ) ≤ (q₀ : ℤ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) q₀
      have h1 : (q₀ : ℤ) ^ 2 ≤ c * (q₀ : ℤ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hc1
      have h2 : 0 ≤ a * (p₀ : ℤ) ^ 2 := by positivity
      have h3 : 0 ≤ b * (p₀ : ℤ) * (q₀ : ℤ) := by positivity
      omega
    refine ⟨⟨g, ((a, b, c), (p₀, q₀))⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨hg_dvd, hn.ne'⟩, hg2_dvd⟩, ?_⟩
      rw [primReprFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_range]
      dsimp only
      exact ⟨⟨hf, ⟨hp0_pos, hp0_le⟩, by omega⟩, hrep0, hcop⟩
    · exact Sigma.ext rfl (heq_of_eq (Prod.ext hp_mul hq_mul))

end PaperLib.NumberTheory
