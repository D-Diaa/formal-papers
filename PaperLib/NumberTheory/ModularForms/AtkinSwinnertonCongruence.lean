module

public import PaperLib.NumberTheory.ModularForms.CrystallineFrobeniusCharacteristic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.RingTheory.PowerSeries.Cartier

import Mathlib.RingTheory.Multiplicity

/-!
# Serre–Tate Formal-Torus Expansions and Atkin–Swinnerton-Dyer Congruences

In their study of modular forms on noncongruence subgroups, Atkin and Swinnerton-Dyer (1971)
observed that Fourier coefficients at ordinary primes $p$ satisfy three-term $p$-adic congruences
mirroring local Hecke Euler factors even in the absence of linear Hecke operators. Through the
$p$-adic moduli and Serre–Tate formal-torus theory of Katz (1973, 1985), these congruences express
the crystalline Frobenius action on Taylor expansions of invariant differentials.

This module formalizes:
* `ModularForm.AtkinSwinnerton.asdThreeTerm`,
  `ModularForm.AtkinSwinnerton.IsAtkinSwinnertonSeq`,
  `ModularForm.AtkinSwinnerton.IsAtkinSwinnertonUpTo`,
  `ModularForm.AtkinSwinnerton.IsUnitRootSeq`:
  three-term Atkin–Swinnerton-Dyer and two-term Dwork–Katz unit-root congruence predicates.
* `ModularForm.AtkinSwinnerton.twoTerm_eq_pow_add_sum_asdThreeTerm`,
  `ModularForm.AtkinSwinnerton.forall_dvd_asdThreeTerm_iff_twoTerm`,
  `ModularForm.AtkinSwinnerton.isAtkinSwinnertonSeq_iff_isUnitRootSeq`,
  `ModularForm.AtkinSwinnerton.isAtkinSwinnertonSeq_padic_iff_unitRoot`,
  `ModularForm.AtkinSwinnerton.dvd_twoTerm_of_succ_mul_dvd_asdThreeTerm`,
  `ModularForm.AtkinSwinnerton.IsUnitRootSeq.dvd_apply_mul_pow_sub`:
  the Fundamental Equivalence and Descent Theorem (Atkin–Swinnerton-Dyer 1971, Katz 1973).
* `ModularForm.AtkinSwinnerton.IsHeckeEigenSeq`,
  `ModularForm.AtkinSwinnerton.IsHeckeEigenSeq.apply_mul_pow_eq_eulerLucasSeq`,
  `ModularForm.AtkinSwinnerton.IsUnitRootSeq.exists_asymptoticLimit_padic`,
  `ModularForm.AtkinSwinnerton.IsUnitRootSeq.norm_dworkRatio_sub_le_padic`,
  `ModularForm.AtkinSwinnerton.IsUnitRootSeq.tendsto_dworkRatio_padic`,
  `ModularForm.AtkinSwinnerton.IsUnitRootSeq.unitRoot_unique_padic`:
  exact Hecke eigenform sequences, $p$-adic asymptotic scalars, and Dwork ratio convergence.
* `ModularForm.AtkinSwinnerton.qSeries`, `ModularForm.AtkinSwinnerton.upOperator`,
  `ModularForm.AtkinSwinnerton.cartierDiffOperator`,
  `ModularForm.AtkinSwinnerton.heckeResidualSeries`,
  `ModularForm.AtkinSwinnerton.isAtkinSwinnertonSeq_iff_heckeResidualSeries`,
  `ModularForm.AtkinSwinnerton.asdSubmodule_eq_unitRootSubmodule`,
  `ModularForm.AtkinSwinnerton.not_exists_isUnitRootSeq_add_of_ne_padic`,
  `ModularForm.AtkinSwinnerton.not_exists_ordinary_isAtkinSwinnertonSeq_add_of_ne_padic`:
  Cartier/$U_p$ operator compatibility, submodule closure, and Hankel distinct-root non-closure.
* `ModularForm.AtkinSwinnerton.sigmaSeq`, `ModularForm.AtkinSwinnerton.perturbedSigmaSeq`,
  `ModularForm.AtkinSwinnerton.singlePerturbedSigmaSeq`,
  `ModularForm.AtkinSwinnerton.not_succ_pow_dvd_sigmaSeq_twoTerm`,
  `ModularForm.AtkinSwinnerton.not_succ_pow_dvd_perturbedSigmaSeq_asdThreeTerm_two`,
  `ModularForm.AtkinSwinnerton.not_exists_unit_twoTerm_of_dvd_trace_padic`:
  divisor-sum eigenforms, noncongruence perturbations, and sharpness counterexamples.
-/

namespace ModularForm.AtkinSwinnerton

private lemma exists_not_dvd_mul_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∃ u t : ℕ, 1 ≤ u ∧ ¬ p ∣ u ∧ n = u * p ^ t := by
  refine Nat.strong_induction_on n (fun m ih hm ↦ ?_) hn
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨q, rfl⟩
    have hq1 : 1 ≤ q := by
      by_contra h0
      simp [show q = 0 by omega] at hm
    obtain ⟨u, t, hu, hnu, rfl⟩ := ih q (lt_mul_of_one_lt_left hq1 hp.one_lt) hq1
    refine ⟨u, t + 1, hu, hnu, ?_⟩
    rw [pow_succ']
    ring
  · exact ⟨m, 0, hm, hpm, by simp⟩

private lemma multiplicity_mul_pow_of_not_dvd {p u k : ℕ} (hp : p.Prime) (hnu : ¬ p ∣ u) :
    multiplicity p (u * p ^ k) = k :=
  multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_left (p ^ k) u) fun ⟨q, hq⟩ ↦
    hnu ⟨q, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) (by
      calc
        p ^ k * u = u * p ^ k := mul_comm _ _
        _ = p ^ (k + 1) * q := hq
        _ = p ^ k * (p * q) := by
          rw [pow_succ]
          ring)⟩

end ModularForm.AtkinSwinnerton

public section

namespace ModularForm.AtkinSwinnerton

open Finset ModularForm.CrystallineFrobenius

/-! ### 1. Three-term Atkin–Swinnerton-Dyer and two-term unit-root predicates -/

section Predicates

variable {R : Type*} [CommRing R]

/-- Weight-$k$ Atkin–Swinnerton-Dyer three-term combination
$a(m p^r) - a_p a(m p^{r-1}) + \varepsilon p^{k-1}\,\mathrm{heckePrev}(a, p, m, r)$. -/
@[expose] def asdThreeTerm (a : ℕ → R) (a_p ε : R) (p k m r : ℕ) : R :=
  hondaThreeTerm a a_p (ε * (p : R) ^ (k - 1)) p m r

/-- Identification of `asdThreeTerm` with `hondaThreeTerm` at $\gamma = \varepsilon p^{k-1}$. -/
theorem asdThreeTerm_eq_hondaThreeTerm (a : ℕ → R) (a_p ε : R) (p k m r : ℕ) :
    asdThreeTerm a a_p ε p k m r = hondaThreeTerm a a_p (ε * (p : R) ^ (k - 1)) p m r := rfl

/-- Explicit three-term expansion of `asdThreeTerm`. -/
theorem asdThreeTerm_def (a : ℕ → R) (a_p ε : R) (p k m r : ℕ) :
    asdThreeTerm a a_p ε p k m r =
      a (m * p ^ r) - a_p * a (m * p ^ (r - 1)) +
        ε * (p : R) ^ (k - 1) * heckePrev a p m r := by
  rw [asdThreeTerm_eq_hondaThreeTerm, hondaThreeTerm_def]

/-- Prime-power shift invariance $T(a, m p^t, r) = T(a, m, t + r)$ for $p > 0$ and $r \ge 1$. -/
theorem asdThreeTerm_mul_pow (a : ℕ → R) (a_p ε : R) {p : ℕ} (hp : 0 < p) (k m t : ℕ) {r : ℕ}
    (hr : 1 ≤ r) :
    asdThreeTerm a a_p ε p k (m * p ^ t) r = asdThreeTerm a a_p ε p k m (t + r) := by
  rw [asdThreeTerm_eq_hondaThreeTerm, asdThreeTerm_eq_hondaThreeTerm,
    hondaThreeTerm_mul_pow a a_p _ hp m t hr]

/-- `asdThreeTerm` vanishes on the zero sequence. -/
@[scoped simp] theorem asdThreeTerm_zero (a_p ε : R) (p k m r : ℕ) :
    asdThreeTerm (0 : ℕ → R) a_p ε p k m r = 0 := by
  rw [asdThreeTerm_def, heckePrev_def]
  split_ifs
  · simp
  · simp
  · simp

/-- Additivity of `asdThreeTerm` in the sequence argument. -/
theorem asdThreeTerm_add (a b : ℕ → R) (a_p ε : R) (p k m r : ℕ) :
    asdThreeTerm (a + b) a_p ε p k m r =
      asdThreeTerm a a_p ε p k m r + asdThreeTerm b a_p ε p k m r := by
  rw [asdThreeTerm_def, asdThreeTerm_def, asdThreeTerm_def,
    heckePrev_def, heckePrev_def, heckePrev_def]
  split_ifs
  · simp only [Pi.add_apply]
    ring
  · simp only [Pi.add_apply]
    ring
  · simp only [Pi.add_apply]
    ring

/-- Scalar linearity of `asdThreeTerm` in the sequence argument. -/
theorem asdThreeTerm_smul (c : R) (a : ℕ → R) (a_p ε : R) (p k m r : ℕ) :
    asdThreeTerm (c • a) a_p ε p k m r = c * asdThreeTerm a a_p ε p k m r := by
  rw [asdThreeTerm_def, asdThreeTerm_def, heckePrev_def, heckePrev_def]
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Atkin–Swinnerton-Dyer three-term congruence predicate:
$p^{r(k-1)} \mid T_{a_p,\varepsilon,p,k}(a, m, r)$ for all $m \ge 1$ and $r \ge 1$. -/
@[expose] def IsAtkinSwinnertonSeq (p k : ℕ) (a_p ε : R) (a : ℕ → R) : Prop :=
  ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → (p : R) ^ (r * (k - 1)) ∣ asdThreeTerm a a_p ε p k m r

/-- Unfolding characterization of `IsAtkinSwinnertonSeq`. -/
theorem isAtkinSwinnertonSeq_def (p k : ℕ) (a_p ε : R) (a : ℕ → R) :
    IsAtkinSwinnertonSeq p k a_p ε a ↔
      ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → (p : R) ^ (r * (k - 1)) ∣ asdThreeTerm a a_p ε p k m r := Iff.rfl

/-- For prime $p$, `IsAtkinSwinnertonSeq` holds iff it holds for all $m \ge 1$ with $p \nmid m$. -/
theorem isAtkinSwinnertonSeq_iff_not_dvd {p : ℕ} (hp : p.Prime) (k : ℕ) (a_p ε : R) (a : ℕ → R) :
    IsAtkinSwinnertonSeq p k a_p ε a ↔
      ∀ m, 1 ≤ m → ¬ p ∣ m → ∀ r, 1 ≤ r →
        (p : R) ^ (r * (k - 1)) ∣ asdThreeTerm a a_p ε p k m r := by
  refine ⟨fun h m hm _ r hr ↦ h m hm r hr, fun h m hm r hr ↦ ?_⟩
  obtain ⟨m0, t, hm0_pos, hnm0, rfl⟩ := exists_not_dvd_mul_pow hp hm
  rw [asdThreeTerm_mul_pow a a_p ε hp.pos k m0 t hr]
  exact dvd_trans (pow_dvd_pow (p : R) (Nat.mul_le_mul_right (k - 1) (Nat.le_add_left r t)))
    (h m0 hm0_pos hnm0 (t + r) (by omega))

/-- For $k \ge 2$ and normalized $a(1) = 1$, every `IsAtkinSwinnertonSeq` satisfies
`IsHondaDifferentialSeq`. -/
theorem IsAtkinSwinnertonSeq.isHondaDifferentialSeq {p k : ℕ} (hk : 2 ≤ k) {a_p ε : R} {a : ℕ → R}
    (ha : IsAtkinSwinnertonSeq p k a_p ε a) (ha1 : a 1 = 1) :
    IsHondaDifferentialSeq p a_p (ε * (p : R) ^ (k - 1)) a := by
  rw [isHondaDifferentialSeq_def]
  refine ⟨ha1, fun m hm r hr ↦ ?_⟩
  exact dvd_trans (pow_dvd_pow (p : R) (Nat.le_mul_of_pos_right r (by omega : 0 < k - 1)))
    (ha m hm r hr)

/-- Truncated Atkin–Swinnerton-Dyer congruence up to prime-power depth $R_0$. -/
@[expose] def IsAtkinSwinnertonUpTo (p k R₀ : ℕ) (a_p ε : R) (a : ℕ → R) : Prop :=
  ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → r ≤ R₀ → (p : R) ^ (r * (k - 1)) ∣ asdThreeTerm a a_p ε p k m r

/-- Unfolding characterization of `IsAtkinSwinnertonUpTo`. -/
theorem isAtkinSwinnertonUpTo_def (p k R₀ : ℕ) (a_p ε : R) (a : ℕ → R) :
    IsAtkinSwinnertonUpTo p k R₀ a_p ε a ↔
      ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → r ≤ R₀ →
        (p : R) ^ (r * (k - 1)) ∣ asdThreeTerm a a_p ε p k m r := Iff.rfl

/-- Every full `IsAtkinSwinnertonSeq` satisfies `IsAtkinSwinnertonUpTo` at every depth $R_0$. -/
theorem IsAtkinSwinnertonSeq.isAtkinSwinnertonUpTo {p k : ℕ} {a_p ε : R} {a : ℕ → R}
    (h : IsAtkinSwinnertonSeq p k a_p ε a) (R₀ : ℕ) :
    IsAtkinSwinnertonUpTo p k R₀ a_p ε a :=
  fun m hm r hr _ ↦ h m hm r hr

/-- Monotonicity of `IsAtkinSwinnertonUpTo` in the truncation depth $R_0$. -/
theorem IsAtkinSwinnertonUpTo.mono {p k R₁ R₂ : ℕ} {a_p ε : R} {a : ℕ → R}
    (h : IsAtkinSwinnertonUpTo p k R₂ a_p ε a) (hle : R₁ ≤ R₂) :
    IsAtkinSwinnertonUpTo p k R₁ a_p ε a :=
  fun m hm r hr hr1 ↦ h m hm r hr (hr1.trans hle)

/-- Dwork–Katz two-term unit-root congruence predicate:
$p^{r(k-1)} \mid (a(m p^r) - \alpha\,a(m p^{r-1}))$ for all $m \ge 1$ and $r \ge 1$. -/
@[expose] def IsUnitRootSeq (p k : ℕ) (α : R) (a : ℕ → R) : Prop :=
  ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → (p : R) ^ (r * (k - 1)) ∣ a (m * p ^ r) - α * a (m * p ^ (r - 1))

/-- Unfolding characterization of `IsUnitRootSeq`. -/
theorem isUnitRootSeq_def (p k : ℕ) (α : R) (a : ℕ → R) :
    IsUnitRootSeq p k α a ↔
      ∀ m, 1 ≤ m → ∀ r, 1 ≤ r →
        (p : R) ^ (r * (k - 1)) ∣ a (m * p ^ r) - α * a (m * p ^ (r - 1)) := Iff.rfl

/-- For prime $p$, `IsUnitRootSeq` holds iff it holds for all $m \ge 1$ with $p \nmid m$. -/
theorem isUnitRootSeq_iff_not_dvd {p : ℕ} (hp : p.Prime) (k : ℕ) (α : R) (a : ℕ → R) :
    IsUnitRootSeq p k α a ↔
      ∀ m, 1 ≤ m → ¬ p ∣ m → ∀ r, 1 ≤ r →
        (p : R) ^ (r * (k - 1)) ∣ a (m * p ^ r) - α * a (m * p ^ (r - 1)) := by
  refine ⟨fun h m hm _ r hr ↦ h m hm r hr, fun h m hm r hr ↦ ?_⟩
  obtain ⟨m0, t, hm0_pos, hnm0, rfl⟩ := exists_not_dvd_mul_pow hp hm
  have h1 : m0 * p ^ t * p ^ r = m0 * p ^ (t + r) := by rw [mul_assoc, ← pow_add]
  have h2 : m0 * p ^ t * p ^ (r - 1) = m0 * p ^ (t + r - 1) := by
    rw [mul_assoc, ← pow_add, show t + (r - 1) = t + r - 1 by omega]
  rw [h1, h2]
  exact dvd_trans (pow_dvd_pow (p : R) (Nat.mul_le_mul_right (k - 1) (Nat.le_add_left r t)))
    (h m0 hm0_pos hnm0 (t + r) (by omega))

end Predicates

/-! ### 2. Telescoping identities and the Fundamental Equivalence Theorem -/

section FundamentalEquivalence
variable {R : Type*} [CommRing R]

/-- At $r = 1$ with $p \nmid m$, $T(a, m, 1) = (a(m p) - \alpha a(m)) - \beta a(m)$. -/
theorem asdThreeTerm_eq_twoTerm_sub_one (a : ℕ → R) {a_p ε α β : R} {p k m : ℕ}
    (hsum : α + β = a_p) (hnm : ¬ p ∣ m) :
    asdThreeTerm a a_p ε p k m 1 = (a (m * p) - α * a m) - β * a m := by
  rw [asdThreeTerm_def, pow_one, Nat.sub_self, pow_zero, mul_one, heckePrev_one_of_not_dvd a hnm,
    mul_zero, add_zero, ← hsum]
  ring

/-- For $r \ge 2$, $T(a, m, r) = d_r(m) - \beta\,d_{r-1}(m)$ where
$d_j(m) = a(m p^j) - \alpha a(m p^{j-1})$. -/
theorem asdThreeTerm_eq_twoTerm_sub_of_two_le (a : ℕ → R) {a_p ε α β : R} {p k m r : ℕ}
    (hsum : α + β = a_p) (hmul : α * β = ε * (p : R) ^ (k - 1)) (hr : 2 ≤ r) :
    asdThreeTerm a a_p ε p k m r =
      (a (m * p ^ r) - α * a (m * p ^ (r - 1))) -
        β * (a (m * p ^ (r - 1)) - α * a (m * p ^ (r - 2))) := by
  rw [asdThreeTerm_def, heckePrev_of_two_le a p m hr, ← hsum, ← hmul]
  ring

/-- Exact telescoping expansion of $a(m p^r) - \alpha a(m p^{r-1})$ in terms of $\beta^r a(m)$ and
the three-term values $T(a, m, j + 1)$ ($0 \le j < r$) when $p \nmid m$ and $r \ge 1$. -/
theorem twoTerm_eq_pow_add_sum_asdThreeTerm (a : ℕ → R) {a_p ε α β : R} {p k m r : ℕ}
    (hsum : α + β = a_p) (hmul : α * β = ε * (p : R) ^ (k - 1)) (hnm : ¬ p ∣ m) (hr : 1 ≤ r) :
    a (m * p ^ r) - α * a (m * p ^ (r - 1)) =
      β ^ r * a m + ∑ j ∈ Finset.range r, β ^ (r - 1 - j) * asdThreeTerm a a_p ε p k m (j + 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
  induction s with
  | zero =>
    simp only [zero_add, pow_one, Nat.sub_self, pow_zero, mul_one, Finset.range_one,
      Finset.sum_singleton, one_mul]
    linear_combination -(asdThreeTerm_eq_twoTerm_sub_one a (ε := ε) (k := k) hsum hnm)
  | succ t ih =>
    have hstep := asdThreeTerm_eq_twoTerm_sub_of_two_le a hsum hmul (m := m)
      (by omega : 2 ≤ t + 1 + 1)
    have hprev := ih (by omega : 1 ≤ t + 1)
    rw [Nat.add_sub_cancel] at hstep hprev ⊢
    have hrec : a (m * p ^ (t + 1 + 1)) - α * a (m * p ^ (t + 1)) =
        β * (a (m * p ^ (t + 1)) - α * a (m * p ^ t)) +
          asdThreeTerm a a_p ε p k m (t + 1 + 1) := by
      rw [show t + 1 + 1 - 2 = t by omega] at hstep
      linear_combination -hstep
    rw [hrec, hprev,
      Finset.sum_range_succ (fun j : ℕ ↦ β ^ (t + 1 - j) * asdThreeTerm a a_p ε p k m (j + 1))
        (t + 1),
      Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum]
    have hsum_eq : ∑ x ∈ Finset.range (t + 1),
        β * (β ^ (t - x) * asdThreeTerm a a_p ε p k m (x + 1)) =
        ∑ x ∈ Finset.range (t + 1),
          β ^ (t + 1 - x) * asdThreeTerm a a_p ε p k m (x + 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hlt : x < t + 1 := Finset.mem_range.mp hx
      rw [← mul_assoc, ← pow_succ', show t - x + 1 = t + 1 - x by omega]
    rw [hsum_eq]
    ring

/-- Finite-level equivalence ($1 \le j \le R_0$) between three-term Atkin–Swinnerton-Dyer
congruences and two-term unit-root congruences for $p \nmid m$. -/
theorem forall_dvd_asdThreeTerm_iff_twoTerm (a : ℕ → R) {a_p ε α β : R} {p k m R₀ : ℕ}
    (hsum : α + β = a_p) (hmul : α * β = ε * (p : R) ^ (k - 1)) (hβ : (p : R) ^ (k - 1) ∣ β)
    (hnm : ¬ p ∣ m) :
    (∀ j, 1 ≤ j → j ≤ R₀ → (p : R) ^ (j * (k - 1)) ∣ asdThreeTerm a a_p ε p k m j) ↔
      (∀ j, 1 ≤ j → j ≤ R₀ →
        (p : R) ^ (j * (k - 1)) ∣ a (m * p ^ j) - α * a (m * p ^ (j - 1))) := by
  have hβ_pow : ∀ s : ℕ, (p : R) ^ (s * (k - 1)) ∣ β ^ s := fun s ↦ by
    rw [mul_comm s (k - 1), pow_mul]
    exact pow_dvd_pow_of_dvd hβ s
  refine ⟨fun h3 r hr1 hrR ↦ ?_, fun h2 j hj1 hjR ↦ ?_⟩
  · rw [twoTerm_eq_pow_add_sum_asdThreeTerm a hsum hmul hnm hr1]
    refine dvd_add (dvd_mul_of_dvd_left (hβ_pow r) (a m)) (Finset.dvd_sum fun j hj ↦ ?_)
    have hlt : j < r := Finset.mem_range.mp hj
    have hprod := mul_dvd_mul (hβ_pow (r - 1 - j)) (h3 (j + 1) (by omega) (by omega))
    rwa [← pow_add, ← Nat.add_mul, show r - 1 - j + (j + 1) = r by omega] at hprod
  · by_cases hj2 : 2 ≤ j
    · rw [asdThreeTerm_eq_twoTerm_sub_of_two_le a hsum hmul hj2]
      have hprod := mul_dvd_mul hβ (h2 (j - 1) (by omega) (by omega))
      rw [← pow_add, show k - 1 + (j - 1) * (k - 1) = j * (k - 1) by
        rcases j with _ | j'
        · omega
        · rw [Nat.add_sub_cancel, Nat.add_mul, one_mul, add_comm],
        show j - 1 - 1 = j - 2 by omega] at hprod
      exact dvd_sub (h2 j hj1 hjR) hprod
    · obtain rfl : j = 1 := by omega
      rw [asdThreeTerm_eq_twoTerm_sub_one a hsum hnm, one_mul]
      have h1 := h2 1 le_rfl hjR
      rw [one_mul, pow_one, Nat.sub_self, pow_zero, mul_one] at h1
      exact dvd_sub h1 (dvd_mul_of_dvd_left hβ (a m))

/-- **Fundamental Equivalence Theorem (Atkin–Swinnerton-Dyer 1971, Katz 1973)**:
for prime $p$, whenever $\alpha + \beta = a_p$, $\alpha \beta = \varepsilon p^{k-1}$, and
$p^{k-1} \mid \beta$, `IsAtkinSwinnertonSeq` is equivalent to `IsUnitRootSeq`. -/
theorem isAtkinSwinnertonSeq_iff_isUnitRootSeq {p : ℕ} (hp : p.Prime) {k : ℕ} {a_p ε α β : R}
    (hsum : α + β = a_p) (hmul : α * β = ε * (p : R) ^ (k - 1)) (hβ : (p : R) ^ (k - 1) ∣ β)
    (a : ℕ → R) :
    IsAtkinSwinnertonSeq p k a_p ε a ↔ IsUnitRootSeq p k α a := by
  rw [isAtkinSwinnertonSeq_iff_not_dvd hp, isUnitRootSeq_iff_not_dvd hp]
  refine ⟨fun h m hm hnm r hr ↦ ?_, fun h m hm hnm r hr ↦ ?_⟩
  · exact (forall_dvd_asdThreeTerm_iff_twoTerm a hsum hmul hβ hnm (R₀ := r)).mp
      (fun j hj1 _ ↦ h m hm hnm j hj1) r hr le_rfl
  · exact (forall_dvd_asdThreeTerm_iff_twoTerm a hsum hmul hβ hnm (R₀ := r)).mpr
      (fun j hj1 _ ↦ h m hm hnm j hj1) r hr le_rfl

/-- Equivalence under `IsUnitRootSplitting` of $P_{a_p,\varepsilon,p,k}(T)$ over any ring $R$. -/
theorem isAtkinSwinnertonSeq_iff_of_isUnitRootSplitting {p : ℕ} (hp : p.Prime) {k : ℕ}
    {a_p ε α β : R} (hsplit : IsUnitRootSplitting a_p (ε * (p : R) ^ (k - 1)) α β) (a : ℕ → R) :
    IsAtkinSwinnertonSeq p k a_p ε a ↔ IsUnitRootSeq p k α a := by
  have hdef := (isUnitRootSplitting_def a_p (ε * (p : R) ^ (k - 1)) α β).mp hsplit
  rcases hdef.1 with ⟨u, hu⟩
  have hβ : (p : R) ^ (k - 1) ∣ β := by
    rw [hsplit.versatile_eq hu]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ ε) _
  exact isAtkinSwinnertonSeq_iff_isUnitRootSeq hp hdef.2.1 hdef.2.2 hβ a

/-- **$p$-adic Equivalence Theorem**: over $\mathbb{Z}_p$ for $k \ge 2$ and ordinary
$a_p \in \mathbb{Z}_p^\times$, `IsAtkinSwinnertonSeq` holds iff `IsUnitRootSeq` holds for the
unique Hensel unit root `padicUnitRoot hk ha ε`. -/
theorem isAtkinSwinnertonSeq_padic_iff_unitRoot {p k : ℕ} [hp : Fact p.Prime] (hk : 2 ≤ k)
    {a_p : ℤ_[p]} (ha : IsUnit a_p) (ε : ℤ_[p]) (a : ℕ → ℤ_[p]) :
    IsAtkinSwinnertonSeq p k a_p ε a ↔ IsUnitRootSeq p k (padicUnitRoot hk ha ε) a :=
  isAtkinSwinnertonSeq_iff_of_isUnitRootSplitting hp.out (isUnitRootSplitting_padic hk ha ε) a

/-- Stronger $(j + 1)(k - 1)$ three-term congruences for $1 \le j \le r$ imply the $r(k - 1)$
two-term congruence when $p \nmid m$. -/
theorem dvd_twoTerm_of_succ_mul_dvd_asdThreeTerm (a : ℕ → R) {a_p ε α β : R} {p k m r : ℕ}
    (hsum : α + β = a_p) (hmul : α * β = ε * (p : R) ^ (k - 1)) (hβ : (p : R) ^ (k - 1) ∣ β)
    (hnm : ¬ p ∣ m) (hr : 1 ≤ r)
    (h3 : ∀ j, 1 ≤ j → j ≤ r → (p : R) ^ ((j + 1) * (k - 1)) ∣ asdThreeTerm a a_p ε p k m j) :
    (p : R) ^ (r * (k - 1)) ∣ a (m * p ^ r) - α * a (m * p ^ (r - 1)) := by
  refine (forall_dvd_asdThreeTerm_iff_twoTerm a hsum hmul hβ hnm (R₀ := r)).mp (fun j hj1 hjr ↦ ?_)
    r hr le_rfl
  exact dvd_trans (pow_dvd_pow (p : R) (Nat.mul_le_mul_right (k - 1) j.le_succ)) (h3 j hj1 hjr)

/-- Every `IsUnitRootSeq` satisfies $a(m p^r) \equiv \alpha^r a(m) \pmod{p^{k-1}}$ for $m \ge 1$. -/
theorem IsUnitRootSeq.dvd_apply_mul_pow_sub {p k : ℕ} {α : R} {a : ℕ → R}
    (h : IsUnitRootSeq p k α a) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (p : R) ^ (k - 1) ∣ a (m * p ^ r) - α ^ r * a m := by
  induction r with
  | zero => simp
  | succ s ih =>
    have hstep := dvd_trans
      (pow_dvd_pow (p : R) (Nat.le_mul_of_pos_left (k - 1) (Nat.succ_pos s)))
      (h m hm (s + 1) (Nat.succ_pos s))
    rw [Nat.add_sub_cancel] at hstep
    have hcomb := dvd_add hstep (dvd_mul_of_dvd_right ih α)
    rwa [show (a (m * p ^ (s + 1)) - α * a (m * p ^ s)) + α * (a (m * p ^ s) - α ^ s * a m) =
      a (m * p ^ (s + 1)) - α ^ (s + 1) * a m by
      rw [pow_succ']
      ring] at hcomb

end FundamentalEquivalence

/-! ### 3. Exact Hecke eigenforms and Dwork $p$-adic ratio convergence -/

section HeckeAndDwork
variable {R : Type*} [CommRing R]

/-- Exact Hecke eigenform sequence predicate at $p$: $T(a, m, r) = 0$ for all $m, r \ge 1$. -/
@[expose] def IsHeckeEigenSeq (p k : ℕ) (a_p ε : R) (a : ℕ → R) : Prop :=
  ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → asdThreeTerm a a_p ε p k m r = 0

/-- Unfolding characterization of `IsHeckeEigenSeq`. -/
theorem isHeckeEigenSeq_def (p k : ℕ) (a_p ε : R) (a : ℕ → R) :
    IsHeckeEigenSeq p k a_p ε a ↔
      ∀ m, 1 ≤ m → ∀ r, 1 ≤ r → asdThreeTerm a a_p ε p k m r = 0 := Iff.rfl

/-- Classical Hecke recursion characterization of `IsHeckeEigenSeq` for prime $p$. -/
theorem isHeckeEigenSeq_iff_mul_prime {p : ℕ} (hp : p.Prime) (k : ℕ) (a_p ε : R) (a : ℕ → R) :
    IsHeckeEigenSeq p k a_p ε a ↔
      ∀ n, 1 ≤ n →
        a (n * p) = a_p * a n - ε * (p : R) ^ (k - 1) * (if p ∣ n then a (n / p) else 0) := by
  refine ⟨fun h n hn ↦ ?_, fun h m hm r hr ↦ ?_⟩
  · have h1 := h n hn 1 le_rfl
    rw [asdThreeTerm_def, pow_one, Nat.sub_self, pow_zero, mul_one, heckePrev_def] at h1
    simp only [show ¬ (2 ≤ 1) by decide, ↓reduceIte] at h1
    linear_combination h1
  · let n := m * p ^ (r - 1)
    have hn : 1 ≤ n := Nat.mul_pos hm (pow_pos hp.pos (r - 1))
    have hrec := h n hn
    have hnp : n * p = m * p ^ r := by
      dsimp only [n]
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
      rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
    have hprev : (if p ∣ n then a (n / p) else 0) = heckePrev a p m r := by
      by_cases hr2 : 2 ≤ r
      · have hdvd : p ∣ n := by
          dsimp only [n]
          exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : r - 1 ≠ 0)) m
        have hdiv : n / p = m * p ^ (r - 2) := by
          dsimp only [n]
          rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, ← mul_assoc,
            Nat.mul_div_cancel _ hp.pos]
        simp only [hdvd, ↓reduceIte, hdiv, heckePrev_of_two_le a p m hr2]
      · obtain rfl : r = 1 := by omega
        dsimp only [n]
        simp [heckePrev_def]
    rw [asdThreeTerm_def, ← hnp, ← hprev, hrec]
    ring

/-- Every exact Hecke eigenform sequence satisfies `IsAtkinSwinnertonSeq`. -/
theorem IsHeckeEigenSeq.isAtkinSwinnertonSeq {p k : ℕ} {a_p ε : R} {a : ℕ → R}
    (h : IsHeckeEigenSeq p k a_p ε a) : IsAtkinSwinnertonSeq p k a_p ε a := by
  intro m hm r hr
  rw [h m hm r hr]
  exact dvd_zero _

/-- For an exact Hecke eigenform sequence and $p \nmid m$,
$a(m p^r) - \alpha a(m p^{r-1}) = \beta^r a(m)$. -/
theorem IsHeckeEigenSeq.twoTerm_eq_pow_mul {p k : ℕ} {a_p ε α β : R} {a : ℕ → R}
    (h : IsHeckeEigenSeq p k a_p ε a) (hsum : α + β = a_p)
    (hmul : α * β = ε * (p : R) ^ (k - 1)) {m r : ℕ} (hm : 1 ≤ m) (hnm : ¬ p ∣ m) (hr : 1 ≤ r) :
    a (m * p ^ r) - α * a (m * p ^ (r - 1)) = β ^ r * a m := by
  rw [twoTerm_eq_pow_add_sum_asdThreeTerm a hsum hmul hnm hr]
  have hsum0 : ∑ j ∈ Finset.range r,
      β ^ (r - 1 - j) * asdThreeTerm a a_p ε p k m (j + 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [h m hm (j + 1) (Nat.succ_pos j), mul_zero]
  rw [hsum0, add_zero]

/-- Exact Euler–Lucas formula $a(m p^r) = u_r(a_p, \varepsilon p^{k-1})\,a(m)$ for Hecke
eigenform sequences when $p \nmid m$. -/
theorem IsHeckeEigenSeq.apply_mul_pow_eq_eulerLucasSeq {p k : ℕ} {a_p ε : R} {a : ℕ → R}
    (h : IsHeckeEigenSeq p k a_p ε a) {m : ℕ} (hm : 1 ≤ m) (hnm : ¬ p ∣ m) (r : ℕ) :
    a (m * p ^ r) = eulerLucasSeq a_p (ε * (p : R) ^ (k - 1)) r * a m := by
  refine Nat.strong_induction_on r fun n ih ↦ ?_
  rcases n with _ | _ | t
  · simp
  · have h1 := h m hm 1 le_rfl
    rw [asdThreeTerm_def, pow_one, Nat.sub_self, pow_zero, mul_one,
      heckePrev_one_of_not_dvd a hnm, mul_zero, add_zero] at h1
    rw [pow_one, eulerLucasSeq_one]
    linear_combination h1
  · have h2 := h m hm (t + 2) (by omega)
    rw [asdThreeTerm_def, heckePrev_of_two_le a p m (by omega : 2 ≤ t + 2),
      show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega,
      ih (t + 1) (by omega), ih t (by omega)] at h2
    rw [eulerLucasSeq_add_two]
    linear_combination h2

/-- **$p$-adic Asymptotic Scalar Theorem**: for any `IsUnitRootSeq p k α a` over $\mathbb{Z}_p$
with $k \ge 2$ and $\alpha \in \mathbb{Z}_p^\times$, and every $m \ge 1$, there exists a scalar
$c \in \mathbb{Z}_p$ such that $p^{(r+1)(k-1)} \mid (a(m p^r) - c \alpha^r)$ for all $r \ge 0$. -/
theorem IsUnitRootSeq.exists_asymptoticLimit_padic {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {α : ℤ_[p]} (hα : IsUnit α) {a : ℕ → ℤ_[p]} (ha : IsUnitRootSeq p k α a)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ c : ℤ_[p], (p : ℤ_[p]) ^ (k - 1) ∣ c - a m ∧
      ∀ r : ℕ, (p : ℤ_[p]) ^ ((r + 1) * (k - 1)) ∣ a (m * p ^ r) - c * α ^ r := by
  rcases hα with ⟨u, rfl⟩
  let ξ : ℕ → ℤ_[p] := fun r ↦ a (m * p ^ r) * (↑u⁻¹ : ℤ_[p]) ^ r
  have hstep : ∀ j : ℕ, (p : ℤ_[p]) ^ ((j + 1) * (k - 1)) ∣ ξ (j + 1) - ξ j := fun j ↦ by
    have hd := ha m hm (j + 1) (Nat.succ_pos j)
    rw [Nat.add_sub_cancel] at hd
    have heq : ξ (j + 1) - ξ j =
        (a (m * p ^ (j + 1)) - (u : ℤ_[p]) * a (m * p ^ j)) * (↑u⁻¹ : ℤ_[p]) ^ (j + 1) := by
      dsimp only [ξ]
      have hinv : (u : ℤ_[p]) * ↑u⁻¹ = 1 := Units.mul_inv u
      rw [pow_succ' (↑u⁻¹ : ℤ_[p]) j]
      linear_combination a (m * p ^ j) * (↑u⁻¹ : ℤ_[p]) ^ j * hinv
    rw [heq]
    exact dvd_mul_of_dvd_left hd _
  have hdiff : ∀ r d : ℕ, (p : ℤ_[p]) ^ ((r + 1) * (k - 1)) ∣ ξ r - ξ (r + d) := by
    intro r d
    induction d with
    | zero => simp
    | succ s ih =>
      have hs := dvd_trans
        (pow_dvd_pow (p : ℤ_[p])
          (Nat.mul_le_mul_right (k - 1) (by omega : r + 1 ≤ r + s + 1)))
        (dvd_neg.mpr (hstep (r + s)))
      rw [neg_sub, show r + s + 1 = r + (s + 1) by omega] at hs
      simpa [sub_add_sub_cancel] using dvd_add ih hs
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hk1 : 0 < k - 1 := by omega
  have hI_pow : ∀ N : ℕ, ∀ x : ℤ_[p], x ∈ I ^ N ↔ (p : ℤ_[p]) ^ N ∣ x := fun N x ↦ by
    dsimp only [I]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hcauchy : ∀ {r s : ℕ}, r ≤ s → ξ r ≡ ξ s [SMOD (I ^ r • ⊤ : Submodule ℤ_[p] ℤ_[p])] := by
    intro r s hrs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hI_pow]
    exact dvd_trans
      (pow_dvd_pow (p : ℤ_[p]) ((Nat.le_succ r).trans (Nat.le_mul_of_pos_right (r + 1) hk1)))
      (hdiff r d)
  obtain ⟨c, hc_lim⟩ := IsPrecomplete.prec (I := I) (M := ℤ_[p]) inferInstance hcauchy
  have hc_dvd : ∀ r : ℕ, (p : ℤ_[p]) ^ ((r + 1) * (k - 1)) ∣ ξ r - c := fun r ↦ by
    let M := (r + 1) * (k - 1)
    have hrM : r ≤ M := (Nat.le_succ r).trans (Nat.le_mul_of_pos_right (r + 1) hk1)
    obtain ⟨d, hM⟩ := Nat.exists_eq_add_of_le hrM
    have h1 : (p : ℤ_[p]) ^ M ∣ ξ r - ξ M := by
      have hd := hdiff r d
      rwa [← hM] at hd
    have h2 : (p : ℤ_[p]) ^ M ∣ ξ M - c := by
      rw [← hI_pow]
      simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hc_lim M
    simpa [sub_add_sub_cancel] using dvd_add h1 h2
  refine ⟨c, ?_, fun r ↦ ?_⟩
  · have h0 := dvd_neg.mpr (hc_dvd 0)
    simpa [ξ, neg_sub] using h0
  · have hr := dvd_mul_of_dvd_left (hc_dvd r) ((u : ℤ_[p]) ^ r)
    have heq : (ξ r - c) * (u : ℤ_[p]) ^ r = a (m * p ^ r) - c * (u : ℤ_[p]) ^ r := by
      dsimp only [ξ]
      rw [sub_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    rwa [heq] at hr

/-- Over $\mathbb{Z}_p$ with $k \ge 2$ and $\alpha \in \mathbb{Z}_p^\times$, if $a(m) \in
\mathbb{Z}_p^\times$, then $a(m p^r) \in \mathbb{Z}_p^\times$ for every $r \ge 0$. -/
theorem IsUnitRootSeq.isUnit_apply_mul_pow {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) {α : ℤ_[p]}
    (hα : IsUnit α) {a : ℕ → ℤ_[p]} (ha : IsUnitRootSeq p k α a) {m : ℕ} (hm : 1 ≤ m)
    (ham : IsUnit (a m)) (r : ℕ) : IsUnit (a (m * p ^ r)) := by
  rw [isUnit_padicInt_iff_not_dvd]
  intro hp_dvd
  have hsub := dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega : k - 1 ≠ 0))
    (ha.dvd_apply_mul_pow_sub hm r)
  have hprod_dvd : (p : ℤ_[p]) ∣ α ^ r * a m := by simpa using dvd_sub hp_dvd hsub
  exact (isUnit_padicInt_iff_not_dvd (α ^ r * a m)).mp ((hα.pow r).mul ham) hprod_dvd

/-- Consecutive unit-ratio congruence $p^{r(k-1)} \mid (a(m p^r)\,u_{r-1}^{-1} - \alpha)$. -/
theorem IsUnitRootSeq.dvd_ratio_sub_unitRoot {p k : ℕ} {α : R} {a : ℕ → R}
    (ha : IsUnitRootSeq p k α a) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) {u : Rˣ}
    (hu : (u : R) = a (m * p ^ (r - 1))) :
    (p : R) ^ (r * (k - 1)) ∣ a (m * p ^ r) * ↑u⁻¹ - α := by
  have hd := dvd_mul_of_dvd_left (ha m hm r hr) (↑u⁻¹ : R)
  have heq : (a (m * p ^ r) - α * a (m * p ^ (r - 1))) * ↑u⁻¹ = a (m * p ^ r) * ↑u⁻¹ - α := by
    rw [← hu, sub_mul, mul_assoc, Units.mul_inv, mul_one]
  rwa [heq] at hd

/-- Explicit $p$-adic norm bound $\lVert a(m p^{r+1})/a(m p^r) - \alpha \rVert_p \le
p^{-(r+1)(k-1)}$ in $\mathbb{Q}_p$. -/
theorem IsUnitRootSeq.norm_dworkRatio_sub_le_padic {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {α : ℤ_[p]} (hα : IsUnit α) {a : ℕ → ℤ_[p]} (ha : IsUnitRootSeq p k α a) {m : ℕ}
    (hm : 1 ≤ m) (ham : IsUnit (a m)) (r : ℕ) :
    ‖(a (m * p ^ (r + 1)) : ℚ_[p]) / (a (m * p ^ r) : ℚ_[p]) - (α : ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(((r + 1) * (k - 1) : ℕ) : ℤ)) := by
  have hur : IsUnit (a (m * p ^ r)) := ha.isUnit_apply_mul_pow hk hα hm ham r
  have hnorm_ur : ‖(a (m * p ^ r) : ℚ_[p])‖ = 1 := by
    rw [PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp hur
  have hur_ne : (a (m * p ^ r) : ℚ_[p]) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hnorm_ur
    norm_num at hnorm_ur
  have hdiv_eq : (a (m * p ^ (r + 1)) : ℚ_[p]) / (a (m * p ^ r) : ℚ_[p]) - (α : ℚ_[p]) =
      (((a (m * p ^ (r + 1)) - α * a (m * p ^ r) : ℤ_[p]) : ℚ_[p])) /
        (a (m * p ^ r) : ℚ_[p]) := by
    push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hur_ne]
  rcases ha m hm (r + 1) (Nat.succ_pos r) with ⟨q, hq⟩
  rw [Nat.add_sub_cancel] at hq
  rw [hdiv_eq, norm_div, hnorm_ur, div_one, PadicInt.norm_coe, hq, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) (PadicInt.norm_le_one q)

/-- **Dwork Ratio Convergence Theorem**: in $\mathbb{Q}_p$, consecutive $p$-power ratios
$a(m p^{r+1}) / a(m p^r)$ converge to the unit root $\alpha$ as $r \to \infty$. -/
theorem IsUnitRootSeq.tendsto_dworkRatio_padic {p k : ℕ} [hp : Fact p.Prime] (hk : 2 ≤ k)
    {α : ℤ_[p]} (hα : IsUnit α) {a : ℕ → ℤ_[p]} (ha : IsUnitRootSeq p k α a) {m : ℕ}
    (hm : 1 ≤ m) (ham : IsUnit (a m)) :
    Filter.Tendsto (fun r : ℕ ↦ (a (m * p ^ (r + 1)) : ℚ_[p]) / (a (m * p ^ r) : ℚ_[p]))
      Filter.atTop (nhds (α : ℚ_[p])) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨N, fun r hr ↦ ?_⟩
  rw [dist_eq_norm]
  have hle_exp : -(((r + 1) * (k - 1) : ℕ) : ℤ) ≤ -(N : ℤ) := by
    have hnat : N ≤ (r + 1) * (k - 1) :=
      (hr.trans (Nat.le_succ r)).trans (Nat.le_mul_of_pos_right (r + 1) (by omega : 0 < k - 1))
    omega
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  exact (ha.norm_dworkRatio_sub_le_padic hk hα hm ham r).trans_lt
    ((zpow_le_zpow_right₀ hp1 hle_exp).trans_lt hN)

/-- Uniqueness of the unit root $\alpha \in \mathbb{Z}_p^\times$ attached to a sequence with
$a(m) \in \mathbb{Z}_p^\times$. -/
theorem IsUnitRootSeq.unitRoot_unique_padic {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {α α' : ℤ_[p]} (hα : IsUnit α) {a : ℕ → ℤ_[p]} (ha : IsUnitRootSeq p k α a)
    (ha' : IsUnitRootSeq p k α' a) {m : ℕ} (hm : 1 ≤ m) (ham : IsUnit (a m)) : α = α' := by
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[p]) (α - α')
  intro n
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top,
    PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hu := ha.isUnit_apply_mul_pow hk hα hm ham (n - 1)
    have hsub := dvd_sub (ha' m hm n (Nat.pos_of_ne_zero hn)) (ha m hm n (Nat.pos_of_ne_zero hn))
    rw [show (a (m * p ^ n) - α' * a (m * p ^ (n - 1))) -
        (a (m * p ^ n) - α * a (m * p ^ (n - 1))) =
        a (m * p ^ (n - 1)) * (α - α') by ring] at hsub
    exact dvd_trans
      (pow_dvd_pow (p : ℤ_[p]) (Nat.le_mul_of_pos_right n (by omega : 0 < k - 1)))
      (hu.dvd_mul_left.mp hsub)

end HeckeAndDwork

/-! ### 4. Serre–Tate formal-torus power series, Cartier operators, and submodule rigidity -/

section TorusAndSubmodules
variable {R : Type*} [CommRing R]

/-- Reduced formal $q$-series $F_a(X) = \sum_{n \ge 1} a(n) X^n \in R[[X]]$. -/
def qSeries (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else a n

/-- Coefficient formula for `qSeries`. -/
@[scoped simp] theorem coeff_qSeries (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (qSeries a) = if n = 0 then 0 else a n := PowerSeries.coeff_mk n _

/-- `qSeries a` has zero constant term. -/
@[scoped simp] theorem constantCoeff_qSeries (a : ℕ → R) :
    PowerSeries.constantCoeff (qSeries a) = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Formal-torus logarithmic-differential relation $F_a(X) = X \cdot \omega_a(X)$ in $R[[X]]$. -/
theorem qSeries_eq_X_mul_diffSeries (a : ℕ → R) :
    qSeries a = PowerSeries.X * diffSeries a := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_qSeries, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  · rw [coeff_qSeries, PowerSeries.coeff_succ_X_mul, coeff_diffSeries]
    simp

variable (R) in
/-- The $U_p$ operator on $R[[X]]$, realized as the Cartier operator $\mathscr{C}_{p,0}$. -/
noncomputable def upOperator (p : ℕ) : PowerSeries R →ₗ[R] PowerSeries R :=
  PowerSeries.cartier R p 0

variable (R) in
/-- The differential Cartier operator $\mathscr{C}_{p,p-1}$ on $R[[X]]$. -/
noncomputable def cartierDiffOperator (p : ℕ) : PowerSeries R →ₗ[R] PowerSeries R :=
  PowerSeries.cartier R p (p - 1)

/-- For $p, n \ge 1$, the $n$-th coefficient of `upOperator R p (qSeries a)` is $a(p n)$. -/
theorem coeff_upOperator_qSeries (a : ℕ → R) {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    PowerSeries.coeff n (upOperator R p (qSeries a)) = a (p * n) := by
  have hne : p * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp hn)
  simp [upOperator, hne]

/-- Coefficient action of `cartierDiffOperator` on `diffSeries a` for $p \ge 1$. -/
theorem coeff_cartierDiffOperator_diffSeries (a : ℕ → R) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    PowerSeries.coeff n (cartierDiffOperator R p (diffSeries a)) = a (p * (n + 1)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : p ≠ 0)
  rw [cartierDiffOperator, PowerSeries.coeff_cartier, coeff_diffSeries, Nat.add_sub_cancel]
  exact congrArg a (by ring)

/-- Cartier compatibility $X \cdot \mathscr{C}_{p,p-1}(\omega_a) = \mathscr{C}_{p,0}(F_a)$ for
$p \ge 1$. -/
theorem X_mul_cartierDiffOperator_diffSeries (a : ℕ → R) {p : ℕ} (hp : 1 ≤ p) :
    PowerSeries.X * cartierDiffOperator R p (diffSeries a) = upOperator R p (qSeries a) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      upOperator, PowerSeries.constantCoeff_cartier, coeff_qSeries]
    simp
  · rw [PowerSeries.coeff_succ_X_mul, coeff_cartierDiffOperator_diffSeries a hp m,
      coeff_upOperator_qSeries a hp (Nat.succ_pos m)]

/-- Hecke–Cartier residual series $\mathscr{C}_{p,0}(F) - a_p F + \varepsilon p^{k-1} F(X^p)$. -/
noncomputable def heckeResidualSeries (a_p ε : R) (p : ℕ) (hp : p ≠ 0) (k : ℕ)
    (F : PowerSeries R) : PowerSeries R :=
  upOperator R p F - a_p • F + (ε * (p : R) ^ (k - 1)) • PowerSeries.expand p hp F

/-- Coefficient identification: at $n = m p^{r-1}$ ($m, r \ge 1$), the coefficient of
`heckeResidualSeries` on `qSeries a` equals `asdThreeTerm a a_p ε p k m r`. -/
theorem coeff_heckeResidualSeries_qSeries (a : ℕ → R) (a_p ε : R) {p : ℕ} (hp : p ≠ 0)
    (k : ℕ) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    PowerSeries.coeff (m * p ^ (r - 1)) (heckeResidualSeries a_p ε p hp k (qSeries a)) =
      asdThreeTerm a a_p ε p k m r := by
  let N := m * p ^ (r - 1)
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp
  have hN_pos : 1 ≤ N := Nat.mul_pos hm (pow_pos hp_pos (r - 1))
  have hN_ne : N ≠ 0 := Nat.ne_of_gt hN_pos
  have hpN : p * N = m * p ^ r := by
    dsimp only [N]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [heckeResidualSeries, map_add, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    smul_eq_mul, smul_eq_mul, coeff_upOperator_qSeries a hp_pos hN_pos, hpN,
    coeff_qSeries a N]
  simp only [hN_ne, ↓reduceIte]
  rw [asdThreeTerm_def]
  congr 2
  by_cases hr2 : 2 ≤ r
  · have hN_mul : m * p ^ (r - 1) = p * (m * p ^ (r - 2)) := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
      ring
    have hM_ne : m * p ^ (r - 2) ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hm (pow_pos hp_pos (r - 2)))
    rw [hN_mul, PowerSeries.coeff_expand_mul, coeff_qSeries, heckePrev_of_two_le a p m hr2]
    simp [hM_ne]
  · obtain rfl : r = 1 := by omega
    rw [Nat.sub_self, pow_zero, mul_one]
    by_cases hpm : p ∣ m
    · rcases hpm with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hq
        omega
      rw [heckePrev_one_of_dvd a ⟨q, hq⟩, hq, PowerSeries.coeff_expand_mul,
        Nat.mul_div_cancel_left q hp_pos, coeff_qSeries]
      simp [hq_ne]
    · rw [PowerSeries.coeff_expand_of_not_dvd p hp _ hpm, heckePrev_one_of_not_dvd a hpm]

/-- Formal power-series characterization of `IsAtkinSwinnertonSeq` via `heckeResidualSeries`. -/
theorem isAtkinSwinnertonSeq_iff_heckeResidualSeries {p : ℕ} (hp : p.Prime) (k : ℕ) (a_p ε : R)
    (a : ℕ → R) :
    IsAtkinSwinnertonSeq p k a_p ε a ↔
      ∀ n, 1 ≤ n →
        (p : R) ^ ((multiplicity p n + 1) * (k - 1)) ∣
          PowerSeries.coeff n (heckeResidualSeries a_p ε p hp.ne_zero k (qSeries a)) := by
  rw [isAtkinSwinnertonSeq_iff_not_dvd hp]
  refine ⟨fun h n hn ↦ ?_, fun h m hm hnm r hr ↦ ?_⟩
  · obtain ⟨m, t, hm_pos, hnm, rfl⟩ := exists_not_dvd_mul_pow hp hn
    have ht_eq : m * p ^ t = m * p ^ ((t + 1) - 1) := by simp
    rw [multiplicity_mul_pow_of_not_dvd hp hnm, ht_eq,
      coeff_heckeResidualSeries_qSeries a a_p ε hp.ne_zero k hm_pos (Nat.succ_pos t)]
    exact h m hm_pos hnm (t + 1) (Nat.succ_pos t)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
    have hn_pos : 1 ≤ m * p ^ t := Nat.mul_pos hm (pow_pos hp.pos t)
    have hh := h (m * p ^ t) hn_pos
    rw [multiplicity_mul_pow_of_not_dvd hp hnm, show m * p ^ t = m * p ^ ((t + 1) - 1) by simp,
      coeff_heckeResidualSeries_qSeries a a_p ε hp.ne_zero k hm (Nat.succ_pos t)] at hh
    exact hh

variable (R) in
/-- $R$-submodule of sequences satisfying `IsAtkinSwinnertonSeq p k a_p ε`. -/
def asdSubmodule (p k : ℕ) (a_p ε : R) : Submodule R (ℕ → R) where
  carrier := {a | IsAtkinSwinnertonSeq p k a_p ε a}
  zero_mem' m _ r _ := by
    rw [asdThreeTerm_zero]
    exact dvd_zero _
  add_mem' {a b} ha hb m hm r hr := by
    rw [asdThreeTerm_add]
    exact dvd_add (ha m hm r hr) (hb m hm r hr)
  smul_mem' c {a} ha m hm r hr := by
    rw [asdThreeTerm_smul]
    exact dvd_mul_of_dvd_right (ha m hm r hr) c

/-- Membership characterization for `asdSubmodule`. -/
@[scoped simp] theorem mem_asdSubmodule_iff (p k : ℕ) (a_p ε : R) (a : ℕ → R) :
    a ∈ asdSubmodule R p k a_p ε ↔ IsAtkinSwinnertonSeq p k a_p ε a := Iff.rfl

variable (R) in
/-- $R$-submodule of sequences satisfying `IsUnitRootSeq p k α`. -/
def unitRootSubmodule (p k : ℕ) (α : R) : Submodule R (ℕ → R) where
  carrier := {a | IsUnitRootSeq p k α a}
  zero_mem' _ _ _ _ := by simp
  add_mem' {a b} ha hb m hm r hr := by
    simp only [Pi.add_apply]
    rw [show a (m * p ^ r) + b (m * p ^ r) - α * (a (m * p ^ (r - 1)) + b (m * p ^ (r - 1))) =
      (a (m * p ^ r) - α * a (m * p ^ (r - 1))) +
        (b (m * p ^ r) - α * b (m * p ^ (r - 1))) by ring]
    exact dvd_add (ha m hm r hr) (hb m hm r hr)
  smul_mem' c {a} ha m hm r hr := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show c * a (m * p ^ r) - α * (c * a (m * p ^ (r - 1))) =
      c * (a (m * p ^ r) - α * a (m * p ^ (r - 1))) by ring]
    exact dvd_mul_of_dvd_right (ha m hm r hr) c

/-- Membership characterization for `unitRootSubmodule`. -/
@[scoped simp] theorem mem_unitRootSubmodule_iff (p k : ℕ) (α : R) (a : ℕ → R) :
    a ∈ unitRootSubmodule R p k α ↔ IsUnitRootSeq p k α a := Iff.rfl

/-- Equality of submodules `asdSubmodule R p k a_p ε = unitRootSubmodule R p k α` under ordinary
factorization. -/
theorem asdSubmodule_eq_unitRootSubmodule {p : ℕ} (hp : p.Prime) {k : ℕ} {a_p ε α β : R}
    (hsum : α + β = a_p) (hmul : α * β = ε * (p : R) ^ (k - 1)) (hβ : (p : R) ^ (k - 1) ∣ β) :
    asdSubmodule R p k a_p ε = unitRootSubmodule R p k α :=
  Submodule.ext fun a ↦ isAtkinSwinnertonSeq_iff_isUnitRootSeq hp hsum hmul hβ a

/-- **Hankel Distinct-Root Non-Closure Theorem**: over $\mathbb{Z}_p$ with $k \ge 2$, if $a$ and
$b$ satisfy `IsUnitRootSeq` for distinct units $\alpha \ne \alpha' \in \mathbb{Z}_p^\times$ and
$a(1), b(1) \in \mathbb{Z}_p^\times$, then $a + b$ satisfies `IsUnitRootSeq p k γ` for NO
$\gamma \in \mathbb{Z}_p$. -/
theorem not_exists_isUnitRootSeq_add_of_ne_padic {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {α α' : ℤ_[p]} (hα : IsUnit α) (hα' : IsUnit α') (hne : α ≠ α') {a b : ℕ → ℤ_[p]}
    (ha : IsUnitRootSeq p k α a) (hb : IsUnitRootSeq p k α' b)
    (ha1 : IsUnit (a 1)) (hb1 : IsUnit (b 1)) :
    ¬ ∃ γ : ℤ_[p], IsUnitRootSeq p k γ (a + b) := by
  obtain ⟨ca, hca1, hca⟩ := ha.exists_asymptoticLimit_padic hk hα le_rfl
  obtain ⟨cb, hcb1, hcb⟩ := hb.exists_asymptoticLimit_padic hk hα' le_rfl
  have hca_u : IsUnit ca := by
    rw [isUnit_padicInt_iff_not_dvd]
    intro hp_ca
    have hd := dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega : k - 1 ≠ 0)) hca1
    exact (isUnit_padicInt_iff_not_dvd (a 1)).mp ha1 (by simpa using dvd_sub hp_ca hd)
  have hcb_u : IsUnit cb := by
    rw [isUnit_padicInt_iff_not_dvd]
    intro hp_cb
    have hd := dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega : k - 1 ≠ 0)) hcb1
    exact (isUnit_padicInt_iff_not_dvd (b 1)).mp hb1 (by simpa using dvd_sub hp_cb hd)
  rintro ⟨γ, hs⟩
  let s : ℕ → ℤ_[p] := a + b
  let t : ℕ → ℤ_[p] := fun n ↦ ca * α ^ n + cb * α' ^ n
  have hst : ∀ n : ℕ, (p : ℤ_[p]) ^ ((n + 1) * (k - 1)) ∣ s (p ^ n) - t n := fun n ↦ by
    have ha_n := hca n
    have hb_n := hcb n
    rw [one_mul] at ha_n hb_n
    have hsum := dvd_add ha_n hb_n
    dsimp only [s, t, Pi.add_apply]
    rwa [show (a (p ^ n) - ca * α ^ n) + (b (p ^ n) - cb * α' ^ n) =
      (a (p ^ n) + b (p ^ n)) - (ca * α ^ n + cb * α' ^ n) by ring] at hsum
  have hdvd_sq : ∀ r : ℕ, (p : ℤ_[p]) ^ (r + 1) ∣ (α - α') ^ 2 := fun r ↦ by
    let M := (r + 1) * (k - 1)
    have hs1 := hs 1 le_rfl (r + 1) (Nat.succ_pos r)
    have hs2 := dvd_trans
      (pow_dvd_pow (p : ℤ_[p]) (Nat.mul_le_mul_right (k - 1) (r + 1).le_succ))
      (hs 1 le_rfl (r + 2) (Nat.succ_pos _))
    rw [one_mul, one_mul, Nat.add_sub_cancel] at hs1
    rw [one_mul, one_mul, show r + 2 - 1 = r + 1 by omega] at hs2
    have hhankel_s : (p : ℤ_[p]) ^ M ∣ s (p ^ (r + 1)) ^ 2 - s (p ^ r) * s (p ^ (r + 2)) := by
      have hcomb := dvd_sub (dvd_mul_of_dvd_right hs1 (s (p ^ (r + 1))))
        (dvd_mul_of_dvd_right hs2 (s (p ^ r)))
      dsimp only [s] at hcomb ⊢
      rwa [show s (p ^ (r + 1)) * (s (p ^ (r + 1)) - γ * s (p ^ r)) -
          s (p ^ r) * (s (p ^ (r + 2)) - γ * s (p ^ (r + 1))) =
          s (p ^ (r + 1)) ^ 2 - s (p ^ r) * s (p ^ (r + 2)) by ring] at hcomb
    have h0 : (p : ℤ_[p]) ^ M ∣ s (p ^ r) - t r := hst r
    have h1 : (p : ℤ_[p]) ^ M ∣ s (p ^ (r + 1)) - t (r + 1) :=
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) (Nat.mul_le_mul_right (k - 1) (r + 1).le_succ))
        (hst (r + 1))
    have h2 : (p : ℤ_[p]) ^ M ∣ s (p ^ (r + 2)) - t (r + 2) :=
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) (Nat.mul_le_mul_right (k - 1) (by omega : r + 1 ≤ r + 3)))
        (hst (r + 2))
    have hdiff_st : (p : ℤ_[p]) ^ M ∣
        (s (p ^ (r + 1)) ^ 2 - s (p ^ r) * s (p ^ (r + 2))) -
          (t (r + 1) ^ 2 - t r * t (r + 2)) := by
      have hcomb := dvd_sub
        (dvd_sub (dvd_mul_of_dvd_right h1 (s (p ^ (r + 1)) + t (r + 1)))
          (dvd_mul_of_dvd_right h0 (s (p ^ (r + 2)))))
        (dvd_mul_of_dvd_right h2 (t r))
      rwa [show (s (p ^ (r + 1)) + t (r + 1)) * (s (p ^ (r + 1)) - t (r + 1)) -
          s (p ^ (r + 2)) * (s (p ^ r) - t r) - t r * (s (p ^ (r + 2)) - t (r + 2)) =
          (s (p ^ (r + 1)) ^ 2 - s (p ^ r) * s (p ^ (r + 2))) -
            (t (r + 1) ^ 2 - t r * t (r + 2)) by ring] at hcomb
    have hhankel_t : (p : ℤ_[p]) ^ M ∣ t (r + 1) ^ 2 - t r * t (r + 2) := by
      simpa using dvd_sub hhankel_s hdiff_st
    have hdet : t (r + 1) ^ 2 - t r * t (r + 2) =
        -(ca * cb * α ^ r * α' ^ r * (α - α') ^ 2) := by
      dsimp only [t]
      rw [pow_succ α r, pow_succ α (r + 1), pow_succ α r,
        pow_succ α' r, pow_succ α' (r + 1), pow_succ α' r]
      ring
    rw [hdet, dvd_neg] at hhankel_t
    have hu_tot : IsUnit (ca * cb * α ^ r * α' ^ r) :=
      ((hca_u.mul hcb_u).mul (hα.pow r)).mul (hα'.pow r)
    exact dvd_trans
      (pow_dvd_pow (p : ℤ_[p]) (Nat.le_mul_of_pos_right (r + 1) (by omega : 0 < k - 1)))
      (hu_tot.dvd_mul_left.mp hhankel_t)
  have hsq_zero : (α - α') ^ 2 = 0 := by
    apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[p]) ((α - α') ^ 2)
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top,
      PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rcases n with _ | r
    · simp
    · exact hdvd_sq r
  exact hne (sub_eq_zero.mp (mul_self_eq_zero.mp (by rwa [sq] at hsq_zero)))

/-- Non-closure of ordinary `IsAtkinSwinnertonSeq` sequences over $\mathbb{Z}_p$ when their unit
roots $\alpha \ne \alpha'$ are distinct. -/
theorem not_exists_ordinary_isAtkinSwinnertonSeq_add_of_ne_padic {p k : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) {α α' : ℤ_[p]} (hα : IsUnit α) (hα' : IsUnit α') (hne : α ≠ α')
    {a b : ℕ → ℤ_[p]} (ha : IsUnitRootSeq p k α a) (hb : IsUnitRootSeq p k α' b)
    (ha1 : IsUnit (a 1)) (hb1 : IsUnit (b 1)) :
    ¬ ∃ (A_p E : ℤ_[p]), IsUnit A_p ∧ IsAtkinSwinnertonSeq p k A_p E (a + b) := by
  rintro ⟨A_p, E, hA_u, hasd⟩
  exact not_exists_isUnitRootSeq_add_of_ne_padic hk hα hα' hne ha hb ha1 hb1
    ⟨padicUnitRoot hk hA_u E, (isAtkinSwinnertonSeq_padic_iff_unitRoot hk hA_u E (a + b)).mp hasd⟩

end TorusAndSubmodules

/-! ### 5. Eisenstein divisor-sum eigenforms, noncongruence perturbations, and sharpness -/

section ExamplesAndSharpness

/-- Divisor-sum coefficient sequence $\sigma_{k-1}(n) = \sum_{d \mid n} d^{k-1}$ in $R$. -/
def sigmaSeq (R : Type*) [CommRing R] (k n : ℕ) : R :=
  (ArithmeticFunction.sigma (k - 1) n : R)

/-- Value of `sigmaSeq` at $0$. -/
@[scoped simp] theorem sigmaSeq_zero (R : Type*) [CommRing R] (k : ℕ) :
    sigmaSeq R k 0 = 0 := by simp [sigmaSeq]

/-- Normalized initial value $\sigma_{k-1}(1) = 1$. -/
@[scoped simp] theorem sigmaSeq_one (R : Type*) [CommRing R] (k : ℕ) :
    sigmaSeq R k 1 = 1 := by simp [sigmaSeq]

/-- Prime-power geometric sum $\sigma_{k-1}(p^r) = \sum_{j=0}^r p^{j(k-1)}$. -/
theorem sigmaSeq_prime_pow (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) (k r : ℕ) :
    sigmaSeq R k (p ^ r) = ∑ j ∈ Finset.range (r + 1), (p : R) ^ (j * (k - 1)) := by
  rw [sigmaSeq, ArithmeticFunction.sigma_apply_prime_pow hp]
  push_cast
  rfl

/-- Coprime prime-power factorization $\sigma_{k-1}(m p^r) = \sigma_{k-1}(m)\,\sigma_{k-1}(p^r)$
when $p \nmid m$. -/
theorem sigmaSeq_mul_prime_pow_of_not_dvd (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    (k : ℕ) {m : ℕ} (hnm : ¬ p ∣ m) (r : ℕ) :
    sigmaSeq R k (m * p ^ r) = sigmaSeq R k m * sigmaSeq R k (p ^ r) := by
  have hcop : Nat.Coprime m (p ^ r) :=
    ((hp.coprime_iff_not_dvd.mpr hnm).symm).pow_right r
  rw [sigmaSeq, sigmaSeq, sigmaSeq,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.cast_mul]

/-- Exact two-term difference $\sigma_{k-1}(m p^r) - \sigma_{k-1}(m p^{r-1}) =
p^{r(k-1)}\,\sigma_{k-1}(m)$ when $p \nmid m$ and $r \ge 1$. -/
theorem sigmaSeq_twoTerm_of_not_dvd (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) (k : ℕ)
    {m r : ℕ} (hnm : ¬ p ∣ m) (hr : 1 ≤ r) :
    sigmaSeq R k (m * p ^ r) - 1 * sigmaSeq R k (m * p ^ (r - 1)) =
      (p : R) ^ (r * (k - 1)) * sigmaSeq R k m := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.add_sub_cancel, one_mul, sigmaSeq_mul_prime_pow_of_not_dvd R hp k hnm (s + 1),
    sigmaSeq_mul_prime_pow_of_not_dvd R hp k hnm s, sigmaSeq_prime_pow R hp k (s + 1),
    sigmaSeq_prime_pow R hp k s, Finset.sum_range_succ]
  ring

/-- `sigmaSeq R k` satisfies `IsUnitRootSeq p k 1` for every prime $p$. -/
theorem isUnitRootSeq_sigmaSeq (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsUnitRootSeq p k (1 : R) (sigmaSeq R k) := by
  rw [isUnitRootSeq_iff_not_dvd hp]
  intro m _ hnm r hr
  rw [sigmaSeq_twoTerm_of_not_dvd R hp k hnm hr]
  exact dvd_mul_right _ _

/-- `sigmaSeq R k` is an exact Hecke eigenform sequence with parameters $(1 + p^{k-1}, 1)$. -/
theorem isHeckeEigenSeq_sigmaSeq (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsHeckeEigenSeq p k (1 + (p : R) ^ (k - 1)) 1 (sigmaSeq R k) := by
  intro m hm r hr
  obtain ⟨m0, t, _, hnm0, rfl⟩ := exists_not_dvd_mul_pow hp hm
  rw [asdThreeTerm_mul_pow _ _ _ hp.pos k m0 t hr]
  by_cases htr2 : 2 ≤ t + r
  · rw [asdThreeTerm_eq_twoTerm_sub_of_two_le (sigmaSeq R k) (α := 1) (β := (p : R) ^ (k - 1))
        rfl (by simp) htr2,
      sigmaSeq_twoTerm_of_not_dvd R hp k hnm0 (by omega : 1 ≤ t + r),
      show m0 * p ^ (t + r - 2) = m0 * p ^ ((t + r - 1) - 1) by
        rw [show t + r - 2 = t + r - 1 - 1 by omega],
      sigmaSeq_twoTerm_of_not_dvd R hp k hnm0 (by omega : 1 ≤ t + r - 1)]
    have hpow : (p : R) ^ (k - 1) * ((p : R) ^ ((t + r - 1) * (k - 1)) * sigmaSeq R k m0) =
        (p : R) ^ ((t + r) * (k - 1)) * sigmaSeq R k m0 := by
      rw [← mul_assoc, ← pow_add, show k - 1 + (t + r - 1) * (k - 1) = (t + r) * (k - 1) by
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le htr2
        rw [hq, show 2 + q - 1 = 1 + q by omega]
        ring]
    rw [hpow, sub_self]
  · have ht0 : t = 0 := by omega
    have hr1 : r = 1 := by omega
    subst ht0 hr1
    rw [zero_add, asdThreeTerm_eq_twoTerm_sub_one (sigmaSeq R k) (α := 1) (β := (p : R) ^ (k - 1))
        rfl hnm0]
    have h1 := sigmaSeq_twoTerm_of_not_dvd R hp k hnm0 (r := 1) le_rfl
    rw [pow_one, Nat.sub_self, pow_zero, mul_one, one_mul, one_mul] at h1
    rw [one_mul, h1, sub_self]

/-- `sigmaSeq R k` satisfies `IsAtkinSwinnertonSeq p k (1 + p^{k-1}) 1`. -/
theorem isAtkinSwinnertonSeq_sigmaSeq (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsAtkinSwinnertonSeq p k (1 + (p : R) ^ (k - 1)) 1 (sigmaSeq R k) :=
  (isHeckeEigenSeq_sigmaSeq R hp k).isAtkinSwinnertonSeq

/-- Second producer for `IsHeckeEigenSeq`: `eulerLucasPrimeSeq` for general $(a_p, \varepsilon)$. -/
theorem isHeckeEigenSeq_eulerLucasPrimeSeq (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    (k : ℕ) (a_p ε : R) :
    IsHeckeEigenSeq p k a_p ε (eulerLucasPrimeSeq p a_p (ε * (p : R) ^ (k - 1))) :=
  fun _ hm _ hr ↦ hondaThreeTerm_eulerLucasPrimeSeq_eq_zero hp a_p _ hm hr

/-- Untruncated noncongruence-style perturbation $\tilde{a}(n) = \sigma_{k-1}(n) + p^{k-1}$ on
positive powers $n = p^r$ ($r \ge 1$) and $\sigma_{k-1}(n)$ otherwise. -/
noncomputable def perturbedSigmaSeq (p k n : ℕ) : ℤ :=
  sigmaSeq ℤ k n + if 2 ≤ n ∧ p ^ multiplicity p n = n then (p : ℤ) ^ (k - 1) else 0

private lemma perturbedSigmaSeq_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    perturbedSigmaSeq p k (p ^ r) = sigmaSeq ℤ k (p ^ r) + (p : ℤ) ^ (k - 1) := by
  have hval : multiplicity p (p ^ r) = r := by
    simpa using multiplicity_mul_pow_of_not_dvd hp hp.not_dvd_one (k := r)
  have hge2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega : r ≠ 0) p)
  simp [perturbedSigmaSeq, hval, hge2]

private lemma perturbedSigmaSeq_one (p k : ℕ) :
    perturbedSigmaSeq p k 1 = 1 := by
  simp [perturbedSigmaSeq]

private lemma perturbedSigmaSeq_mul_pow_of_two_le {p : ℕ} (hp : p.Prime) (k : ℕ) {m : ℕ}
    (hm2 : 2 ≤ m) (hnm : ¬ p ∣ m) (r : ℕ) :
    perturbedSigmaSeq p k (m * p ^ r) = sigmaSeq ℤ k (m * p ^ r) := by
  have hval := multiplicity_mul_pow_of_not_dvd hp hnm (k := r)
  have hne : p ^ r ≠ m * p ^ r := by
    intro heq
    have hm1 : 1 = m := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r) (by simpa using heq)
    omega
  simp [perturbedSigmaSeq, hval, hne]

/-- `perturbedSigmaSeq p k` satisfies the full untruncated `IsUnitRootSeq p k 1` congruence. -/
theorem isUnitRootSeq_perturbedSigmaSeq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsUnitRootSeq p k (1 : ℤ) (perturbedSigmaSeq p k) := by
  rw [isUnitRootSeq_iff_not_dvd hp]
  intro m hm hnm r hr
  by_cases hm2 : 2 ≤ m
  · rw [perturbedSigmaSeq_mul_pow_of_two_le hp k hm2 hnm r,
      perturbedSigmaSeq_mul_pow_of_two_le hp k hm2 hnm (r - 1)]
    exact isUnitRootSeq_sigmaSeq ℤ hp k m hm r hr
  · obtain rfl : m = 1 := by omega
    simp only [one_mul]
    by_cases hr2 : 2 ≤ r
    · rw [perturbedSigmaSeq_prime_pow hp k hr,
        perturbedSigmaSeq_prime_pow hp k (by omega : 1 ≤ r - 1), add_sub_add_right_eq_sub]
      simpa [one_mul] using isUnitRootSeq_sigmaSeq ℤ hp k 1 le_rfl r hr
    · obtain rfl : r = 1 := by omega
      have hp1 : perturbedSigmaSeq p k p = sigmaSeq ℤ k p + (p : ℤ) ^ (k - 1) := by
        simpa using perturbedSigmaSeq_prime_pow hp k (r := 1) le_rfl
      rw [pow_one, Nat.sub_self, pow_zero, one_mul, hp1, perturbedSigmaSeq_one]
      have h1 := sigmaSeq_twoTerm_of_not_dvd ℤ hp k hp.not_dvd_one (r := 1) le_rfl
      simp only [one_mul, pow_one, Nat.sub_self, pow_zero, sigmaSeq_one, mul_one] at h1
      exact ⟨2, by linear_combination h1⟩

/-- `perturbedSigmaSeq p k` satisfies the full untruncated `IsAtkinSwinnertonSeq` congruence. -/
theorem isAtkinSwinnertonSeq_perturbedSigmaSeq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsAtkinSwinnertonSeq p k (1 + (p : ℤ) ^ (k - 1)) 1 (perturbedSigmaSeq p k) :=
  (isAtkinSwinnertonSeq_iff_isUnitRootSeq hp (α := 1) (β := (p : ℤ) ^ (k - 1)) rfl (by simp)
    dvd_rfl _).mpr (isUnitRootSeq_perturbedSigmaSeq hp k)

/-- `perturbedSigmaSeq p k` violates the exact Hecke eigenform recurrence `IsHeckeEigenSeq`. -/
theorem not_isHeckeEigenSeq_perturbedSigmaSeq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬ IsHeckeEigenSeq p k (1 + (p : ℤ) ^ (k - 1)) 1 (perturbedSigmaSeq p k) := by
  intro hhecke
  have h11 := hhecke 1 le_rfl 1 le_rfl
  have hp1 : perturbedSigmaSeq p k p = sigmaSeq ℤ k p + (p : ℤ) ^ (k - 1) := by
    simpa using perturbedSigmaSeq_prime_pow hp k (r := 1) le_rfl
  rw [asdThreeTerm_def, pow_one, Nat.sub_self, pow_zero, one_mul, one_mul,
    heckePrev_one_of_not_dvd _ hp.not_dvd_one, mul_zero, add_zero,
    hp1, perturbedSigmaSeq_one] at h11
  have hsig := sigmaSeq_twoTerm_of_not_dvd ℤ hp k hp.not_dvd_one (r := 1) le_rfl
  simp only [one_mul, pow_one, Nat.sub_self, pow_zero, sigmaSeq_one, mul_one] at hsig
  have hpow0 : (p : ℤ) ^ (k - 1) = 0 := by linear_combination h11 - hsig
  exact pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr hp.ne_zero) hpow0

/-- For every odd prime $p$, `perturbedSigmaSeq p k` fails multiplicativity at $(2, p)$. -/
theorem not_multiplicative_perturbedSigmaSeq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    perturbedSigmaSeq p k (2 * p) ≠ perturbedSigmaSeq p k 2 * perturbedSigmaSeq p k p := by
  have hnd2 : ¬ p ∣ 2 := fun hdvd ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  have h2p : perturbedSigmaSeq p k (2 * p) = sigmaSeq ℤ k (2 * p) := by
    simpa using perturbedSigmaSeq_mul_pow_of_two_le hp k le_rfl hnd2 1
  have h2 : perturbedSigmaSeq p k 2 = sigmaSeq ℤ k 2 := by
    simpa using perturbedSigmaSeq_mul_pow_of_two_le hp k le_rfl hnd2 0
  have hp1 : perturbedSigmaSeq p k p = sigmaSeq ℤ k p + (p : ℤ) ^ (k - 1) := by
    simpa using perturbedSigmaSeq_prime_pow hp k (r := 1) le_rfl
  have hmult : sigmaSeq ℤ k (2 * p) = sigmaSeq ℤ k 2 * sigmaSeq ℤ k p := by
    simpa using sigmaSeq_mul_prime_pow_of_not_dvd ℤ hp k hnd2 1
  rw [h2p, h2, hp1, hmult]
  intro heq
  have hprod0 : sigmaSeq ℤ k 2 * (p : ℤ) ^ (k - 1) = 0 := by linear_combination -heq
  have hs2_pos : (0 : ℤ) < sigmaSeq ℤ k 2 := by
    rw [sigmaSeq]
    exact_mod_cast ArithmeticFunction.sigma_pos (k - 1) 2 (by decide)
  exact mul_ne_zero (ne_of_gt hs2_pos) (pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr hp.ne_zero))
    hprod0

/-- Single-index perturbation $\sigma_{k-1}(n) + p^{k-1}\delta_{n,p}$, separating depth $R_0 = 1$
from depth $R_0 = 2$ in `IsAtkinSwinnertonUpTo`. -/
def singlePerturbedSigmaSeq (p k n : ℕ) : ℤ :=
  sigmaSeq ℤ k n + if n = p then (p : ℤ) ^ (k - 1) else 0

/-- `singlePerturbedSigmaSeq p k` satisfies `IsAtkinSwinnertonUpTo` at depth $R_0 = 1$. -/
theorem isAtkinSwinnertonUpTo_one_singlePerturbedSigmaSeq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    IsAtkinSwinnertonUpTo p k 1 (1 + (p : ℤ) ^ (k - 1)) 1 (singlePerturbedSigmaSeq p k) := by
  intro m hm r hr1 hr_le
  obtain rfl : r = 1 := by omega
  let δ : ℕ → ℤ := fun n ↦ if n = p then (p : ℤ) ^ (k - 1) else 0
  have hδ : ∀ n : ℕ, (p : ℤ) ^ (k - 1) ∣ δ n := fun n ↦ by
    dsimp only [δ]
    split_ifs
    · exact dvd_rfl
    · exact dvd_zero _
  have heq_fn : singlePerturbedSigmaSeq p k = sigmaSeq ℤ k + δ := by
    ext n
    rfl
  rw [heq_fn, asdThreeTerm_add, isHeckeEigenSeq_sigmaSeq ℤ hp k m hm 1 le_rfl, zero_add,
    one_mul, asdThreeTerm_def, one_mul]
  exact dvd_add (dvd_sub (hδ _) (dvd_mul_of_dvd_right (hδ _) _)) (dvd_mul_right _ _)

/-- For $k \ge 2$, `singlePerturbedSigmaSeq p k` fails `IsAtkinSwinnertonUpTo` at $R_0 = 2$. -/
theorem not_isAtkinSwinnertonUpTo_two_singlePerturbedSigmaSeq {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk : 2 ≤ k) :
    ¬ IsAtkinSwinnertonUpTo p k 2 (1 + (p : ℤ) ^ (k - 1)) 1 (singlePerturbedSigmaSeq p k) := by
  intro h2
  have hdvd := h2 1 le_rfl 2 (by decide) le_rfl
  let δ : ℕ → ℤ := fun n ↦ if n = p then (p : ℤ) ^ (k - 1) else 0
  have heq_fn : singlePerturbedSigmaSeq p k = sigmaSeq ℤ k + δ := by
    ext n
    rfl
  have hp2_ne : p ^ 2 ≠ p := ne_of_gt (by nlinarith [hp.two_le])
  rw [heq_fn, asdThreeTerm_add, isHeckeEigenSeq_sigmaSeq ℤ hp k 1 le_rfl 2 (by decide), zero_add,
    asdThreeTerm_def, heckePrev_of_two_le _ p 1 le_rfl, one_mul, one_mul, one_mul,
    show 2 - 1 = 1 by decide, Nat.sub_self, pow_one, pow_zero] at hdvd
  simp only [δ, one_mul, hp2_ne, hp.ne_one.symm, ↓reduceIte, mul_zero, add_zero, zero_sub] at hdvd
  rw [dvd_neg, show 2 * (k - 1) = (k - 1) + (k - 1) by ring, pow_add] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have h1 : 1 + (p : ℤ) ^ (k - 1) = (p : ℤ) ^ (k - 1) * q :=
    mul_right_cancel₀ (pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr hp.ne_zero))
      (by linear_combination hq)
  have hp_one : (p : ℤ) ∣ 1 :=
    dvd_trans (dvd_pow_self (p : ℤ) (by omega : k - 1 ≠ 0))
      ⟨q - 1, by linear_combination h1⟩
  exact hp.not_dvd_one (Int.ofNat_dvd.mp hp_one)

/-- **Sharpness of the two-term modulus $p^{r(k-1)}$**: $\sigma_{k-1}(p^r) - \sigma_{k-1}(p^{r-1})$
is not divisible by $p^{r(k-1)+1}$ in $\mathbb{Z}$. -/
theorem not_succ_pow_dvd_sigmaSeq_twoTerm {p : ℕ} (hp : p.Prime) (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ¬ (p : ℤ) ^ (r * (k - 1) + 1) ∣ sigmaSeq ℤ k (p ^ r) - 1 * sigmaSeq ℤ k (p ^ (r - 1)) := by
  have h := sigmaSeq_twoTerm_of_not_dvd ℤ hp k hp.not_dvd_one (r := r) hr
  simp only [one_mul, sigmaSeq_one, mul_one] at h ⊢
  rw [h, pow_succ]
  rintro ⟨q, hq⟩
  have h1 : (1 : ℤ) = (p : ℤ) * q :=
    mul_left_cancel₀ (pow_ne_zero (r * (k - 1)) (Nat.cast_ne_zero.mpr hp.ne_zero))
      (by linear_combination hq)
  exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨q, h1⟩)

/-- **Sharpness of the three-term modulus $p^{r(k-1)}$**: at $(m, r) = (1, 2)$, `asdThreeTerm` on
`perturbedSigmaSeq` equals $-p^{2(k-1)}$ and is not divisible by $p^{2(k-1)+1}$. -/
theorem not_succ_pow_dvd_perturbedSigmaSeq_asdThreeTerm_two {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬ (p : ℤ) ^ (2 * (k - 1) + 1) ∣
      asdThreeTerm (perturbedSigmaSeq p k) (1 + (p : ℤ) ^ (k - 1)) 1 p k 1 2 := by
  have ht := asdThreeTerm_eq_twoTerm_sub_of_two_le (perturbedSigmaSeq p k)
    (a_p := 1 + (p : ℤ) ^ (k - 1)) (ε := 1) (α := 1) (β := (p : ℤ) ^ (k - 1)) (p := p) (k := k)
    (m := 1) (r := 2) rfl (by simp) le_rfl
  have hp1 : perturbedSigmaSeq p k p = sigmaSeq ℤ k p + (p : ℤ) ^ (k - 1) := by
    simpa using perturbedSigmaSeq_prime_pow hp k (r := 1) le_rfl
  simp only [one_mul, show 2 - 1 = 1 by decide, Nat.sub_self, pow_one, pow_zero] at ht
  rw [perturbedSigmaSeq_prime_pow hp k (by decide : 1 ≤ 2), hp1, perturbedSigmaSeq_one] at ht
  have hs2 := sigmaSeq_twoTerm_of_not_dvd ℤ hp k hp.not_dvd_one (r := 2) (by decide)
  have hs1 := sigmaSeq_twoTerm_of_not_dvd ℤ hp k hp.not_dvd_one (r := 1) le_rfl
  simp only [one_mul, sigmaSeq_one, mul_one, show 2 - 1 = 1 by decide, pow_one,
    Nat.sub_self, pow_zero] at hs2 hs1
  have hval : asdThreeTerm (perturbedSigmaSeq p k) (1 + (p : ℤ) ^ (k - 1)) 1 p k 1 2 =
      -(p : ℤ) ^ (2 * (k - 1)) := by
    rw [show 2 * (k - 1) = (k - 1) + (k - 1) by ring, pow_add] at hs2 ⊢
    linear_combination ht + hs2 - (p : ℤ) ^ (k - 1) * hs1
  rw [hval, dvd_neg, pow_succ]
  rintro ⟨q, hq⟩
  have h1 : (1 : ℤ) = (p : ℤ) * q :=
    mul_left_cancel₀ (pow_ne_zero (2 * (k - 1)) (Nat.cast_ne_zero.mpr hp.ne_zero))
      (by linear_combination hq)
  exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨q, h1⟩)

/-- **Necessity of ordinarity for two-term descent**: if $p \mid a_p$ in $\mathbb{Z}_p$, $k \ge 2$,
and $a$ satisfies `IsAtkinSwinnertonSeq p k a_p ε a` with $a(1) \in \mathbb{Z}_p^\times$, then NO
unit $\alpha \in \mathbb{Z}_p^\times$ satisfies $p^{k-1} \mid (a(p) - \alpha a(1))$. -/
theorem not_exists_unit_twoTerm_of_dvd_trace_padic {p k : ℕ} [hp : Fact p.Prime] (hk : 2 ≤ k)
    {a_p ε : ℤ_[p]} (h_nonord : (p : ℤ_[p]) ∣ a_p) {a : ℕ → ℤ_[p]}
    (hasd : IsAtkinSwinnertonSeq p k a_p ε a) (ha1 : IsUnit (a 1)) :
    ¬ ∃ α : ℤ_[p], IsUnit α ∧ (p : ℤ_[p]) ^ (k - 1) ∣ a p - α * a 1 := by
  rintro ⟨α, hα, h2⟩
  have h1 := hasd 1 le_rfl 1 le_rfl
  rw [asdThreeTerm_def, one_mul, one_mul, pow_one, pow_zero,
    heckePrev_one_of_not_dvd a hp.out.not_dvd_one, mul_zero, add_zero, one_mul] at h1
  have hp_sub1 := dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega : k - 1 ≠ 0)) h1
  have hp_sub2 := dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega : k - 1 ≠ 0)) h2
  have hp_ap : (p : ℤ_[p]) ∣ a p := by
    simpa using dvd_add hp_sub1 (dvd_mul_of_dvd_left h_nonord (a 1))
  have hp_prod : (p : ℤ_[p]) ∣ α * a 1 := by simpa using dvd_sub hp_ap hp_sub2
  exact (isUnit_padicInt_iff_not_dvd (α * a 1)).mp (hα.mul ha1) hp_prod

end ExamplesAndSharpness

end ModularForm.AtkinSwinnerton
