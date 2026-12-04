module

public import PaperLib.NumberTheory.Sieve.Basic

/-!
# Divisibility Counts and the Turán--Kubilius Inequality in Arithmetic Progressions

This module establishes divisibility residue characterizations and cardinality bounds along coprime
arithmetic progressions $Q n + a$ for $n \in [1, M]$, and proves the second-moment ($L^2$
variance), first-moment ($L^1$ concentration), and Chebyshev exceptional-set forms of the
Turán--Kubilius inequality for additive prime sums on arithmetic progressions:

- **Progression divisibility residues and finite sets**: `Nat.divisibilityResidue`,
  `Nat.residueFinset`, and `Nat.progressionDivisibleFinset`, with unique residue characterization
  `Nat.existsUnique_divisibilityResidue` and integer/real discrepancy bounds
  `Nat.div_le_card_progressionDivisibleFinset`,
  `Nat.card_progressionDivisibleFinset_le_div_add_one_nat`, and
  `Nat.abs_card_progressionDivisibleFinset_sub_div_le_one`.
- **Additive progression prime sums and Turán--Kubilius concentration**:
  `Nat.progressionAdditiveSum`, `Nat.progressionPrimeMean`, and
  `Nat.centeredDivisibilityIndicator`, culminating in the second-moment inequality
  `Nat.sum_norm_progressionAdditiveSum_sub_sq_le`, the $L^1$ bound
  `Nat.sum_norm_progressionAdditiveSum_sub_le`, and the `Nat.exceptionalSet` concentration bound
  `Nat.mul_card_exceptionalSet_norm_progressionAdditiveSum_sub_le`.

## Main declarations

- `Nat.divisibilityResidue`, `Nat.residueFinset`, `Nat.progressionDivisibleFinset`
- `Nat.existsUnique_divisibilityResidue`, `Nat.div_le_card_progressionDivisibleFinset`,
  `Nat.card_progressionDivisibleFinset_le_div_add_one_nat`,
  `Nat.abs_card_progressionDivisibleFinset_sub_div_le_one`
- `Nat.progressionAdditiveSum`, `Nat.progressionPrimeMean`, `Nat.centeredDivisibilityIndicator`
- `Nat.sum_norm_progressionAdditiveSum_sub_sq_le`, `Nat.sum_norm_progressionAdditiveSum_sub_le`,
  `Nat.mul_card_exceptionalSet_norm_progressionAdditiveSum_sub_le`
-/

@[expose] public section

namespace Nat

/-! ### Divisibility Residue and Progression Divisible Finsets -/

/-- Canonical residue representative
$r_0(d, Q, a) := \mathrm{toNat}((-\mathrm{gcdB}(d, Q) \cdot a) \bmod d) \in \{0, \dots, d - 1\}$
solving $Q n + a \equiv 0 \pmod d$ when $d > 0$ and $\gcd(d, Q) = 1$. -/
def divisibilityResidue (d Q a : ℕ) : ℕ :=
  ((-Nat.gcdB d Q * (a : ℤ)) % (d : ℤ)).toNat

/-- Definitional unfolding of `Nat.divisibilityResidue`. -/
lemma divisibilityResidue_def (d Q a : ℕ) :
    divisibilityResidue d Q a = ((-Nat.gcdB d Q * (a : ℤ)) % (d : ℤ)).toNat := rfl

/-- At $a = 0$, `Nat.divisibilityResidue` vanishes. -/
@[simp, grind =]
lemma divisibilityResidue_zero_right (d Q : ℕ) : divisibilityResidue d Q 0 = 0 := by
  simp [divisibilityResidue_def]

/-- For $d > 0$, `Nat.divisibilityResidue d Q a` is strictly less than $d$. -/
lemma divisibilityResidue_lt {d : ℕ} (hd : 0 < d) (Q a : ℕ) :
    divisibilityResidue d Q a < d := by
  rw [divisibilityResidue_def]
  have hdZ : (0 : ℤ) < d := Nat.cast_pos.mpr hd
  exact (Int.toNat_lt (Int.emod_nonneg _ hdZ.ne')).mpr (Int.emod_lt_of_pos _ hdZ)

/-- When $d > 0$ and $\gcd(d, Q) = 1$, $d$ divides $Q \cdot r_0(d, Q, a) + a$. -/
lemma dvd_mul_divisibilityResidue_add {d Q : ℕ} (hd : 0 < d) (hcop : Nat.Coprime d Q) (a : ℕ) :
    d ∣ Q * divisibilityResidue d Q a + a := by
  have hdZ : (0 : ℤ) < d := Nat.cast_pos.mpr hd
  have hcoe : (divisibilityResidue d Q a : ℤ) = (-Nat.gcdB d Q * (a : ℤ)) % (d : ℤ) := by
    rw [divisibilityResidue_def]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hdZ.ne')
  rw [← Int.natCast_dvd_natCast]; push_cast; rw [hcoe]
  have hbezout : 1 - (Q : ℤ) * Nat.gcdB d Q = (d : ℤ) * Nat.gcdA d Q := by
    have h := Nat.gcd_eq_gcd_ab d Q; rw [hcop.gcd_eq_one, Nat.cast_one] at h; linarith
  set z : ℤ := -Nat.gcdB d Q * (a : ℤ)
  refine ⟨Nat.gcdA d Q * (a : ℤ) - (Q : ℤ) * (z / (d : ℤ)), ?_⟩
  rw [Int.emod_def z (d : ℤ)]
  calc (Q : ℤ) * (z - (d : ℤ) * (z / (d : ℤ))) + (a : ℤ)
      = (a : ℤ) * (1 - (Q : ℤ) * Nat.gcdB d Q) - (d : ℤ) * (Q : ℤ) * (z / (d : ℤ)) := by
        dsimp [z]; ring
    _ = (d : ℤ) * (Nat.gcdA d Q * (a : ℤ) - (Q : ℤ) * (z / (d : ℤ))) := by rw [hbezout]; ring

/-- When $d > 0$ and $\gcd(d, Q) = 1$, $d \mid (Q n + a)$ iff
$n \equiv r_0(d, Q, a) \pmod d$. -/
lemma dvd_mul_add_iff_modEq {d Q : ℕ} (hd : 0 < d) (hcop : Nat.Coprime d Q) (a n : ℕ) :
    d ∣ Q * n + a ↔ n ≡ divisibilityResidue d Q a [MOD d] := by
  set r₀ := divisibilityResidue d Q a
  obtain ⟨k₀, hk₀⟩ := dvd_mul_divisibilityResidue_add hd hcop a
  have hk₀Z : (Q : ℤ) * (r₀ : ℤ) + (a : ℤ) = (d : ℤ) * (k₀ : ℤ) := by exact_mod_cast hk₀
  have hbezout : (d : ℤ) * Nat.gcdA d Q + (Q : ℤ) * Nat.gcdB d Q = 1 := by
    have h := Nat.gcd_eq_gcd_ab d Q; rw [hcop.gcd_eq_one, Nat.cast_one] at h; linarith
  rw [← Int.natCast_modEq_iff, Int.modEq_comm, Int.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
  push_cast
  refine ⟨fun ⟨k, hk⟩ ↦
    ⟨Nat.gcdA d Q * ((n : ℤ) - (r₀ : ℤ)) + Nat.gcdB d Q * ((k : ℤ) - (k₀ : ℤ)), ?_⟩,
    fun ⟨m, hm⟩ ↦ ⟨(Q : ℤ) * m + (k₀ : ℤ), ?_⟩⟩
  · calc (n : ℤ) - (r₀ : ℤ)
        = ((d : ℤ) * Nat.gcdA d Q + (Q : ℤ) * Nat.gcdB d Q) * ((n : ℤ) - (r₀ : ℤ)) := by
          rw [hbezout, one_mul]
      _ = (d : ℤ) * Nat.gcdA d Q * ((n : ℤ) - (r₀ : ℤ)) +
            Nat.gcdB d Q * (((Q : ℤ) * (n : ℤ) + (a : ℤ)) - ((Q : ℤ) * (r₀ : ℤ) + (a : ℤ))) := by
          ring
      _ = (d : ℤ) * (Nat.gcdA d Q * ((n : ℤ) - (r₀ : ℤ)) +
            Nat.gcdB d Q * ((k : ℤ) - (k₀ : ℤ))) := by rw [hk, hk₀Z]; ring
  · calc (Q : ℤ) * (n : ℤ) + (a : ℤ)
        = (Q : ℤ) * ((n : ℤ) - (r₀ : ℤ)) + ((Q : ℤ) * (r₀ : ℤ) + (a : ℤ)) := by ring
      _ = (d : ℤ) * ((Q : ℤ) * m + (k₀ : ℤ)) := by rw [hm, hk₀Z]; ring

/-- When $d > 0$ and $\gcd(d, Q) = 1$, $d \mid (Q n + a)$ iff
$n \bmod d = r_0(d, Q, a)$. -/
lemma dvd_mul_add_iff_mod_eq {d Q : ℕ} (hd : 0 < d) (hcop : Nat.Coprime d Q) (a n : ℕ) :
    d ∣ Q * n + a ↔ n % d = divisibilityResidue d Q a := by
  rw [dvd_mul_add_iff_modEq hd hcop a n, Nat.ModEq,
    Nat.mod_eq_of_lt (divisibilityResidue_lt hd Q a)]

/-- For $d > 0$ and $\gcd(d, Q) = 1$, there exists a unique residue $r_0 < d$ such that
$d \mid (Q n + a) \iff n \equiv r_0 \pmod d$ for all $n \in \mathbb{N}$. -/
theorem existsUnique_divisibilityResidue {d Q : ℕ} (hd : 0 < d) (hcop : Nat.Coprime d Q) (a : ℕ) :
    ∃! r₀ : ℕ, r₀ < d ∧ ∀ n : ℕ, d ∣ Q * n + a ↔ n ≡ r₀ [MOD d] := by
  refine ⟨divisibilityResidue d Q a,
    ⟨divisibilityResidue_lt hd Q a, dvd_mul_add_iff_modEq hd hcop a⟩, ?_⟩
  rintro r ⟨hr_lt, hr_iff⟩
  have h1 := (hr_iff (divisibilityResidue d Q a)).mp (dvd_mul_divisibilityResidue_add hd hcop a)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (divisibilityResidue_lt hd Q a), Nat.mod_eq_of_lt hr_lt] at h1
  exact h1.symm

/-- Finite set $R(M, d, r) := \{n \in [1, M] : n \bmod d = r\}$. -/
def residueFinset (M d r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun n ↦ n % d = r)

/-- Definitional unfolding of `Nat.residueFinset`. -/
lemma residueFinset_def (M d r : ℕ) :
    residueFinset M d r = (Finset.Icc 1 M).filter (fun n ↦ n % d = r) := rfl

/-- At $M = 0$, `Nat.residueFinset` is empty. -/
@[simp, grind =]
lemma residueFinset_zero_left (d r : ℕ) : residueFinset 0 d r = ∅ := by simp [residueFinset_def]

/-- Membership characterization for `Nat.residueFinset`. -/
@[simp, grind =]
lemma mem_residueFinset_iff {M d r n : ℕ} :
    n ∈ residueFinset M d r ↔ (1 ≤ n ∧ n ≤ M) ∧ n % d = r := by simp [residueFinset_def]

/-- Finite progression divisibility set $S(M, Q, a, d) := \{n \in [1, M] : d \mid (Q n + a)\}$. -/
def progressionDivisibleFinset (M Q a d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun n ↦ d ∣ Q * n + a)

/-- Definitional unfolding of `Nat.progressionDivisibleFinset`. -/
lemma progressionDivisibleFinset_def (M Q a d : ℕ) :
    progressionDivisibleFinset M Q a d = (Finset.Icc 1 M).filter (fun n ↦ d ∣ Q * n + a) := rfl

/-- At $M = 0$, `Nat.progressionDivisibleFinset` is empty. -/
@[simp, grind =]
lemma progressionDivisibleFinset_zero_left (Q a d : ℕ) :
    progressionDivisibleFinset 0 Q a d = ∅ := by simp [progressionDivisibleFinset_def]

/-- Membership characterization for `Nat.progressionDivisibleFinset`. -/
@[simp, grind =]
lemma mem_progressionDivisibleFinset_iff {M Q a d n : ℕ} :
    n ∈ progressionDivisibleFinset M Q a d ↔ (1 ≤ n ∧ n ≤ M) ∧ d ∣ Q * n + a := by
  simp [progressionDivisibleFinset_def]

/-- Identification $S(M, Q, a, d) = R(M, d, r_0(d, Q, a))$ when $d > 0$ and $\gcd(d, Q) = 1$. -/
lemma progressionDivisibleFinset_eq_residueFinset (M a : ℕ) {Q d : ℕ} (hd : 0 < d)
    (hcop : Nat.Coprime d Q) :
    progressionDivisibleFinset M Q a d = residueFinset M d (divisibilityResidue d Q a) := by
  ext n; simp [dvd_mul_add_iff_mod_eq hd hcop a n]

/-- Lower bound $\lfloor M / d \rfloor \le \# S(M, Q, a, d)$ when $d > 0$ and $\gcd(d, Q) = 1$. -/
theorem div_le_card_progressionDivisibleFinset (M a : ℕ) {Q d : ℕ} (hd : 0 < d)
    (hcop : Nat.Coprime d Q) :
    M / d ≤ (progressionDivisibleFinset M Q a d).card := by
  rw [progressionDivisibleFinset_eq_residueFinset M a hd hcop]
  set r := divisibilityResidue d Q a
  have hr : r < d := divisibilityResidue_lt hd Q a
  let g : ℕ → ℕ := fun k ↦ if r = 0 then d * (k + 1) else d * k + r
  have hinj : Set.InjOn g (Finset.range (M / d)) := by
    intro k₁ _ k₂ _ hk; dsimp [g] at hk; split_ifs at hk with hr0
    · exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_left hd hk)
    · exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel hk)
  have hmaps : Set.MapsTo g (Finset.range (M / d)) (residueFinset M d r) := by
    intro k hk
    simp only [Finset.mem_coe, Finset.mem_range] at hk
    simp only [Finset.mem_coe, mem_residueFinset_iff]
    have hk_le : d * (k + 1) ≤ M :=
      (Nat.mul_le_mul_left d (Nat.succ_le_of_lt hk)).trans (Nat.mul_div_le M d)
    have hk_le' : d * k + d ≤ M := by simpa [Nat.mul_add] using hk_le
    dsimp [g]; split_ifs with hr0
    · exact ⟨⟨hd.trans_le (Nat.le_mul_of_pos_right d (Nat.succ_pos k)), hk_le⟩,
        by rw [hr0, Nat.mul_mod_right]⟩
    · exact ⟨⟨by omega, by omega⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  simpa using Finset.card_le_card_of_injOn g hmaps hinj

/-- Upper bound $\# S(M, Q, a, d) \le \lfloor M / d \rfloor + 1$ when $d > 0$ and
$\gcd(d, Q) = 1$. -/
theorem card_progressionDivisibleFinset_le_div_add_one_nat (M a : ℕ) {Q d : ℕ} (hd : 0 < d)
    (hcop : Nat.Coprime d Q) :
    (progressionDivisibleFinset M Q a d).card ≤ M / d + 1 := by
  rw [progressionDivisibleFinset_eq_residueFinset M a hd hcop]
  set r := divisibilityResidue d Q a
  have hinj : Set.InjOn (fun n ↦ n / d) (residueFinset M d r) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    simp only [Finset.mem_coe, mem_residueFinset_iff] at hn₁ hn₂
    dsimp only at hdiv
    calc n₁ = d * (n₁ / d) + n₁ % d := (Nat.div_add_mod n₁ d).symm
      _ = d * (n₂ / d) + n₂ % d := by rw [hdiv, hn₁.2, hn₂.2]
      _ = n₂ := Nat.div_add_mod n₂ d
  have hmaps : Set.MapsTo (fun n ↦ n / d) (residueFinset M d r) (Finset.range (M / d + 1)) := by
    intro n hn
    simp only [Finset.mem_coe, mem_residueFinset_iff] at hn
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
  simpa using Finset.card_le_card_of_injOn (fun n ↦ n / d) hmaps hinj

/-- Real discrepancy bound $\bigl|\# S(M, Q, a, d) - M / d\bigr| \le 1$ when $d > 0$ and
$\gcd(d, Q) = 1$. -/
theorem abs_card_progressionDivisibleFinset_sub_div_le_one (M a : ℕ) {Q d : ℕ} (hd : 0 < d)
    (hcop : Nat.Coprime d Q) :
    |((progressionDivisibleFinset M Q a d).card : ℝ) - (M : ℝ) / (d : ℝ)| ≤ 1 := by
  have hcard_lo : ((M / d : ℕ) : ℝ) ≤ (progressionDivisibleFinset M Q a d).card := by
    exact_mod_cast div_le_card_progressionDivisibleFinset M a hd hcop
  have hcard_hi : ((progressionDivisibleFinset M Q a d).card : ℝ) ≤ ((M / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_progressionDivisibleFinset_le_div_add_one_nat M a hd hcop
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdiv_lo : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self M d
  have hdiv_hi : (M : ℝ) / (d : ℝ) ≤ ((M / d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hdR]
    have hlt : M < (M / d + 1) * d := by
      calc M = d * (M / d) + M % d := (Nat.div_add_mod M d).symm
        _ < d * (M / d) + d := Nat.add_lt_add_left (Nat.mod_lt M hd) _
        _ = (M / d + 1) * d := by ring
    exact_mod_cast hlt.le
  rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

/-- Real cardinality bound $\# S(M, Q, a, d) \le M / d + 1$ when $d > 0$ and $\gcd(d, Q) = 1$. -/
theorem card_progressionDivisibleFinset_le_div_add_one (M a : ℕ) {Q d : ℕ} (hd : 0 < d)
    (hcop : Nat.Coprime d Q) :
    ((progressionDivisibleFinset M Q a d).card : ℝ) ≤ (M : ℝ) / (d : ℝ) + 1 := by
  linarith [(abs_sub_le_iff.mp (abs_card_progressionDivisibleFinset_sub_div_le_one M a hd hcop)).1]

/-! ### Additive Progression Sums and Turán--Kubilius Inequalities -/

/-- Additive progression prime sum $A_P(n) := \sum_{p \in P,\, p \mid (Q n + a)} c(p)$. -/
noncomputable def progressionAdditiveSum (P : Finset ℕ) (Q a : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P with p ∣ Q * n + a, c p

/-- Definitional unfolding of `Nat.progressionAdditiveSum`. -/
lemma progressionAdditiveSum_def (P : Finset ℕ) (Q a : ℕ) (c : ℕ → ℂ) (n : ℕ) :
    progressionAdditiveSum P Q a c n = ∑ p ∈ P with p ∣ Q * n + a, c p := rfl

/-- Over the empty prime set, `Nat.progressionAdditiveSum` vanishes. -/
@[simp, grind =]
lemma progressionAdditiveSum_empty (Q a : ℕ) (c : ℕ → ℂ) (n : ℕ) :
    progressionAdditiveSum ∅ Q a c n = 0 := by simp [progressionAdditiveSum_def]

/-- At the zero weight, `Nat.progressionAdditiveSum` vanishes. -/
@[simp, grind =]
lemma progressionAdditiveSum_zero (P : Finset ℕ) (Q a n : ℕ) :
    progressionAdditiveSum P Q a 0 n = 0 := by simp [progressionAdditiveSum_def]

/-- Model prime mean $\mu_P := \sum_{p \in P} c(p) / p \in \mathbb{C}$. -/
noncomputable def progressionPrimeMean (P : Finset ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ p ∈ P, c p / (p : ℂ)

/-- Definitional unfolding of `Nat.progressionPrimeMean`. -/
lemma progressionPrimeMean_def (P : Finset ℕ) (c : ℕ → ℂ) :
    progressionPrimeMean P c = ∑ p ∈ P, c p / (p : ℂ) := rfl

/-- Over the empty prime set, `Nat.progressionPrimeMean` vanishes. -/
@[simp, grind =]
lemma progressionPrimeMean_empty (c : ℕ → ℂ) : progressionPrimeMean ∅ c = 0 := by
  simp [progressionPrimeMean_def]

/-- At the zero weight, `Nat.progressionPrimeMean` vanishes. -/
@[simp, grind =]
lemma progressionPrimeMean_zero (P : Finset ℕ) : progressionPrimeMean P 0 = 0 := by
  simp [progressionPrimeMean_def]

/-- Centered divisibility indicator $X_p(n) := \mathbf{1}_{p \mid (Q n + a)} - 1 / p \in
\mathbb{R}$. -/
noncomputable def centeredDivisibilityIndicator (Q a p n : ℕ) : ℝ :=
  (if p ∣ Q * n + a then (1 : ℝ) else 0) - 1 / (p : ℝ)

/-- Definitional unfolding of `Nat.centeredDivisibilityIndicator`. -/
lemma centeredDivisibilityIndicator_def (Q a p n : ℕ) :
    centeredDivisibilityIndicator Q a p n =
      (if p ∣ Q * n + a then (1 : ℝ) else 0) - 1 / (p : ℝ) := rfl

private lemma sum_ite_dvd_eq_card_progressionDivisibleFinset (M Q a d : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, if d ∣ Q * n + a then (1 : ℝ) else 0) =
      (progressionDivisibleFinset M Q a d).card := by
  rw [← Finset.sum_filter, ← progressionDivisibleFinset_def, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- Diagonal second-moment bound $\sum_{n=1}^M X_p(n)^2 \le M / p + 1$ for $p \ge 2$ coprime to
$Q$. -/
lemma sum_centeredDivisibilityIndicator_sq_le (M Q a : ℕ) {p : ℕ} (hp2 : 2 ≤ p)
    (hcop : Nat.Coprime p Q) :
    ∑ n ∈ Finset.Icc 1 M, centeredDivisibilityIndicator Q a p n ^ 2 ≤
      (M : ℝ) / (p : ℝ) + 1 := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_two hp2
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have h1 : 0 ≤ 1 - 2 / (p : ℝ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hpR
  have hcard := card_progressionDivisibleFinset_le_div_add_one M a hp_pos hcop
  have hterm : ∀ n ∈ Finset.Icc 1 M,
      centeredDivisibilityIndicator Q a p n ^ 2 =
        (if p ∣ Q * n + a then (1 : ℝ) else 0) * (1 - 2 / (p : ℝ)) + 1 / (p : ℝ) ^ 2 := by
    intro n _; rw [centeredDivisibilityIndicator_def]; split_ifs <;> ring
  have hsq_eq : ∑ n ∈ Finset.Icc 1 M, centeredDivisibilityIndicator Q a p n ^ 2 =
      ((progressionDivisibleFinset M Q a p).card : ℝ) * (1 - 2 / (p : ℝ)) +
        (M : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_ite_dvd_eq_card_progressionDivisibleFinset, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [hsq_eq]
  have hmul : ((progressionDivisibleFinset M Q a p).card : ℝ) * (1 - 2 / (p : ℝ)) ≤
      ((M : ℝ) / (p : ℝ) + 1) * (1 - 2 / (p : ℝ)) :=
    mul_le_mul_of_nonneg_right hcard h1
  have hid : ((M : ℝ) / (p : ℝ) + 1) * (1 - 2 / (p : ℝ)) + (M : ℝ) / (p : ℝ) ^ 2 =
      ((M : ℝ) / (p : ℝ) + 1) - ((M : ℝ) / (p : ℝ) ^ 2 + 2 / (p : ℝ)) := by ring
  have hnonneg : 0 ≤ (M : ℝ) / (p : ℝ) ^ 2 + 2 / (p : ℝ) := by positivity
  linarith

/-- Off-diagonal correlation bound $\bigl|\sum_{n=1}^M X_p(n) X_q(n)\bigr| \le 2$ for coprime
$p, q \ge 2$ coprime to $Q$. -/
lemma abs_sum_centeredDivisibilityIndicator_mul_le_two (M Q a : ℕ) {p q : ℕ}
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hpq : Nat.Coprime p q)
    (hcop_p : Nat.Coprime p Q) (hcop_q : Nat.Coprime q Q) :
    |∑ n ∈ Finset.Icc 1 M,
      centeredDivisibilityIndicator Q a p n * centeredDivisibilityIndicator Q a q n| ≤ 2 := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_two hp2
  have hq_pos : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_two hq2
  have hpq_pos : 0 < p * q := Nat.mul_pos hp_pos hq_pos
  have hcop_pq : Nat.Coprime (p * q) Q := hcop_p.mul_left hcop_q
  have hu := abs_le.mp (abs_card_progressionDivisibleFinset_sub_div_le_one M a hpq_pos hcop_pq)
  have hv := abs_le.mp (abs_card_progressionDivisibleFinset_sub_div_le_one M a hp_pos hcop_p)
  have hw := abs_le.mp (abs_card_progressionDivisibleFinset_sub_div_le_one M a hq_pos hcop_q)
  have hp_inv_le : 1 / (p : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp2)
  have hq_inv_le : 1 / (q : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq2)
  have hp_inv_nonneg : 0 ≤ 1 / (p : ℝ) := by positivity
  have hq_inv_nonneg : 0 ≤ 1 / (q : ℝ) := by positivity
  have hterm : ∀ n ∈ Finset.Icc 1 M,
      centeredDivisibilityIndicator Q a p n * centeredDivisibilityIndicator Q a q n =
        (if p * q ∣ Q * n + a then (1 : ℝ) else 0) -
          (1 / (q : ℝ)) * (if p ∣ Q * n + a then (1 : ℝ) else 0) -
          (1 / (p : ℝ)) * (if q ∣ Q * n + a then (1 : ℝ) else 0) +
          1 / ((p : ℝ) * (q : ℝ)) := by
    intro n _
    have hdvd : (p * q ∣ Q * n + a) ↔ (p ∣ Q * n + a ∧ q ∣ Q * n + a) :=
      ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun h ↦ hpq.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [centeredDivisibilityIndicator_def, hdvd]
    by_cases hp : p ∣ Q * n + a <;> by_cases hq : q ∣ Q * n + a <;> simp [hp, hq] <;> ring
  have hmul_eq : ∑ n ∈ Finset.Icc 1 M,
      centeredDivisibilityIndicator Q a p n * centeredDivisibilityIndicator Q a q n =
        (((progressionDivisibleFinset M Q a (p * q)).card : ℝ) - (M : ℝ) / ((p * q : ℕ) : ℝ)) -
          (1 / (q : ℝ)) *
            (((progressionDivisibleFinset M Q a p).card : ℝ) - (M : ℝ) / (p : ℝ)) -
          (1 / (p : ℝ)) *
            (((progressionDivisibleFinset M Q a q).card : ℝ) - (M : ℝ) / (q : ℝ)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_ite_dvd_eq_card_progressionDivisibleFinset,
      sum_ite_dvd_eq_card_progressionDivisibleFinset,
      sum_ite_dvd_eq_card_progressionDivisibleFinset,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [hmul_eq, abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Turán--Kubilius Second-Moment Inequality in Arithmetic Progressions**: for a finite set of
primes $P$ not dividing $Q$, complex weights $c : \mathbb{N} \to \mathbb{C}$, and any
$M, a \in \mathbb{N}$,
$\sum_{n=1}^M \|A_P(n) - \mu_P\|^2 \le
M \sum_{p \in P} \|c(p)\|^2 / p + 2 (\sum_{p \in P} \|c(p)\|)^2$. -/
theorem sum_norm_progressionAdditiveSum_sub_sq_le (M Q a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ Q) (c : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 M, ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖ ^ 2 ≤
      (M : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) + 2 * (∑ p ∈ P, ‖c p‖) ^ 2 := by
  have hsub : ∀ n : ℕ,
      progressionAdditiveSum P Q a c n - progressionPrimeMean P c =
        ∑ p ∈ P, c p * (centeredDivisibilityIndicator Q a p n : ℂ) := fun n ↦ by
    rw [progressionAdditiveSum_def, Finset.sum_filter, progressionPrimeMean_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [centeredDivisibilityIndicator_def]; split_ifs <;> push_cast <;> ring
  have hnorm_sq : ∀ n : ℕ,
      ‖∑ p ∈ P, c p * (centeredDivisibilityIndicator Q a p n : ℂ)‖ ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, (c p * starRingEnd ℂ (c q)).re *
          (centeredDivisibilityIndicator Q a p n * centeredDivisibilityIndicator Q a q n) := by
    intro n
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnorm]
    have hre : (∑ p ∈ P, c p * (centeredDivisibilityIndicator Q a p n : ℂ)).re =
        ∑ p ∈ P, (c p).re * centeredDivisibilityIndicator Q a p n := by simp [Complex.re_sum]
    have him : (∑ p ∈ P, c p * (centeredDivisibilityIndicator Q a p n : ℂ)).im =
        ∑ p ∈ P, (c p).im * centeredDivisibilityIndicator Q a p n := by simp [Complex.im_sum]
    rw [hre, him, sq, Finset.sum_mul_sum, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hexpand :
      ∑ n ∈ Finset.Icc 1 M, ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖ ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, (c p * starRingEnd ℂ (c q)).re *
          (∑ n ∈ Finset.Icc 1 M,
            centeredDivisibilityIndicator Q a p n * centeredDivisibilityIndicator Q a q n) := by
    simp_rw [hsub, hnorm_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexpand]
  calc ∑ p ∈ P, ∑ q ∈ P, (c p * starRingEnd ℂ (c q)).re *
          (∑ n ∈ Finset.Icc 1 M,
            centeredDivisibilityIndicator Q a p n * centeredDivisibilityIndicator Q a q n)
      ≤ ∑ p ∈ P, ∑ q ∈ P,
          ((if p = q then (M : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) else 0) + 2 * (‖c p‖ * ‖c q‖)) := by
        refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
        have hp_pr := (hP p hp).1
        have hq_pr := (hP q hq).1
        have hcop_p : Nat.Coprime p Q := hp_pr.coprime_iff_not_dvd.mpr (hP p hp).2
        have hcop_q : Nat.Coprime q Q := hq_pr.coprime_iff_not_dvd.mpr (hP q hq).2
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte]
          have hre : (c p * starRingEnd ℂ (c p)).re = ‖c p‖ ^ 2 := by
            rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          have hsum : ∑ n ∈ Finset.Icc 1 M,
              centeredDivisibilityIndicator Q a p n * centeredDivisibilityIndicator Q a p n ≤
                (M : ℝ) / (p : ℝ) + 1 := by
            simpa [sq] using sum_centeredDivisibilityIndicator_sq_le M Q a hp_pr.two_le hcop_p
          rw [hre]
          have h1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg ‖c p‖)
          have h2 : 0 ≤ ‖c p‖ * ‖c p‖ := mul_self_nonneg _
          have hid : ‖c p‖ ^ 2 * ((M : ℝ) / (p : ℝ) + 1) =
              (M : ℝ) * (‖c p‖ ^ 2 / (p : ℝ)) + ‖c p‖ * ‖c p‖ := by ring
          linarith
        · simp only [hpq, ↓reduceIte, zero_add]
          have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hpq
          have habs_sum := abs_sum_centeredDivisibilityIndicator_mul_le_two M Q a
            hp_pr.two_le hq_pr.two_le hcop_pq hcop_p hcop_q
          have habs_c : |(c p * starRingEnd ℂ (c q)).re| ≤ ‖c p‖ * ‖c q‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
          calc (c p * starRingEnd ℂ (c q)).re *
                  (∑ n ∈ Finset.Icc 1 M,
                    centeredDivisibilityIndicator Q a p n * centeredDivisibilityIndicator Q a q n)
              ≤ |(c p * starRingEnd ℂ (c q)).re| *
                  |∑ n ∈ Finset.Icc 1 M,
                    centeredDivisibilityIndicator Q a p n *
                      centeredDivisibilityIndicator Q a q n| := by
                rw [← abs_mul]; exact le_abs_self _
            _ ≤ (‖c p‖ * ‖c q‖) * 2 :=
                mul_le_mul habs_c habs_sum (abs_nonneg _) (by positivity)
            _ = 2 * (‖c p‖ * ‖c q‖) := by ring
    _ = (M : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) + 2 * (∑ p ∈ P, ‖c p‖) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
        have hdiag : (∑ x ∈ P, if x ∈ P then (M : ℝ) * (‖c x‖ ^ 2 / (x : ℝ)) else 0) =
            (M : ℝ) * ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
        rw [hdiag, sq, Finset.sum_mul]

/-- **Turán--Kubilius $L^1$ Concentration Inequality in Arithmetic Progressions**: for a finite set
of primes $P$ not dividing $Q$, complex weights $c : \mathbb{N} \to \mathbb{C}$, and any
$M, a \in \mathbb{N}$,
$\sum_{n=1}^M \|A_P(n) - \mu_P\| \le
M \sqrt{\sum_{p \in P} \|c(p)\|^2 / p} + \sqrt{2 M} \sum_{p \in P} \|c(p)\|$. -/
theorem sum_norm_progressionAdditiveSum_sub_le (M Q a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ Q) (c : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 M, ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖ ≤
      (M : ℝ) * Real.sqrt (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) +
        Real.sqrt (2 * (M : ℝ)) * (∑ p ∈ P, ‖c p‖) := by
  let S₂ : ℝ := ∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)
  let S₁ : ℝ := ∑ p ∈ P, ‖c p‖
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let A : ℝ := (M : ℝ) * Real.sqrt S₂
  let B : ℝ := Real.sqrt (2 * (M : ℝ)) * S₁
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hcs :
      (∑ n ∈ Finset.Icc 1 M, ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖) ^ 2 ≤
        (M : ℝ) * ∑ n ∈ Finset.Icc 1 M,
          ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖ ^ 2 := by
    simpa [Nat.card_Icc] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) (fun _ ↦ (1 : ℝ))
      (fun n ↦ ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖)
  have htk := sum_norm_progressionAdditiveSum_sub_sq_le M Q a P hP c
  have hsq_le :
      (∑ n ∈ Finset.Icc 1 M, ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖) ^ 2 ≤
        (A + B) ^ 2 := by
    calc (∑ n ∈ Finset.Icc 1 M, ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖) ^ 2
        ≤ (M : ℝ) * ((M : ℝ) * S₂ + 2 * S₁ ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left htk (Nat.cast_nonneg M))
      _ = A ^ 2 + B ^ 2 := by
          dsimp [A, B]
          rw [mul_pow, Real.sq_sqrt hS₂_nonneg, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (A + B) ^ 2 := by nlinarith
  exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2

/-- **Turán--Kubilius Exceptional-Set Concentration in Arithmetic Progressions**: for a finite set
of primes $P$ not dividing $Q$, complex weights $c : \mathbb{N} \to \mathbb{C}$, any
$M, a \in \mathbb{N}$, and any threshold $\delta \ge 0$,
$\delta^2 \#\{k < M : \|A_P(k + 1) - \mu_P\| \ge \delta\} \le
M \sum_{p \in P} \|c(p)\|^2 / p + 2 (\sum_{p \in P} \|c(p)\|)^2$. -/
theorem mul_card_exceptionalSet_norm_progressionAdditiveSum_sub_le (M Q a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ Q) (c : ℕ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 *
        (exceptionalSet
          (fun k ↦ ‖progressionAdditiveSum P Q a c (k + 1) - progressionPrimeMean P c‖)
          M 0 δ).card ≤
      (M : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) + 2 * (∑ p ∈ P, ‖c p‖) ^ 2 := by
  have hcheb := mul_card_exceptionalSet_le_sum_sub_sq
    (fun k ↦ ‖progressionAdditiveSum P Q a c (k + 1) - progressionPrimeMean P c‖) M 0 hδ
  have hsum :
      (∑ k ∈ Finset.range M,
          (‖progressionAdditiveSum P Q a c (k + 1) - progressionPrimeMean P c‖ - 0) ^ 2) =
        ∑ n ∈ Finset.Icc 1 M,
          ‖progressionAdditiveSum P Q a c n - progressionPrimeMean P c‖ ^ 2 := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; simp only [sub_zero]
  exact hcheb.trans (hsum ▸ sum_norm_progressionAdditiveSum_sub_sq_le M Q a P hP c)

end Nat
