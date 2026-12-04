module

public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.Canonical

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin

/-!
# Strict Terminal Threshold, Genus-Five Equality, and Galois-Scaling Invariance

Sharpens Tai's canonicity theorem (`Canonical.lean`) to the strict terminal bound
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) > 1$ in genus $\lvert I \rvert \ge 6$, characterizes exact
crepant equality $\mathrm{age}_{\mathrm{Sym}^2}(\theta) = 1$ in genus $\lvert I \rvert = 5$,
proves coprime Galois-scaling invariance, and verifies the draft order-$8$/$10$ arithmetic erratum.

## Main declarations
- `one_lt_sym2Age_of_isCyclotomicHalfBlock`, `tai_even_totient_bound_eight_and_ten`: strict
  single-block bound ($d \ge 5$, $d \ne 6, 12$) and the $m \in \{8, 10\}$ draft check.
- `half_le_fract_add_fract_add_half`, `sym2Age_gt_one_of_twelve_pair`,
  `one_lt_sym2Age_of_twelve_halfBlock`: half-shift bound and order-$12$ strictness
  ($\lvert I \rvert \ge 3$).
- `one_lt_sym2Age_of_two_smallCyclotomic`, `one_lt_sym2Age_of_fract_mem_zero_half`,
  `one_lt_sym2Age_of_isCrystallographicPhase`, `sym2Age_eq_one_iff_of_card_eq_five`: strict
  genus-$6$ terminal theorem and exact genus-$5$ equality via `eisensteinPhase 4`.
- `IsCyclotomicHalfBlock.mul_coprime`, `IsCrystallographicPhase.mul_coprime`,
  `sym2Age_mul_ne_zero_of_coprime`, `one_le_sym2Age_mul_of_isCrystallographicPhase`,
  `one_lt_sym2Age_mul_of_isCrystallographicPhase`: coprime Galois-scaling invariance and bounds.
- `exists_isCrystallographicPhase_sym2Age_eq_one`, `exists_isCrystallographicPhase_one_lt_sym2Age`:
  concrete Eisenstein witnesses in genera $5$ and $6$.
-/

public section

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section StrictSingleBlock

private lemma four_mul_le_totient_sq_of_odd {n : ℕ} (hodd : Odd n) (hn7 : 7 ≤ n) :
    4 * n ≤ Nat.totient n ^ 2 := by
  have haux : ∀ m : ℕ, Odd m → m = 1 ∨ m = 3 ∨ m = 5 ∨ 4 * m ≤ Nat.totient m ^ 2 := by
    refine Nat.recOnPosPrimePosCoprime ?_ (fun ⟨_, _⟩ ↦ by omega) (fun _ ↦ Or.inl rfl) ?_
    · intro p k hp hk hodd
      have hp3 : 3 ≤ p := by
        have := hp.two_le; have : p ≠ 2 := fun h ↦ by
          subst h; have := dvd_pow_self 2 hk.ne'; rcases hodd with ⟨m, hm⟩; omega
        omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Nat.totient_prime_pow_succ hp]
      rcases m with _ | m'
      · simp only [pow_one, pow_zero, one_mul] at hodd ⊢
        rcases (by rcases hodd with ⟨u, hu⟩; omega : p = 3 ∨ p = 5 ∨ 7 ≤ p) with rfl | rfl | hp7
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · obtain ⟨t, rfl⟩ : ∃ t, p = t + 7 := ⟨p - 7, by omega⟩
          exact Or.inr (Or.inr (Or.inr (by rw [show t + 7 - 1 = t + 6 by omega]; nlinarith)))
      · refine Or.inr (Or.inr (Or.inr ?_))
        have hpow : 3 ≤ p ^ (m' + 1) :=
          le_trans (by simpa using hp3 : 3 ≤ p ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        obtain ⟨t, rfl⟩ : ∃ t, p = t + 3 := ⟨p - 3, by omega⟩
        rw [show t + 3 - 1 = t + 2 by omega]
        calc 4 * (t + 3) ^ (m' + 1 + 1) = (t + 3) ^ (m' + 1) * (4 * (t + 3)) := by ring
          _ ≤ (t + 3) ^ (m' + 1) * (3 * (t + 2) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
          _ ≤ (t + 3) ^ (m' + 1) * ((t + 3) ^ (m' + 1) * (t + 2) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
          _ = ((t + 3) ^ (m' + 1) * (t + 2)) ^ 2 := by ring
    · intro a b ha hb hcop iha ihb hodd
      have hcase : ∀ x, 2 ≤ x → (x = 1 ∨ x = 3 ∨ x = 5 ∨ 4 * x ≤ Nat.totient x ^ 2) →
          (x = 3 ∧ Nat.totient x ^ 2 = 4) ∨ 3 * x ≤ Nat.totient x ^ 2 := by
        rintro x hx2 (rfl | rfl | rfl | h4)
        · omega
        · exact Or.inl ⟨rfl, by decide⟩
        · exact Or.inr (by decide)
        · exact Or.inr (by omega)
      refine Or.inr (Or.inr (Or.inr ?_)); rw [Nat.totient_mul hcop, mul_pow]
      rcases hcase a (by omega) (iha (Nat.Odd.of_mul_left hodd)) with ⟨rfl, _⟩ | _ <;>
        rcases hcase b (by omega) (ihb (Nat.Odd.of_mul_right hodd)) with ⟨rfl, _⟩ | _ <;>
          first | (norm_num at hcop; done) | nlinarith
  rcases haux n hodd with rfl | rfl | rfl | h <;> [omega; omega; omega; exact h]

private lemma two_mul_le_totient_sq_of_even :
    ∀ d : ℕ, Even d → 14 ≤ d → 2 * d ≤ Nat.totient d ^ 2 := fun d ↦ by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rintro ⟨k, rfl⟩ hd14; rw [← two_mul] at hd14 ⊢
    rcases Nat.even_or_odd k with hk | hk
    · rw [Nat.totient_two_mul_of_even hk, mul_pow]
      by_cases hk14 : 14 ≤ k
      · have := ih k (by omega) hk hk14; nlinarith
      · rcases (by rcases hk with ⟨u, rfl⟩; omega : k = 8 ∨ k = 10 ∨ k = 12) with
          rfl | rfl | rfl <;> decide
    · rw [Nat.totient_two_mul_of_odd hk]
      have := four_mul_le_totient_sq_of_odd hk (by omega); omega

private lemma card_mul_succ_le_two_mul_sum :
    ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n → (∀ x ∈ S, 1 ≤ x) → n * (n + 1) ≤ 2 * ∑ x ∈ S, x
  | 0, _, _, _ => by simp
  | m + 1, S, hcard, hpos => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.max' hne; have ha : a ∈ S := Finset.max'_mem S hne
    have hcard' : (S.erase a).card = m := by rw [Finset.card_erase_of_mem ha, hcard]; omega
    have hpos' : ∀ x ∈ S.erase a, 1 ≤ x := fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx)
    have hc := Finset.card_le_card (show S.erase a ⊆ Finset.Ico 1 a from fun x hx ↦
      Finset.mem_Ico.mpr ⟨hpos' x hx, lt_of_le_of_ne
        (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)⟩)
    rw [Nat.card_Ico, hcard'] at hc
    have hlt : m < a := by have := hpos a ha; omega
    have hsum : ∑ x ∈ S, x = a + ∑ x ∈ S.erase a, x := (Finset.add_sum_erase S id ha).symm
    rw [hsum]; nlinarith [card_mul_succ_le_two_mul_sum m (S.erase a) hcard' hpos']

private lemma card_mul_succ_le_two_mul_sum_of_inj {J : Type*} [Fintype J] {g : J → ℕ}
    (hg : Function.Injective g) (hpos : ∀ j, 1 ≤ g j) :
    Fintype.card J * (Fintype.card J + 1) ≤ 2 * ∑ j : J, g j := by
  classical
  have hle := card_mul_succ_le_two_mul_sum (Fintype.card J) (Finset.univ.image g)
    (by rw [Finset.card_image_of_injective _ hg, Finset.card_univ])
    fun x hx ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hpos j
  rwa [Finset.sum_image fun _ _ _ _ h ↦ hg h] at hle

private lemma fract_add_div_eq_mod (a b d : ℕ) :
    Int.fract ((a : ℚ) / d + (b : ℚ) / d) = (((a + b) % d : ℕ) : ℚ) / d := by
  rw [← add_div, ← Nat.cast_add, Int.fract_div_natCast_eq_div_natCast_mod]

private lemma card_eq_two_exists_ne {J : Type*} [Fintype J] (hcard : Fintype.card J = 2) :
    ∃ i₀ i₁ : J, i₀ ≠ i₁ := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  exact ⟨e.symm 0, e.symm 1, fun h ↦ by have := e.symm.injective h; omega⟩

private lemma two_point_sym2Age_eq_div {d a b : ℕ} (hd : 0 < d) {J : Type*} [Fintype J]
    {θ : J → ℚ} (hcard : Fintype.card J = 2) {i₀ i₁ : J} (hne : i₀ ≠ i₁)
    (h0 : Int.fract (θ i₀) = (a : ℚ) / d) (h1 : Int.fract (θ i₁) = (b : ℚ) / d) :
    sym2Age θ = ((((2 * a) % d + (a + b) % d + (2 * b) % d : ℕ) : ℚ)) / d := by
  classical
  have huniv : (Finset.univ : Finset J) = {i₀, i₁} := (Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_univ, hcard, Finset.card_pair hne])).symm
  have h2 := two_mul_sym2Age θ
  simp only [huniv, Finset.sum_pair hne] at h2
  rw [add_comm (θ i₁) (θ i₀), ← Int.fract_fract_add_fract (θ i₀) (θ i₀),
    ← Int.fract_fract_add_fract (θ i₀) (θ i₁), ← Int.fract_fract_add_fract (θ i₁) (θ i₁),
    h0, h1, fract_add_div_eq_mod, fract_add_div_eq_mod, fract_add_div_eq_mod, ← two_mul,
    ← two_mul] at h2
  have hd_q : (d : ℚ) ≠ 0 := by positivity
  push_cast; field_simp at h2 ⊢; linarith

private lemma sym2Age_gt_one_of_totient_bound {J : Type*} [Fintype J] {d : ℕ} {θ : J → ℚ}
    {k : J → ℕ} (hd5 : 5 ≤ d) (hd6 : d ≠ 6) (hd_ne5 : d ≠ 5) (hd_ne8 : d ≠ 8)
    (hd_ne10 : d ≠ 10) (hd_ne12 : d ≠ 12) (hcard : 2 * Fintype.card J = Nat.totient d)
    (hk_prop : ∀ j, 1 ≤ k j ∧ k j < d ∧ Nat.Coprime (k j) d ∧ Int.fract (θ j) = (k j : ℚ) / d)
    (hk_pair : ∀ i j, i ≠ j → k i ≠ k j ∧ k i + k j ≠ d) : 1 < sym2Age θ := by
  set r := Fintype.card J; let s : J → J → ℕ := fun i j ↦ (k i + k j) % d
  have hk_inj : Function.Injective k := fun i j hij ↦ by
    by_contra hne; exact (hk_pair i j hne).1 hij
  have hs_pos : ∀ i j : J, 1 ≤ s i j := fun i j ↦ by
    by_contra hm; have := (hk_prop i).1; have := (hk_prop i).2.1
    have := (hk_prop j).1; have := (hk_prop j).2.1
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (by dsimp [s] at hm; omega : (k i + k j) % d = 0)
    have hq1 : q = 1 := by nlinarith
    have hsum : k i + k j = d := by rw [hq, hq1, mul_one]
    by_cases hij : i = j
    · subst hij
      have hdvd : d ∣ 2 * k i := ⟨1, by omega⟩
      have := Nat.le_of_dvd (by omega) ((hk_prop i).2.2.1.symm.dvd_of_dvd_mul_right hdvd); omega
    · exact (hk_pair i j hij).2 hsum
  have hs_inj : ∀ i : J, Function.Injective (s i) := fun i j₁ j₂ heq ↦ by
    have hm : k j₁ % d = k j₂ % d := Nat.ModEq.add_left_cancel' (k i) (heq : Nat.ModEq d _ _)
    rw [Nat.mod_eq_of_lt (hk_prop j₁).2.1, Nat.mod_eq_of_lt (hk_prop j₂).2.1] at hm
    exact hk_inj hm
  have hsum_s : 2 * sym2Age θ = ((∑ i : J, ∑ j : J, s i j + ∑ i : J, s i i : ℕ) : ℚ) / d := by
    rw [two_mul_sym2Age]
    have hfr : ∀ i j : J, Int.fract (θ i + θ j) = (s i j : ℚ) / d := fun i j ↦ by
      rw [← Int.fract_fract_add_fract, (hk_prop i).2.2.2, (hk_prop j).2.2.2, fract_add_div_eq_mod]
    simp_rw [hfr, ← Finset.sum_div, ← add_div]; push_cast; rfl
  have hr_cube : ∀ m : ℕ, 3 ≤ m → 4 * m ^ 2 + 6 ≤ m * (m * (m + 1)) + 2 * m := fun m hm ↦ by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 3 := ⟨m - 3, by omega⟩
    have : (t + 3) * ((t + 3) * (t + 3 + 1)) + 2 * (t + 3) =
        4 * (t + 3) ^ 2 + (t ^ 3 + 6 * t ^ 2 + 11 * t + 6) := by ring
    omega
  have h2d : 2 * d < ∑ i : J, ∑ j : J, s i j + ∑ i : J, s i i := by
    rcases Nat.even_or_odd d with heven | hodd
    · have hd14 : 14 ≤ d := by rcases heven with ⟨u, rfl⟩; omega
      have hs_ev : ∀ i j : J, 2 ≤ s i j ∧ 2 * (s i j / 2) = s i j := fun i j ↦ by
        have hk_odd : ∀ a : J, Odd (k a) := fun a ↦ Nat.not_even_iff_odd.mp fun ⟨u, hu⟩ ↦ by
          rcases heven with ⟨v, hv⟩
          have hg : 2 ∣ Nat.gcd (k a) d := Nat.dvd_gcd ⟨u, by omega⟩ ⟨v, by omega⟩
          rw [(hk_prop a).2.2.1] at hg; omega
        have := Nat.mod_add_div (k i + k j) d; rcases heven with ⟨v, hv⟩
        rcases (hk_odd i).add_odd (hk_odd j) with ⟨u, hu⟩
        have : d * ((k i + k j) / d) = 2 * (v * ((k i + k j) / d)) := by rw [hv]; ring
        have := hs_pos i j; dsimp [s] at this ⊢; omega
      have htotal : r * (r * (r + 1)) ≤ ∑ i : J, ∑ j : J, s i j := by
        rw [show r * (r * (r + 1)) = ∑ _i : J, r * (r + 1) by simp [r]]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hinj : Function.Injective (fun j ↦ s i j / 2) := fun j₁ j₂ h ↦ hs_inj i <| by
          dsimp only at h; rw [← (hs_ev i j₁).2, ← (hs_ev i j₂).2, h]
        calc r * (r + 1) ≤ 2 * ∑ j : J, s i j / 2 :=
              card_mul_succ_le_two_mul_sum_of_inj hinj fun j ↦ by have := (hs_ev i j).1; omega
          _ = ∑ j : J, s i j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (hs_ev i j).2
      have hdiag : 2 * r ≤ ∑ i : J, s i i := by
        rw [show 2 * r = ∑ _i : J, 2 by simp [r, mul_comm]]
        exact Finset.sum_le_sum fun i _ ↦ (hs_ev i i).1
      have htot := two_mul_le_totient_sq_of_even d heven hd14; rw [← hcard] at htot
      have h2d_le : 2 * d ≤ 4 * r ^ 2 := by linarith [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
      linarith [hr_cube r (by nlinarith)]
    · have hd7 : 7 ≤ d := by rcases hodd with ⟨u, hu⟩; omega
      have htotal : r * (r * (r + 1)) ≤ 2 * ∑ i : J, ∑ j : J, s i j := by
        rw [show r * (r * (r + 1)) = ∑ _i : J, r * (r + 1) by simp [r], Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ card_mul_succ_le_two_mul_sum_of_inj (hs_inj i) (hs_pos i)
      have hdiag : r ≤ ∑ i : J, s i i := by
        rw [show r = ∑ _i : J, 1 by simp [r]]; exact Finset.sum_le_sum fun i _ ↦ hs_pos i i
      have htot := four_mul_le_totient_sq_of_odd hodd hd7; rw [← hcard] at htot
      have h4d_le : 4 * d ≤ 4 * r ^ 2 := by linarith [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
      have := hr_cube r (by nlinarith); omega
  have hd_q : (0 : ℚ) < (d : ℚ) := by positivity
  have h2d_q : (2 : ℚ) * d < ((∑ i : J, ∑ j : J, s i j + ∑ i : J, s i i : ℕ) : ℚ) := by
    exact_mod_cast h2d
  nlinarith [div_mul_cancel₀ ((∑ i : J, ∑ j : J, s i j + ∑ i : J, s i i : ℕ) : ℚ) hd_q.ne']

/-- Strict single-block lower bound: every cyclotomic CM half-block of order $d \ge 5$ with
$d \ne 6, 12$ satisfies $\mathrm{age}_{\mathrm{Sym}^2}(\theta) > 1$. -/
theorem one_lt_sym2Age_of_isCyclotomicHalfBlock {J : Type*} [Fintype J] {d : ℕ} {θ : J → ℚ}
    (hd5 : 5 ≤ d) (hd6 : d ≠ 6) (hd12 : d ≠ 12) (hθ : IsCyclotomicHalfBlock d θ) :
    1 < sym2Age θ := by
  classical
  rcases isCyclotomicHalfBlock_iff.mp hθ with ⟨_, hcard, k, hk_prop, hk_pair⟩
  by_cases hsmall : d = 5 ∨ d = 8 ∨ d = 10
  · have heq2 : Fintype.card J = 2 := by
      have : Nat.totient d = 4 := by rcases hsmall with rfl | rfl | rfl <;> decide
      omega
    obtain ⟨i₀, i₁, hne⟩ := card_eq_two_exists_ne heq2
    have hcheck : ∀ m ∈ ({5, 8, 10} : Finset ℕ), ∀ a ∈ Finset.Ico 1 m, ∀ b ∈ Finset.Ico 1 m,
        Nat.Coprime a m → Nat.Coprime b m → a ≠ b → a + b ≠ m →
          m < (2 * a) % m + (a + b) % m + (2 * b) % m := by decide
    have hlt := hcheck d (by rcases hsmall with rfl | rfl | rfl <;> decide)
      (k i₀) (Finset.mem_Ico.mpr ⟨(hk_prop i₀).1, (hk_prop i₀).2.1⟩)
      (k i₁) (Finset.mem_Ico.mpr ⟨(hk_prop i₁).1, (hk_prop i₁).2.1⟩)
      (hk_prop i₀).2.2.1 (hk_prop i₁).2.2.1 (hk_pair i₀ i₁ hne).1 (hk_pair i₀ i₁ hne).2
    rw [two_point_sym2Age_eq_div (by omega) heq2 hne (hk_prop i₀).2.2.2 (hk_prop i₁).2.2.2,
      one_lt_div (by positivity : (0 : ℚ) < d)]
    exact_mod_cast hlt
  · push Not at hsmall
    exact sym2Age_gt_one_of_totient_bound hd5 hd6 hsmall.1 hsmall.2.1 hsmall.2.2 hd12
      hcard hk_prop hk_pair

/-- Draft erratum check (`armstrong_terminal.tex:568-571`): $m = 8$ ($30 \le 32$) and $m = 10$
($30 \le 40$) satisfy $(2\rho + 1)(\rho + 1)\rho \le 4m$ for $\rho = \varphi(m)/2$. -/
theorem tai_even_totient_bound_eight_and_ten :
    (2 * (Nat.totient 8 / 2) + 1) * (Nat.totient 8 / 2 + 1) * (Nat.totient 8 / 2) ≤ 4 * 8 ∧
      (2 * (Nat.totient 10 / 2) + 1) * (Nat.totient 10 / 2 + 1) * (Nat.totient 10 / 2) ≤
        4 * 10 := by
  decide

end StrictSingleBlock

section OrderTwelveAndPairs

/-- Half-shift fractional-part lower bound: $\frac{1}{2} \le \{a\} + \{a + \frac{1}{2}\}$. -/
theorem half_le_fract_add_fract_add_half (a : ℚ) :
    1 / 2 ≤ Int.fract a + Int.fract (a + 1 / 2) := by
  by_cases h : 1 / 2 ≤ Int.fract a
  · linarith [Int.fract_nonneg (a + 1 / 2)]
  · have hf : Int.fract (a + 1 / 2) = Int.fract a + 1 / 2 := by
      rw [← Int.fract_fract_add a (1 / 2)]
      exact Int.fract_eq_self.mpr ⟨by linarith [Int.fract_nonneg a], by linarith⟩
    linarith [Int.fract_nonneg a]

private lemma exists_third {I : Type*} [Fintype I] {i₀ i₁ : I} (hne : i₀ ≠ i₁)
    (hg : 3 ≤ Fintype.card I) : ∃ i₂ : I, i₂ ≠ i₀ ∧ i₂ ≠ i₁ := by
  classical
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_notMem_of_card_lt_card (show
    ({i₀, i₁} : Finset I).card < (Finset.univ : Finset I).card by
      rw [Finset.card_pair hne, Finset.card_univ]; omega)
  exact ⟨i₂, by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hi₂⟩

private lemma three_point_sym2Age_le {I : Type*} [Fintype I] {θ : I → ℚ} {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    Int.fract (θ i₀ + θ i₀) + Int.fract (θ i₀ + θ i₁) + Int.fract (θ i₁ + θ i₁) +
      Int.fract (θ i₀ + θ i₂) + Int.fract (θ i₁ + θ i₂) + Int.fract (θ i₂ + θ i₂) ≤
        sym2Age θ := by
  let f : Fin 3 → I := ![i₀, i₁, i₂]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (h01 hab).elim | exact (h02 hab).elim | exact (h12 hab).elim |
        exact (h01 hab.symm).elim | exact (h02 hab.symm).elim | exact (h12 hab.symm).elim
  have hle := sym2Age_le_of_injective f hf_inj θ; have h2 := two_mul_sym2Age (θ ∘ f)
  simp only [Fin.sum_univ_three, Function.comp_apply, f, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  rw [add_comm (θ i₁) (θ i₀), add_comm (θ i₂) (θ i₀), add_comm (θ i₂) (θ i₁)] at h2; linarith

/-- Order-$12$ half-block dichotomy: either $\mathrm{age}_{\mathrm{Sym}^2}(\theta) > 1$, or
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) = 1$ with fractional parts $\frac{1}{12}, \frac{7}{12}$. -/
theorem sym2Age_gt_one_of_twelve_pair {J : Type*} [Fintype J] {θ : J → ℚ}
    (hθ : IsCyclotomicHalfBlock 12 θ) :
    1 < sym2Age θ ∨
      (sym2Age θ = 1 ∧
        ∃ i₀ i₁ : J, i₀ ≠ i₁ ∧ Int.fract (θ i₀) = 1 / 12 ∧ Int.fract (θ i₁) = 7 / 12) := by
  classical
  rcases isCyclotomicHalfBlock_iff.mp hθ with ⟨_, hcard, k, hk_prop, hk_pair⟩
  have heq2 : Fintype.card J = 2 := by have := (by decide : Nat.totient 12 = 4); omega
  obtain ⟨i₀, i₁, hne⟩ := card_eq_two_exists_ne heq2
  rw [two_point_sym2Age_eq_div (by omega) heq2 hne (hk_prop i₀).2.2.2 (hk_prop i₁).2.2.2]
  by_cases h17 : (k i₀ = 1 ∧ k i₁ = 7) ∨ (k i₀ = 7 ∧ k i₁ = 1)
  · right; rcases h17 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨by rw [h0, h1]; norm_num, i₀, i₁, hne,
        by rw [(hk_prop i₀).2.2.2, h0]; norm_num, by rw [(hk_prop i₁).2.2.2, h1]; norm_num⟩
    · exact ⟨by rw [h0, h1]; norm_num, i₁, i₀, hne.symm,
        by rw [(hk_prop i₁).2.2.2, h1]; norm_num, by rw [(hk_prop i₀).2.2.2, h0]; norm_num⟩
  · left
    have hcheck : ∀ a ∈ Finset.Ico 1 12, ∀ b ∈ Finset.Ico 1 12,
        Nat.Coprime a 12 → Nat.Coprime b 12 → a ≠ b → a + b ≠ 12 →
          ¬ ((a = 1 ∧ b = 7) ∨ (a = 7 ∧ b = 1)) →
            12 < (2 * a) % 12 + (a + b) % 12 + (2 * b) % 12 := by decide
    have hlt := hcheck (k i₀) (Finset.mem_Ico.mpr ⟨(hk_prop i₀).1, (hk_prop i₀).2.1⟩)
      (k i₁) (Finset.mem_Ico.mpr ⟨(hk_prop i₁).1, (hk_prop i₁).2.1⟩)
      (hk_prop i₀).2.2.1 (hk_prop i₁).2.2.1 (hk_pair i₀ i₁ hne).1 (hk_pair i₀ i₁ hne).2 h17
    rw [one_lt_div (by norm_num : (0 : ℚ) < (12 : ℕ))]; exact_mod_cast hlt

/-- Any phase family $\theta : I \to \mathbb{Q}$ with $\lvert I \rvert \ge 3$ containing an
order-$12$ cyclotomic CM half-block satisfies $\mathrm{age}_{\mathrm{Sym}^2}(\theta) > 1$. -/
theorem one_lt_sym2Age_of_twelve_halfBlock {I J : Type*} [Fintype I] [Fintype J]
    {θ : I → ℚ} {f : J → I} (hf : Function.Injective f)
    (h12 : IsCyclotomicHalfBlock 12 (θ ∘ f)) (hg : 3 ≤ Fintype.card I) :
    1 < sym2Age θ := by
  rcases sym2Age_gt_one_of_twelve_pair h12 with hgt | ⟨_, i₀, i₁, hne, h0, h1⟩
  · exact lt_of_lt_of_le hgt (sym2Age_le_of_injective f hf θ)
  · dsimp only [Function.comp_apply] at h0 h1
    have hne_f : f i₀ ≠ f i₁ := fun h ↦ hne (hf h)
    obtain ⟨i₂, h20, h21⟩ := exists_third hne_f hg
    have h3 := three_point_sym2Age_le (θ := θ) hne_f h20.symm h21.symm
    have hblock : Int.fract (θ (f i₀) + θ (f i₀)) + Int.fract (θ (f i₀) + θ (f i₁)) +
        Int.fract (θ (f i₁) + θ (f i₁)) = 1 := by
      rw [← Int.fract_fract_add_fract (θ (f i₀)), ← Int.fract_fract_add_fract (θ (f i₀)),
        ← Int.fract_fract_add_fract (θ (f i₁)), h0, h1]; norm_num [Int.fract]
    have hshift : Int.fract (θ (f i₁) + θ i₂) = Int.fract (θ (f i₀) + θ i₂ + 1 / 2) := by
      rw [← Int.fract_fract_add_fract (θ (f i₁)) (θ i₂), h1,
        ← Int.fract_fract_add (θ (f i₀) + θ i₂) (1 / 2),
        ← Int.fract_fract_add_fract (θ (f i₀)) (θ i₂), h0, Int.fract_fract_add,
        show (1 / 12 : ℚ) + Int.fract (θ i₂) + 1 / 2 = 7 / 12 + Int.fract (θ i₂) by ring]
    have hhalf := half_le_fract_add_fract_add_half (θ (f i₀) + θ i₂)
    rw [← hshift] at hhalf; linarith [Int.fract_nonneg (θ i₂ + θ i₂)]

private def smallCyclotomicFracts : Finset ℚ := {1 / 6, 5 / 6, 1 / 3, 2 / 3, 1 / 4, 3 / 4}

private lemma pair_smallCyclotomicFracts_ge_one {a b : ℚ}
    (ha : a ∈ smallCyclotomicFracts) (hb : b ∈ smallCyclotomicFracts) :
    1 ≤ Int.fract (a + a) + Int.fract (a + b) + Int.fract (b + b) := by
  simp only [smallCyclotomicFracts, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Int.fract]

private lemma zero_lt_fract_add_add_fract_double {a : ℚ} (ha : a ∈ smallCyclotomicFracts)
    (c : ℚ) : 0 < Int.fract (a + c) + Int.fract (c + c) := by
  by_contra hle
  have h1 : Int.fract (a + c) = 0 := by
    linarith [Int.fract_nonneg (a + c), Int.fract_nonneg (c + c)]
  have h2 : Int.fract (c + c) = 0 := by
    linarith [Int.fract_nonneg (a + c), Int.fract_nonneg (c + c)]
  have hcc : Int.fract (Int.fract c + Int.fract c) = 0 := by rwa [Int.fract_fract_add_fract]
  have hc_val : Int.fract c = 0 ∨ Int.fract c = 1 / 2 := by
    rcases Int.fract_add_eq_or (Int.fract c) (Int.fract c) with hlt | hge
    · rw [Int.fract_fract] at hlt; exact Or.inl (by linarith [Int.fract_nonneg c])
    · rw [Int.fract_fract] at hge; exact Or.inr (by linarith [Int.fract_lt_one c])
  rw [← Int.fract_add_fract a c] at h1
  simp only [smallCyclotomicFracts, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases hc_val with hc | hc <;> rw [hc] at h1 <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Int.fract] at h1

/-- If $\lvert I \rvert \ge 3$ and two distinct indices have fractional parts in
$\{\frac{1}{6}, \frac{5}{6}, \frac{1}{3}, \frac{2}{3}, \frac{1}{4}, \frac{3}{4}\}$, then
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) > 1$. -/
theorem one_lt_sym2Age_of_two_smallCyclotomic {I : Type*} [Fintype I] {θ : I → ℚ}
    {i₀ i₁ : I} (hne : i₀ ≠ i₁)
    (h0 : Int.fract (θ i₀) ∈ ({1 / 6, 5 / 6, 1 / 3, 2 / 3, 1 / 4, 3 / 4} : Finset ℚ))
    (h1 : Int.fract (θ i₁) ∈ ({1 / 6, 5 / 6, 1 / 3, 2 / 3, 1 / 4, 3 / 4} : Finset ℚ))
    (hg : 3 ≤ Fintype.card I) : 1 < sym2Age θ := by
  obtain ⟨i₂, h20, h21⟩ := exists_third hne hg
  have h3 := three_point_sym2Age_le (θ := θ) hne h20.symm h21.symm
  have hpair := pair_smallCyclotomicFracts_ge_one h0 h1
  rw [Int.fract_fract_add_fract (θ i₀), Int.fract_fract_add_fract (θ i₀),
    Int.fract_fract_add_fract (θ i₁)] at hpair
  have hpos := zero_lt_fract_add_add_fract_double h0 (θ i₂)
  rw [Int.fract_fract_add (θ i₀) (θ i₂)] at hpos; linarith [Int.fract_nonneg (θ i₁ + θ i₂)]

/-- If every fractional part of $\theta$ lies in $\{0, \frac{1}{2}\}$, $\lvert I \rvert \ge 4$,
and $\mathrm{age}_{\mathrm{Sym}^2}(\theta) \ne 0$, then
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) > 1$. -/
theorem one_lt_sym2Age_of_fract_mem_zero_half {I : Type*} [Fintype I] {θ : I → ℚ}
    (hθ : ∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2)
    (hne : sym2Age θ ≠ 0) (hg : 4 ≤ Fintype.card I) : 1 < sym2Age θ := by
  classical
  rw [sym2Age_of_fract_mem_zero_half hθ]
  let S₁ : Finset I := Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 1 / 2
  set k := S₁.card; set g := Fintype.card I
  have hk1 : 1 ≤ k := by
    by_contra hk0
    refine hne ((sym2Age_eq_zero_iff θ).mpr (Or.inl fun i ↦ (hθ i).resolve_right fun hh ↦ ?_))
    have hm : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hh⟩
    rw [Finset.card_eq_zero.mp (by omega : S₁.card = 0)] at hm; exact Finset.notMem_empty i hm
  have hk2 : k < g := by
    by_contra hge
    have huniv : S₁ = Finset.univ :=
      Finset.eq_univ_of_card S₁ (le_antisymm (Finset.card_le_univ S₁) (by omega))
    refine hne ((sym2Age_eq_zero_iff θ).mpr (Or.inr fun i ↦ ?_))
    have hm : i ∈ S₁ := by rw [huniv]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hm).2
  have : (1 : ℚ) ≤ k := by exact_mod_cast hk1
  have : (k : ℚ) + 1 ≤ g := by exact_mod_cast (hk2 : k + 1 ≤ g)
  have : (4 : ℚ) ≤ g := by exact_mod_cast hg
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ k - 1) (by linarith : (0 : ℚ) ≤ g - k - 1)]

end OrderTwelveAndPairs

section TerminalAndEquality

private lemma fract_mem_or_twelve_of_sym2Age_le_one :
    ∀ {I : Type u} [Fintype I] {θ : I → ℚ}, IsCrystallographicPhase θ → sym2Age θ ≤ 1 →
      (∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2 ∨
        Int.fract (θ i) ∈ smallCyclotomicFracts) ∨
      (∃ (J : Type u) (_ : Fintype J) (f : J → I),
        Function.Injective f ∧ IsCyclotomicHalfBlock 12 (θ ∘ f)) := by
  intro I _ θ hθ
  induction hθ with
  | empty _ => exact fun _ ↦ Or.inl fun i ↦ isEmptyElim i
  | halfIntSingleton _ h0 =>
    exact fun _ ↦ Or.inl fun i ↦ (Subsingleton.elim i default ▸ h0).elim Or.inl (Or.inr ∘ Or.inl)
  | @cyclotomicBlock J _ d θ hcyc =>
    intro hle
    by_cases hd12 : d = 12
    · subst hd12; exact Or.inr ⟨J, inferInstance, id, Function.injective_id, hcyc⟩
    · left; intro j
      rcases isCyclotomicHalfBlock_iff.mp hcyc with ⟨hd3, _, k, hk_prop, _⟩
      have hd_small : d = 3 ∨ d = 4 ∨ d = 6 := by
        by_contra hnot; push Not at hnot
        linarith [one_lt_sym2Age_of_isCyclotomicHalfBlock (by omega) hnot.2.2 hd12 hcyc]
      have hcop_mem : ∀ m ∈ ({3, 4, 6} : Finset ℕ), ∀ a ∈ Finset.Ico 1 m,
          Nat.Coprime a m → a = 1 ∨ a = m - 1 := by decide
      have hj := hk_prop j
      have hkj := hcop_mem d (by rcases hd_small with rfl | rfl | rfl <;> decide)
        (k j) (Finset.mem_Ico.mpr ⟨hj.1, hj.2.1⟩) hj.2.2.1
      right; right; rw [hj.2.2.2]
      simp only [smallCyclotomicFracts, Finset.mem_insert, Finset.mem_singleton]
      rcases hd_small with rfl | rfl | rfl <;> rcases hkj with h | h <;> rw [h] <;> norm_num
  | @sumElim _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro hle
    rcases ih₁ (le_trans (sym2Age_le_of_injective Sum.inl Sum.inl_injective _) hle) with
        h1' | ⟨J, instJ, f, hf, h12⟩
    · rcases ih₂ (le_trans (sym2Age_le_of_injective Sum.inr Sum.inr_injective _) hle) with
          h2' | ⟨J, instJ, f, hf, h12⟩
      · exact Or.inl fun x ↦ Sum.casesOn x h1' h2'
      · exact Or.inr ⟨J, instJ, Sum.inr ∘ f, Sum.inr_injective.comp hf, h12⟩
    · exact Or.inr ⟨J, instJ, Sum.inl ∘ f, Sum.inl_injective.comp hf, h12⟩
  | compEquiv e _ ih =>
    intro hle; rw [sym2Age_comp_equiv] at hle
    rcases ih hle with h | ⟨J, instJ, f, hf, h12⟩
    · exact Or.inl fun j ↦ h (e j)
    · refine Or.inr ⟨J, instJ, e.symm ∘ f, e.symm.injective.comp hf, ?_⟩
      convert h12 using 1; ext j; simp

private lemma exists_equiv_fin_of_card_eq_succ {I : Type*} [Fintype I] {n : ℕ}
    (i₀ : I) (hn : Fintype.card I = n + 1) :
    ∃ e : Fin (n + 1) ≃ I, e 0 = i₀ ∧ ∀ r : Fin n, e r.succ ≠ i₀ := by
  classical
  obtain ⟨e₀⟩ := Fintype.truncEquivFinOfCardEq hn
  let e : Fin (n + 1) ≃ I := e₀.symm.trans (Equiv.swap (e₀.symm 0) i₀)
  exact ⟨e, Equiv.swap_apply_left _ _, fun r h ↦
    Fin.succ_ne_zero r (e.injective (h.trans (Equiv.swap_apply_left (e₀.symm 0) i₀).symm))⟩

private lemma unique_smallCyclotomic_of_sym2Age_le_one {I : Type u} [Fintype I] {θ : I → ℚ}
    (hθ : IsCrystallographicPhase θ) (hne : sym2Age θ ≠ 0) (hg : 4 ≤ Fintype.card I)
    (hle : sym2Age θ ≤ 1) :
    ∃ δ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧ ∃ i₀ : I,
      (Int.fract (θ i₀ + δ) = 1 / 6 ∨ Int.fract (θ i₀ + δ) = 1 / 4 ∨
        Int.fract (θ i₀ + δ) = 1 / 3) ∧ (∀ j : I, j ≠ i₀ → Int.fract (θ j + δ) = 0) ∧
      sym2Age θ = ((Fintype.card I : ℚ) + 1) * Int.fract (θ i₀ + δ) := by
  classical
  have hmem : ∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2 ∨
      Int.fract (θ i) ∈ smallCyclotomicFracts := by
    rcases fract_mem_or_twelve_of_sym2Age_le_one hθ hle with h | ⟨_, _, f, hf, h12⟩
    · exact h
    · exfalso; linarith [one_lt_sym2Age_of_twelve_halfBlock hf h12 (by omega)]
  let C : Finset I := Finset.univ.filter fun i : I ↦ Int.fract (θ i) ∈ smallCyclotomicFracts
  have hC_le : C.card ≤ 1 := by
    by_contra hgt
    obtain ⟨i₀, hi₀, i₁, hi₁, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    linarith [one_lt_sym2Age_of_two_smallCyclotomic hij
      (Finset.mem_filter.mp hi₀).2 (Finset.mem_filter.mp hi₁).2 (by omega)]
  have hC_ne0 : C.card ≠ 0 := fun hC0 ↦ by
    have h0h : ∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2 := fun i ↦
      (hmem i).imp_right fun h ↦ h.resolve_right fun hc ↦ by
        have hm : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩
        rw [Finset.card_eq_zero.mp hC0] at hm; exact Finset.notMem_empty i hm
    linarith [one_lt_sym2Age_of_fract_mem_zero_half h0h hne hg]
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (by omega : C.card = 1)
  have hi₀_mem : Int.fract (θ i₀) ∈ smallCyclotomicFracts := by
    have hm : i₀ ∈ C := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hm).2
  have hother_0h : ∀ j : I, j ≠ i₀ → Int.fract (θ j) = 0 ∨ Int.fract (θ j) = 1 / 2 := fun j hj ↦
    (hmem j).imp_right fun h ↦ h.resolve_right fun hc ↦ by
      have hm : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩
      rw [hi₀_eq, Finset.mem_singleton] at hm; exact hj hm
  obtain ⟨δ, hδ_val, hc_mem⟩ : ∃ δ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧ (Int.fract (θ i₀ + δ) = 1 / 6 ∨
      Int.fract (θ i₀ + δ) = 1 / 4 ∨ Int.fract (θ i₀ + δ) = 1 / 3) := by
    simp only [smallCyclotomicFracts, Finset.mem_insert, Finset.mem_singleton] at hi₀_mem
    rcases hi₀_mem with h | h | h | h | h | h
    · exact ⟨0, Or.inl rfl, by rw [add_zero, h]; norm_num⟩
    · exact ⟨1 / 2, Or.inr rfl, by rw [← Int.fract_fract_add, h]; norm_num [Int.fract]⟩
    · exact ⟨0, Or.inl rfl, by rw [add_zero, h]; norm_num⟩
    · exact ⟨1 / 2, Or.inr rfl, by rw [← Int.fract_fract_add, h]; norm_num [Int.fract]⟩
    · exact ⟨0, Or.inl rfl, by rw [add_zero, h]; norm_num⟩
    · exact ⟨1 / 2, Or.inr rfl, by rw [← Int.fract_fract_add, h]; norm_num [Int.fract]⟩
  let θ' : I → ℚ := fun i ↦ θ i + δ; let c := Int.fract (θ' i₀)
  have hθ'_age : sym2Age θ' = sym2Age θ := by
    rcases hδ_val with rfl | rfl
    · simp [θ']
    · exact sym2Age_add_half θ
  have hc_small : c ∈ smallCyclotomicFracts := by
    simp only [smallCyclotomicFracts, Finset.mem_insert, Finset.mem_singleton]
    rcases hc_mem with h | h | h <;> change c = _ at h <;> simp [h]
  have hother_zero : ∀ j : I, j ≠ i₀ → Int.fract (θ' j) = 0 := fun j hj ↦ by
    have hj0h : Int.fract (θ' j) = 0 ∨ Int.fract (θ' j) = 1 / 2 := by
      change Int.fract (θ j + δ) = 0 ∨ Int.fract (θ j + δ) = 1 / 2
      rw [← Int.fract_fract_add (θ j) δ]
      rcases hother_0h j hj with h0 | hh <;> rcases hδ_val with rfl | rfl <;>
        [left; right; right; left] <;>
          first | (rw [h0]; norm_num [Int.fract]) | (rw [hh]; norm_num [Int.fract])
    refine hj0h.resolve_right fun hh ↦ ?_
    obtain ⟨i₂, h20, h21⟩ := exists_third hj.symm (by omega)
    have h3 := three_point_sym2Age_le (θ := θ') hj.symm h20.symm h21.symm
    have hpair_ge : 1 ≤ Int.fract (θ' i₀ + θ' i₀) + Int.fract (θ' i₀ + θ' j) +
        Int.fract (θ' j + θ' j) := by
      rw [← Int.fract_fract_add_fract (θ' i₀), ← Int.fract_fract_add_fract (θ' i₀),
        ← Int.fract_fract_add_fract (θ' j), hh]
      rcases hc_mem with h | h | h <;>
        (rw [show Int.fract (θ' i₀) = _ from h]; norm_num [Int.fract])
    have hpos := zero_lt_fract_add_add_fract_double hc_small (θ' i₂)
    rw [Int.fract_fract_add (θ' i₀) (θ' i₂)] at hpos; linarith [Int.fract_nonneg (θ' j + θ' i₂)]
  obtain ⟨n, hn_eq⟩ : ∃ n, Fintype.card I = n + 1 := ⟨Fintype.card I - 1, by omega⟩
  obtain ⟨e_fin, he0, he_succ⟩ := exists_equiv_fin_of_card_eq_succ i₀ hn_eq
  have hage : sym2Age θ' = ((n : ℚ) + 2) * c := by
    rw [← sym2Age_comp_equiv e_fin θ',
      show sym2Age (θ' ∘ e_fin) = sym2Age (Fin.cases c (fun _ : Fin n ↦ (0 : ℚ))) from
        sym2Age_congr_fract fun r ↦ by
          induction r using Fin.cases with
          | zero =>
            change Int.fract (θ' (e_fin 0)) = Int.fract c; rw [he0]; exact (Int.fract_fract _).symm
          | succ r' =>
            change Int.fract (θ' (e_fin r'.succ)) = Int.fract 0
            rw [hother_zero (e_fin r'.succ) (he_succ r'), Int.fract_zero],
      sym2Age_fin_cases_const (Int.fract_nonneg _) (by
        rcases hc_mem with h | h | h <;> change c = _ at h <;> linarith)]
  have hcast : ((n : ℚ) + 2) = (Fintype.card I : ℚ) + 1 := by
    have : (Fintype.card I : ℚ) = (n : ℚ) + 1 := by exact_mod_cast hn_eq
    linarith
  exact ⟨δ, hδ_val, i₀, hc_mem, hother_zero, by rw [← hθ'_age, hage, hcast]⟩

/-- Strict genus-six terminal threshold: every crystallographic phase family with
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) \ne 0$ and $\lvert I \rvert \ge 6$ satisfies
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) > 1$. -/
theorem one_lt_sym2Age_of_isCrystallographicPhase {I : Type u} [Fintype I] {θ : I → ℚ}
    (hθ : IsCrystallographicPhase θ) (hne : sym2Age θ ≠ 0) (hg : 6 ≤ Fintype.card I) :
    1 < sym2Age θ := by
  by_contra hle; push Not at hle
  obtain ⟨_, _, _, hc, _, hage⟩ := unique_smallCyclotomic_of_sym2Age_le_one hθ hne (by omega) hle
  have : (6 : ℚ) ≤ Fintype.card I := by exact_mod_cast hg
  rcases hc with h | h | h <;> rw [h] at hage <;> linarith

/-- Exact genus-$5$ crepant equality: for a crystallographic phase family on a $5$-element set,
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) = 1$ iff up to a shift $\delta \in \{0, \frac{1}{2}\}$ and
a bijection $e : \mathrm{Fin}\,5 \xrightarrow{\sim} I$, the shifted fractional parts equal
`eisensteinPhase 4`. -/
theorem sym2Age_eq_one_iff_of_card_eq_five {I : Type u} [Fintype I] {θ : I → ℚ}
    (hθ : IsCrystallographicPhase θ) (h5 : Fintype.card I = 5) :
    sym2Age θ = 1 ↔
      ∃ δ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧
        ∃ e : Fin 5 ≃ I, ∀ r : Fin 5, Int.fract (θ (e r) + δ) = eisensteinPhase 4 r := by
  constructor
  · intro h1
    obtain ⟨δ, hδ, i₀, hc, hzero, hage⟩ :=
      unique_smallCyclotomic_of_sym2Age_le_one hθ (by rw [h1]; norm_num) (by omega) h1.le
    rw [h1, (by exact_mod_cast h5 : (Fintype.card I : ℚ) = 5)] at hage
    have hc6 : Int.fract (θ i₀ + δ) = 1 / 6 := by
      rcases hc with h | h | h <;> rw [h] at hage <;> linarith
    obtain ⟨e, he0, he_succ⟩ := exists_equiv_fin_of_card_eq_succ i₀ h5
    refine ⟨δ, hδ, e, fun r ↦ ?_⟩
    induction r using Fin.cases with
    | zero => rw [he0, hc6, eisensteinPhase_zero]
    | succ r' => rw [hzero (e r'.succ) (he_succ r'), eisensteinPhase_succ]
  · rintro ⟨δ, hδ, e, heq⟩
    have hshift0 : sym2Age (fun r : Fin 5 ↦ θ (e r) + δ) = sym2Age (θ ∘ e) := by
      rcases hδ with rfl | rfl
      · simp; rfl
      · exact sym2Age_add_half (θ ∘ e)
    rw [← sym2Age_comp_equiv e θ, ← hshift0,
      show sym2Age (fun r : Fin 5 ↦ θ (e r) + δ) = sym2Age (eisensteinPhase 4) from
        sym2Age_congr_fract fun r ↦ by
          rw [heq r]; induction r using Fin.cases with
          | zero => rw [eisensteinPhase_zero]; norm_num [Int.fract]
          | succ _ => rw [eisensteinPhase_succ, Int.fract_zero],
      sym2Age_eisensteinPhase]; norm_num

end TerminalAndEquality

section GaloisScaling

private lemma fract_natCast_mul_eq (a : ℕ) (x : ℚ) :
    Int.fract ((a : ℚ) * x) = Int.fract ((a : ℚ) * Int.fract x) := by
  conv_lhs => rw [show x = (⌊x⌋ : ℚ) + Int.fract x by rw [Int.fract]; ring, mul_add]
  rw [show (a : ℚ) * (⌊x⌋ : ℚ) = (((a : ℤ) * ⌊x⌋ : ℤ) : ℚ) by push_cast; rfl,
    Int.fract_intCast_add]

private lemma rat_num_cast_eq_natAbs {q : ℚ} (hq : 0 ≤ q) :
    (q.num : ℚ) = (q.num.natAbs : ℚ) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]

private lemma den_eq_of_eq_div_of_coprime {q : ℚ} {m d : ℕ} (hq0 : 0 ≤ q) (hd : 0 < d)
    (hcop : Nat.Coprime m d) (heq : q = (m : ℚ) / d) : q.den = d := by
  have hq : (q.num.natAbs : ℚ) / q.den = (m : ℚ) / d := by
    rw [← rat_num_cast_eq_natAbs hq0, Rat.num_div_den, heq]
  have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have : (d : ℚ) ≠ 0 := by positivity
  field_simp at hq
  have hmul : q.num.natAbs * d = q.den * m := by exact_mod_cast hq
  exact Nat.dvd_antisymm (q.reduced.symm.dvd_of_dvd_mul_left ⟨m, by linarith⟩)
    (hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩)

private lemma fract_mul_half_of_coprime_two {a : ℕ} (hcop : Nat.Coprime a 2) :
    Int.fract ((a : ℚ) * (1 / 2)) = 1 / 2 := by
  obtain ⟨m, rfl⟩ : Odd a := Nat.not_even_iff_odd.mp fun ⟨u, hu⟩ ↦ by
    have hg : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd ⟨u, by omega⟩ dvd_rfl; rw [hcop] at hg; omega
  rw [show ((2 * m + 1 : ℕ) : ℚ) * (1 / 2) = ((m : ℤ) : ℚ) + 1 / 2 by push_cast; ring,
    Int.fract_intCast_add]; norm_num [Int.fract]

/-- Multiplying a cyclotomic CM half-block of order $d$ by $a \in \mathbb{N}$ coprime to $d$
preserves the cyclotomic CM half-block property of order $d$. -/
theorem IsCyclotomicHalfBlock.mul_coprime {J : Type*} [Fintype J] {d a : ℕ} {θ : J → ℚ}
    (hθ : IsCyclotomicHalfBlock d θ) (hcop : Nat.Coprime a d) :
    IsCyclotomicHalfBlock d (fun j ↦ (a : ℚ) * θ j) := by
  rcases isCyclotomicHalfBlock_iff.mp hθ with ⟨hd3, hcard, k, hk_prop, hk_pair⟩
  rw [isCyclotomicHalfBlock_iff]
  refine ⟨hd3, hcard, fun j ↦ (a * k j) % d, fun j ↦ ?_,
    fun i j hij ↦ ⟨fun heq ↦ ?_, fun hsum ↦ ?_⟩⟩
  · have hcop_mod : Nat.Coprime ((a * k j) % d) d := by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop.mul_left (hk_prop j).2.2.1
    refine ⟨?_, Nat.mod_lt _ (by omega), hcop_mod, ?_⟩
    · by_contra h0; dsimp only at h0
      rw [(by omega : (a * k j) % d = 0), Nat.coprime_zero_left] at hcop_mod; omega
    · rw [fract_natCast_mul_eq, (hk_prop j).2.2.2, ← mul_div_assoc, ← Nat.cast_mul,
        Int.fract_div_natCast_eq_div_natCast_mod]
  · dsimp only at heq
    have hcancel := Nat.ModEq.cancel_left_of_coprime hcop.symm (heq : a * k i ≡ a * k j [MOD d])
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hk_prop i).2.1, Nat.mod_eq_of_lt (hk_prop j).2.1] at hcancel
    exact (hk_pair i j hij).1 hcancel
  · dsimp only at hsum
    obtain ⟨q, hq⟩ := hcop.symm.dvd_of_dvd_mul_left
      (Nat.dvd_of_mod_eq_zero (by rw [mul_add, Nat.add_mod, hsum, Nat.mod_self]))
    have := (hk_prop i).1; have := (hk_prop i).2.1; have := (hk_prop j).1; have := (hk_prop j).2.1
    have hq1 : q = 1 := by nlinarith
    exact (hk_pair i j hij).2 (by rw [hq, hq1, mul_one])

/-- Multiplying a crystallographic phase family by $a \in \mathbb{N}$ coprime to every reduced
denominator $(\{\theta(i)\}).\mathrm{den}$ preserves the crystallographic property. -/
theorem IsCrystallographicPhase.mul_coprime {I : Type u} [Fintype I] {a : ℕ} {θ : I → ℚ}
    (hθ : IsCrystallographicPhase θ) (hcop : ∀ i : I, Nat.Coprime a (Int.fract (θ i)).den) :
    IsCrystallographicPhase (fun i ↦ (a : ℚ) * θ i) := by
  induction hθ with
  | empty _ => exact IsCrystallographicPhase.empty _
  | halfIntSingleton θ h0 =>
    refine IsCrystallographicPhase.halfIntSingleton _ ?_
    rcases h0 with hzero | hhalf
    · exact Or.inl (by rw [fract_natCast_mul_eq, hzero, mul_zero, Int.fract_zero])
    · have hden2 : (1 / 2 : ℚ).den = 2 := den_eq_of_eq_div_of_coprime (m := 1) (d := 2)
        (by norm_num) (by omega) (by decide) (by norm_num)
      rw [fract_natCast_mul_eq, hhalf]
      exact Or.inr <| fract_mul_half_of_coprime_two <|
        by have hc := hcop default; rwa [hhalf, hden2] at hc
  | @cyclotomicBlock J _ d θ hcyc =>
    rcases isCyclotomicHalfBlock_iff.mp hcyc with ⟨hd3, hcard, k, hk_prop, _⟩
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp
      (by have := Nat.totient_pos.mpr (by omega : 0 < d); omega : 0 < Fintype.card J)
    have hden : (Int.fract (θ j₀)).den = d := den_eq_of_eq_div_of_coprime (Int.fract_nonneg _)
      (by omega) (hk_prop j₀).2.2.1 (hk_prop j₀).2.2.2
    exact IsCrystallographicPhase.cyclotomicBlock (hcyc.mul_coprime (hden ▸ hcop j₀))
  | @sumElim _ _ _ _ θ₁ θ₂ _ _ ih₁ ih₂ =>
    rw [show (fun x ↦ (a : ℚ) * Sum.elim θ₁ θ₂ x) =
        Sum.elim (fun i₁ ↦ (a : ℚ) * θ₁ i₁) (fun i₂ ↦ (a : ℚ) * θ₂ i₂) by
          ext x; rcases x with i₁ | i₂ <;> rfl]
    exact IsCrystallographicPhase.sumElim (ih₁ fun i₁ ↦ hcop (Sum.inl i₁))
      (ih₂ fun i₂ ↦ hcop (Sum.inr i₂))
  | @compEquiv _ _ _ _ e θ _ ih =>
    exact IsCrystallographicPhase.compEquiv e (ih fun i ↦ by simpa using hcop (e.symm i))

private lemma rat_eq_of_fract_mul_eq_div_two {q : ℚ} {a k : ℕ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcop : Nat.Coprime a q.den) (hfq : Int.fract ((a : ℚ) * q) = (k : ℚ) / 2) :
    q = (k : ℚ) / 2 := by
  let z : ℕ := Int.toNat ⌊(a : ℚ) * q⌋
  have hzc : (z : ℚ) = (⌊(a : ℚ) * q⌋ : ℚ) := by
    rw [← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg a) hq0))]
  have hz_eq : (a : ℚ) * q = (z : ℚ) + (k : ℚ) / 2 := by rw [Int.fract] at hfq; linarith
  have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq := Rat.num_div_den q; rw [rat_num_cast_eq_natAbs hq0] at hq
  rw [← hq] at hz_eq; field_simp at hz_eq
  have hmul : 2 * (a * q.num.natAbs) = (2 * z + k) * q.den := by
    exact_mod_cast (by push_cast; linarith :
      ((2 * (a * q.num.natAbs) : ℕ) : ℚ) = (((2 * z + k) * q.den : ℕ) : ℚ))
  have hden_dvd2 : q.den ∣ 2 :=
    (hcop.symm.mul_right q.reduced.symm).dvd_of_dvd_mul_right ⟨2 * z + k, by linarith⟩
  have hlt : q.num.natAbs < q.den := by
    exact_mod_cast (div_lt_one (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)).mp (hq.symm ▸ hq1)
  have := q.den_pos
  rcases (by have := Nat.le_of_dvd (by omega) hden_dvd2; omega : q.den = 1 ∨ q.den = 2) with
    h1 | h2
  · have hq0' : q = 0 := by rw [← hq, (by omega : q.num.natAbs = 0), Nat.cast_zero, zero_div]
    rw [hq0'] at hfq ⊢; simpa using hfq
  · have hne0 : q.num.natAbs ≠ 0 := fun h0' ↦ by
      have := q.reduced; rw [h0', h2] at this; norm_num at this
    have hq_half : q = 1 / 2 := by rw [← hq, (by omega : q.num.natAbs = 1), h2]; norm_num
    rw [hq_half] at hfq ⊢; rw [h2] at hcop
    exact (fract_mul_half_of_coprime_two hcop).symm.trans hfq

/-- Non-vanishing of the symmetric-square deformation age is preserved under multiplication by $a$
coprime to every reduced denominator $(\{\theta(i)\}).\mathrm{den}$. -/
theorem sym2Age_mul_ne_zero_of_coprime {I : Type*} [Fintype I] {a : ℕ} {θ : I → ℚ}
    (hcop : ∀ i : I, Nat.Coprime a (Int.fract (θ i)).den) (hne : sym2Age θ ≠ 0) :
    sym2Age (fun i ↦ (a : ℚ) * θ i) ≠ 0 := fun h0 ↦
  hne <| (sym2Age_eq_zero_iff θ).mpr <| match (sym2Age_eq_zero_iff _).mp h0 with
    | Or.inl hall0 => Or.inl fun i ↦ by
        simpa using rat_eq_of_fract_mul_eq_div_two (k := 0) (Int.fract_nonneg _)
          (Int.fract_lt_one _) (hcop i) (by rw [← fract_natCast_mul_eq, hall0 i]; norm_num)
    | Or.inr hallh => Or.inr fun i ↦ by
        simpa using rat_eq_of_fract_mul_eq_div_two (k := 1) (Int.fract_nonneg _)
          (Int.fract_lt_one _) (hcop i) (by rw [← fract_natCast_mul_eq, hallh i]; norm_num)

/-- Galois-conjugate canonical bound ($\lvert I \rvert \ge 5$):
$\mathrm{age}_{\mathrm{Sym}^2}(a\theta) \ge 1$ when $a$ is coprime to every
$(\{\theta(i)\}).\mathrm{den}$. -/
theorem one_le_sym2Age_mul_of_isCrystallographicPhase {I : Type u} [Fintype I] {a : ℕ}
    {θ : I → ℚ} (hθ : IsCrystallographicPhase θ)
    (hcop : ∀ i : I, Nat.Coprime a (Int.fract (θ i)).den) (hne : sym2Age θ ≠ 0)
    (hg : 5 ≤ Fintype.card I) : 1 ≤ sym2Age (fun i ↦ (a : ℚ) * θ i) :=
  one_le_sym2Age_of_isCrystallographicPhase (hθ.mul_coprime hcop)
    (sym2Age_mul_ne_zero_of_coprime hcop hne) hg

/-- Galois-conjugate terminal bound ($\lvert I \rvert \ge 6$):
$\mathrm{age}_{\mathrm{Sym}^2}(a\theta) > 1$ when $a$ is coprime to every
$(\{\theta(i)\}).\mathrm{den}$. -/
theorem one_lt_sym2Age_mul_of_isCrystallographicPhase {I : Type u} [Fintype I] {a : ℕ}
    {θ : I → ℚ} (hθ : IsCrystallographicPhase θ)
    (hcop : ∀ i : I, Nat.Coprime a (Int.fract (θ i)).den) (hne : sym2Age θ ≠ 0)
    (hg : 6 ≤ Fintype.card I) : 1 < sym2Age (fun i ↦ (a : ℚ) * θ i) :=
  one_lt_sym2Age_of_isCrystallographicPhase (hθ.mul_coprime hcop)
    (sym2Age_mul_ne_zero_of_coprime hcop hne) hg

end GaloisScaling

section Witnesses

private def finSuccEquivSum (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := by induction i using Fin.cases <;> rfl
  right_inv
    | Sum.inl a => by fin_cases a; rfl
    | Sum.inr _ => rfl

private lemma isCrystallographicPhase_zero_fin :
    ∀ n : ℕ, IsCrystallographicPhase (0 : Fin n → ℚ)
  | 0 => IsCrystallographicPhase.empty _
  | n + 1 => by
    have hcomp := IsCrystallographicPhase.compEquiv (finSuccEquivSum n)
      (IsCrystallographicPhase.sumElim
        (IsCrystallographicPhase.halfIntSingleton (0 : Fin 1 → ℚ) (Or.inl (by simp)))
        (isCrystallographicPhase_zero_fin n))
    rwa [show Sum.elim (0 : Fin 1 → ℚ) (0 : Fin n → ℚ) ∘ finSuccEquivSum n = 0 by
      ext i; induction i using Fin.cases <;> rfl] at hcomp

private lemma isCrystallographicPhase_eisensteinPhase (n : ℕ) :
    IsCrystallographicPhase (eisensteinPhase n) := by
  have hcyc : IsCyclotomicHalfBlock 6 (fun _ : Fin 1 ↦ (1 / 6 : ℚ)) :=
    isCyclotomicHalfBlock_iff.mpr ⟨by omega, by decide, fun _ ↦ 1, fun _ ↦
      ⟨le_rfl, (by decide : 1 < 6), Nat.coprime_one_left 6, by norm_num [Int.fract]⟩,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hcomp := IsCrystallographicPhase.compEquiv (finSuccEquivSum n)
    (IsCrystallographicPhase.sumElim (IsCrystallographicPhase.cyclotomicBlock hcyc)
      (isCrystallographicPhase_zero_fin n))
  rwa [show Sum.elim (fun _ : Fin 1 ↦ (1 / 6 : ℚ)) (0 : Fin n → ℚ) ∘ finSuccEquivSum n =
      eisensteinPhase n by ext i; induction i using Fin.cases <;> simp [finSuccEquivSum]] at hcomp

/-- Sharpness witness in genus $5$: `eisensteinPhase 4` has symmetric-square age equal to $1$. -/
theorem exists_isCrystallographicPhase_sym2Age_eq_one :
    ∃ θ : Fin 5 → ℚ, IsCrystallographicPhase θ ∧ sym2Age θ ≠ 0 ∧ sym2Age θ = 1 :=
  ⟨eisensteinPhase 4, isCrystallographicPhase_eisensteinPhase 4,
    by rw [sym2Age_eisensteinPhase]; norm_num, by rw [sym2Age_eisensteinPhase]; norm_num⟩

/-- Non-vacuity witness in genus $6$: `eisensteinPhase 5` has age $\frac{7}{6} > 1$. -/
theorem exists_isCrystallographicPhase_one_lt_sym2Age :
    ∃ θ : Fin 6 → ℚ, IsCrystallographicPhase θ ∧ sym2Age θ ≠ 0 ∧ 1 < sym2Age θ :=
  ⟨eisensteinPhase 5, isCrystallographicPhase_eisensteinPhase 5,
    by rw [sym2Age_eisensteinPhase]; norm_num, by rw [sym2Age_eisensteinPhase]; norm_num⟩

end Witnesses

end TauCeti.AlgebraicGeometry.AbelianVariety
