module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import PaperLib.Combinatorics.Configuration.BezoutLines

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Configuration.PolynomialPartitioning

/-!
# Szemerédi–Trotter `k`-Rich Points Bound in 2D and 3D

Proves the Szemerédi–Trotter upper bound on the number of `k`-rich points determined by a finite
family of affine lines in `ℝ²` and (via a generic quadratic projection `π_t : ℝ³ → ℝ²`) in `ℝ³`,
directly from 2D polynomial partitioning and Bézout line bounds under standard Lean axioms.

## Main definitions

No new public definitions are introduced; theorems are stated directly for finite point sets and
affine line families (`PaperLib.Configuration.IsAffineLine`).

## Main results

- `PaperLib.Configuration.card_richPoints2D_le`: for `2 ≤ k`, any finite set `S ⊆ ℝ²` of points
  each incident to at least `k` lines of a finite family `L` of affine lines in `ℝ²` satisfies
  `|S| ≤ 2000000 * (|L|² / k³ + |L| / k)`.
- `PaperLib.Configuration.card_richPoints3D_st`: the same upper bound for finite point sets and
  affine line families in `ℝ³`, proved by generic quadratic projection to `ℝ²`.

## References

- E. Szemerédi and W. T. Trotter Jr., *Extremal problems in discrete geometry*,
  Combinatorica **3** (1983), no. 3–4, 381–392.
- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. (2) **181** (2015), no. 1, 155–190.
- L. Guth, *Polynomial Methods in Combinatorics*, Univ. Lecture Ser. **64**, AMS, 2016.
-/

public section

namespace PaperLib.Configuration

open Finset

/-! ### Part 1: Elementary Affine-Line Intersection and Cauchy–Schwarz Bound -/

/-- If `a² ≤ b²` and `0 ≤ b`, then `a ≤ b`. -/
private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : 0 < a - b := sub_pos.mpr hlt
  have h2 : 0 < a + b := by linarith
  have h3 : 0 < (a - b) * (a + b) := mul_pos h1 h2
  nlinarith

/-- Two distinct affine lines in `ℝ^d` intersect in at most one point. -/
private lemma eq_of_mem_affineLine_ne {d : ℕ} {ℓ₁ ℓ₂ : Set (Fin d → ℝ)}
    (h₁ : IsAffineLine ℓ₁) (h₂ : IsAffineLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂)
    {x y : Fin d → ℝ} (hx₁ : x ∈ ℓ₁) (hx₂ : x ∈ ℓ₂) (hy₁ : y ∈ ℓ₁) (hy₂ : y ∈ ℓ₂) :
    x = y := by
  by_contra hxy
  have hline : ∀ {ℓ : Set (Fin d → ℝ)}, IsAffineLine ℓ → x ∈ ℓ → y ∈ ℓ →
      ℓ = {z | ∃ s : ℝ, z = x + s • (y - x)} := by
    rintro ℓ ⟨p, v, hv, rfl⟩ ⟨tx, rfl⟩ ⟨ty, rfl⟩
    have htxy : ty - tx ≠ 0 := by
      intro h0
      apply hxy
      have hteq : ty = tx := sub_eq_zero.mp h0
      rw [hteq]
    have hdiff : p + ty • v - (p + tx • v) = (ty - tx) • v := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(t - tx) / (ty - tx), ?_⟩
      rw [hdiff, smul_smul, div_mul_cancel₀ _ htxy]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rintro ⟨s, rfl⟩
      refine ⟨tx + s * (ty - tx), ?_⟩
      rw [hdiff, smul_smul]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  exact hne ((hline h₁ hx₁ hy₁).trans (hline h₂ hx₂ hy₂).symm)

/-- Elementary real Cauchy–Schwarz inequality on a finite set. -/
private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      calc ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ j ∈ s, (f i ^ 2 - 2 * f i * f j + f j ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ _j ∈ s, f i ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, f j ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul]
      have : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum s f 2).symm
      rw [this]; ring
    rw [hmid]; ring
  linarith

/-- Trivial Cauchy–Schwarz incidence bound: if any two distinct lines in `L` meet in at most one
point, then `I(S, L) ≤ |L| + |S| * √|L|`. -/
private lemma card_incidences_le_cauchy_schwarz {α : Type*}
    (S : Finset α) (L : Finset (Set α))
    (hinter : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∀ x y,
      x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y)
    [∀ p : α, DecidablePred fun ℓ : Set α ↦ p ∈ ℓ] :
    ((∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card : ℕ) : ℝ) ≤
      (L.card : ℝ) + (S.card : ℝ) * Real.sqrt (L.card : ℝ) := by
  classical
  let I : ℕ := ∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card
  have hI_swap : I = ∑ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card := by
    simp only [I, Finset.card_filter]
    rw [Finset.sum_comm]
  have hdisj : Set.PairwiseDisjoint (L : Set (Set α))
      (fun ℓ ↦ (S.filter fun p ↦ p ∈ ℓ).offDiag) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    rcases Finset.mem_offDiag.mp hpq₁ with ⟨hp₁, hq₁, hpqne⟩
    rcases Finset.mem_offDiag.mp hpq₂ with ⟨hp₂, hq₂, _⟩
    exact hpqne (hinter ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne pq.1 pq.2
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
      (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2)
  have hbiUnion_sub : L.biUnion (fun ℓ ↦ (S.filter fun p ↦ p ∈ ℓ).offDiag) ⊆ S.offDiag := by
    intro pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨ℓ, _, hmem⟩
    rcases Finset.mem_offDiag.mp hmem with ⟨hp, hq, hne⟩
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hoff_sum : ∑ ℓ ∈ L, ((S.filter fun p ↦ p ∈ ℓ).offDiag).card ≤ S.card ^ 2 := by
    rw [← Finset.card_biUnion hdisj]
    calc (L.biUnion fun ℓ ↦ (S.filter fun p ↦ p ∈ ℓ).offDiag).card
        ≤ S.offDiag.card := Finset.card_le_card hbiUnion_sub
      _ = S.card * S.card - S.card := Finset.offDiag_card S
      _ ≤ S.card ^ 2 := by rw [sq]; exact Nat.sub_le _ _
  have hsq_sum : ∑ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card ^ 2 ≤ I + S.card ^ 2 := by
    have hterm : ∀ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card ^ 2 ≤
        (S.filter fun p ↦ p ∈ ℓ).card + ((S.filter fun p ↦ p ∈ ℓ).offDiag).card := by
      intro ℓ _
      rw [Finset.offDiag_card, sq]
      omega
    calc ∑ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card ^ 2
        ≤ ∑ ℓ ∈ L, ((S.filter fun p ↦ p ∈ ℓ).card + ((S.filter fun p ↦ p ∈ ℓ).offDiag).card) :=
          Finset.sum_le_sum hterm
      _ = (∑ ℓ ∈ L, (S.filter fun p ↦ p ∈ ℓ).card) +
            ∑ ℓ ∈ L, ((S.filter fun p ↦ p ∈ ℓ).offDiag).card := Finset.sum_add_distrib
      _ ≤ I + S.card ^ 2 := by rw [← hI_swap]; exact Nat.add_le_add_left hoff_sum I
  have hcs : (I : ℝ) ^ 2 ≤ (L.card : ℝ) * ((I : ℝ) + (S.card : ℝ) ^ 2) := by
    have hcs0 := sq_sum_le_card_mul_sum_sq_real L (fun ℓ ↦ ((S.filter fun p ↦ p ∈ ℓ).card : ℝ))
    have hI_cast : (∑ ℓ ∈ L, ((S.filter fun p ↦ p ∈ ℓ).card : ℝ)) = (I : ℝ) := by
      rw [hI_swap]; push_cast; rfl
    have hsq_cast : (∑ ℓ ∈ L, ((S.filter fun p ↦ p ∈ ℓ).card : ℝ) ^ 2) ≤
        (I : ℝ) + (S.card : ℝ) ^ 2 := by
      exact_mod_cast hsq_sum
    rw [hI_cast] at hcs0
    exact hcs0.trans (mul_le_mul_of_nonneg_left hsq_cast (Nat.cast_nonneg _))
  change (I : ℝ) ≤ (L.card : ℝ) + (S.card : ℝ) * Real.sqrt (L.card : ℝ)
  by_contra hlt
  push Not at hlt
  set a : ℝ := (L.card : ℝ)
  set b : ℝ := (S.card : ℝ) * Real.sqrt (L.card : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hb2 : b ^ 2 = a * (S.card : ℝ) ^ 2 := by
    simp only [a, b]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hIpos : 0 < (I : ℝ) := by linarith
  have h1 : (a + b) * (I : ℝ) < (I : ℝ) ^ 2 := by nlinarith
  have h2 : b ^ 2 ≤ b * (I : ℝ) := by nlinarith
  nlinarith

/-! ### Part 2: 2D Szemerédi–Trotter `k`-Rich Points Bound -/

/-- Total degree of a `Finset` product of nonzero multivariate polynomials equals the sum of their
total degrees, and the product is nonzero. -/
private lemma totalDegree_finset_prod_ne_zero {d : ℕ} {ι : Type*}
    (s : Finset ι) (F : ι → MvPolynomial (Fin d) ℝ) (hne : ∀ i ∈ s, F i ≠ 0) :
    (∏ i ∈ s, F i).totalDegree = ∑ i ∈ s, (F i).totalDegree ∧ (∏ i ∈ s, F i) ≠ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.totalDegree_one]
  | insert a t ha ih =>
      have ha_ne : F a ≠ 0 := hne a (Finset.mem_insert_self a t)
      have ht_ne : ∀ i ∈ t, F i ≠ 0 := fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
      rcases ih ht_ne with ⟨hdeg, hprod⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.prod_insert ha, Finset.sum_insert ha,
          MvPolynomial.totalDegree_mul_of_isDomain ha_ne hprod, hdeg]
      · rw [Finset.prod_insert ha]
        exact mul_ne_zero ha_ne hprod

/-- **2D Szemerédi–Trotter `k`-Rich Points Bound**: for `2 ≤ k`, any finite set `S ⊆ ℝ²` of
points each lying on at least `k` lines of a finite family `L` of affine lines in `ℝ²` satisfies
`|S| ≤ 2000000 * (|L|² / k³ + |L| / k)`. -/
theorem card_richPoints2D_le (S : Finset (Fin 2 → ℝ)) (L : Finset (Set (Fin 2 → ℝ)))
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ) {k : ℕ} (hk : 2 ≤ k)
    [∀ p : Fin 2 → ℝ, DecidablePred fun ℓ : Set (Fin 2 → ℝ) ↦ p ∈ ℓ]
    (hrich : ∀ p ∈ S, k ≤ (L.filter fun ℓ ↦ p ∈ ℓ).card) :
    (S.card : ℝ) ≤
      2000000 * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  have hinter : ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → ∀ x y,
      x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y :=
    fun ℓ₁ h₁ ℓ₂ h₂ hne _ _ hx₁ hx₂ hy₁ hy₂ ↦
      eq_of_mem_affineLine_ne (hL ℓ₁ h₁) (hL ℓ₂ h₂) hne hx₁ hx₂ hy₁ hy₂
  let m : ℝ := (S.card : ℝ)
  let n : ℝ := (L.card : ℝ)
  let kr : ℝ := (k : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hkr2 : (2 : ℝ) ≤ kr := Nat.ofNat_le_cast.mpr hk
  have hkr_pos : 0 < kr := by linarith
  by_cases hreg1 : 4 * n ≤ kr ^ 2
  · -- Regime 1 (`4 * |L| ≤ k²`): trivial Cauchy–Schwarz gives `|S| ≤ 2 * |L| / k`.
    have hI_lo : kr * m ≤ ((∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card : ℕ) : ℝ) := by
      have hnat : k * S.card ≤ ∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card := by
        calc k * S.card = ∑ _p ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card := Finset.sum_le_sum hrich
      have hcast : ((k * S.card : ℕ) : ℝ) ≤ ((∑ p ∈ S, (L.filter fun ℓ ↦ p ∈ ℓ).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa [m, kr, Nat.cast_mul] using hcast
    have hI_hi := card_incidences_le_cauchy_schwarz S L hinter
    have hsqn : Real.sqrt n ≤ kr / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hm_le : m ≤ 2 * n / kr := by
      have h1 : (kr / 2) * m ≤ n := by nlinarith
      rw [le_div_iff₀ hkr_pos]; linarith
    have hterm_nonneg : 0 ≤ n ^ 2 / kr ^ 3 := by positivity
    have hnk_nonneg : 0 ≤ n / kr := by positivity
    have h2 : 2 * n / kr = 2 * (n / kr) := by ring
    change m ≤ 2000000 * (n ^ 2 / kr ^ 3 + n / kr)
    linarith
  · -- Regime 2 (`k² < 4 * |L|`): 2D polynomial partitioning with `2^r ≈ 12⁴ * |L|² / k⁴`.
    push Not at hreg1
    have hn_pos : 0 < n := by nlinarith
    let T : ℝ := (12 : ℝ) ^ 4 * n ^ 2 / kr ^ 4
    have hT_gt2 : 2 < T := by
      have h1 : kr ^ 4 < 16 * n ^ 2 := by nlinarith
      have hkr4 : 0 < kr ^ 4 := by positivity
      dsimp only [T]
      rw [lt_div_iff₀ hkr4]
      nlinarith
    have hex_r : ∃ r : ℕ, T ≤ ((2 ^ r : ℕ) : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt T
      refine ⟨N, le_trans hN.le ?_⟩
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    let r : ℕ := Nat.find hex_r
    have hr_ge : T ≤ ((2 ^ r : ℕ) : ℝ) := Nat.find_spec hex_r
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero, Nat.cast_one] at hr_ge
      linarith
    have hr_min : ((2 ^ (r - 1) : ℕ) : ℝ) < T := by
      by_contra hle
      push Not at hle
      have := Nat.find_min hex_r (show r - 1 < r by omega)
      exact this hle
    let M : ℝ := ((2 ^ r : ℕ) : ℝ)
    have hM_pos : 0 < M := by positivity
    have hM_ge2 : 2 ≤ M := by linarith
    have hM_le : M ≤ 2 * T := by
      have hpow : (2 ^ r : ℕ) = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ, mul_comm]
      have hM_eq : M = 2 * ((2 ^ (r - 1) : ℕ) : ℝ) := by
        dsimp only [M]; rw [hpow]; push_cast; ring
      linarith
    have hsqrtM_ge1 : 1 ≤ Real.sqrt M := by
      rw [Real.le_sqrt (by norm_num) hM_pos.le]; linarith
    have hsqrtM_le : Real.sqrt M ≤ 288 * n / kr ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hq : 0 ≤ n ^ 2 / kr ^ 4 := by positivity
      have h2T : 2 * T = 41472 * (n ^ 2 / kr ^ 4) := by dsimp only [T]; ring
      have hrhs : (288 * n / kr ^ 2) ^ 2 = 82944 * (n ^ 2 / kr ^ 4) := by ring
      linarith
    -- Apply 2D polynomial partitioning to `S`
    obtain ⟨F, hFne, hFdeg_rpow, hFcell⟩ := polynomial_partitioning_2d r S
    let D : ℕ := ∑ i : Fin r, (F i).totalDegree
    have hD_le : (D : ℝ) ≤ 8 * Real.sqrt M := by
      have hsq : Real.sqrt M = M ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow M
      rw [hsq]
      exact hFdeg_rpow
    -- Split `S` into off-surface points `S_off` and on-surface points `S_on`.
    let cellPt : (Fin r → Bool) → Finset (Fin 2 → ℝ) := fun ε ↦
      S.filter fun x ↦ ∀ i : Fin r,
        if ε i then 0 < MvPolynomial.eval x (F i) else MvPolynomial.eval x (F i) < 0
    let S_off : Finset (Fin 2 → ℝ) :=
      S.filter fun x ↦ ∀ i : Fin r, MvPolynomial.eval x (F i) ≠ 0
    let S_on : Finset (Fin 2 → ℝ) :=
      S.filter fun x ↦ ∃ i : Fin r, MvPolynomial.eval x (F i) = 0
    have hS_split : S.card ≤ S_off.card + S_on.card := by
      calc S.card ≤ (S_off ∪ S_on).card := by
            refine Finset.card_le_card fun x hx ↦ ?_
            rw [Finset.mem_union]
            by_cases hall : ∀ i : Fin r, MvPolynomial.eval x (F i) ≠ 0
            · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hall⟩)
            · push Not at hall
              exact Or.inr (Finset.mem_filter.mpr ⟨hx, hall⟩)
        _ ≤ S_off.card + S_on.card := Finset.card_union_le _ _
    -- Bound `S_off`: cells are pairwise disjoint and cover `S_off`.
    have hcell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r → Bool)) cellPt := by
      intro ε₁ _ ε₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      funext i
      have h1 := (Finset.mem_filter.mp hx₁).2 i
      have h2 := (Finset.mem_filter.mp hx₂).2 i
      cases hε1 : ε₁ i <;> cases hε2 : ε₂ i <;> simp [hε1] at h1 <;> simp [hε2] at h2 <;>
        try rfl
      · linarith
      · linarith
    have hSoff_eq : S_off.card = ∑ ε : Fin r → Bool, (cellPt ε).card := by
      rw [← Finset.card_biUnion hcell_disj]
      congr 1
      ext x
      simp only [S_off, cellPt, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hall⟩
        refine ⟨fun i ↦ decide (0 < MvPolynomial.eval x (F i)), hx, fun i ↦ ?_⟩
        by_cases hpos : 0 < MvPolynomial.eval x (F i)
        · simp [hpos]
        · have hlt : MvPolynomial.eval x (F i) < 0 :=
            lt_of_le_of_ne (not_lt.mp hpos) (hall i)
          simp [hpos, hlt]
      · rintro ⟨ε, hx, hε⟩
        refine ⟨hx, fun i ↦ ?_⟩
        have hi := hε i
        cases h : ε i <;> simp [h] at hi <;> linarith
    -- For each cell `ε`, let `L_cell ε` be the lines of `L` meeting cell `ε`.
    let L_cell : (Fin r → Bool) → Finset (Set (Fin 2 → ℝ)) := fun ε ↦
      L.filter fun ℓ ↦ ∃ x ∈ ℓ, ∀ i : Fin r,
        if ε i then 0 < MvPolynomial.eval x (F i) else MvPolynomial.eval x (F i) < 0
    have hsum_Lcell : (∑ ε : Fin r → Bool, (L_cell ε).card : ℕ) ≤ (D + 1) * L.card := by
      have hswap : ∑ ε : Fin r → Bool, (L_cell ε).card =
          ∑ ℓ ∈ L, (Finset.univ.filter fun ε : Fin r → Bool ↦
            ∃ x ∈ ℓ, ∀ i : Fin r,
              if ε i then 0 < MvPolynomial.eval x (F i)
              else MvPolynomial.eval x (F i) < 0).card := by
        simp only [L_cell, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hswap]
      calc ∑ ℓ ∈ L, (Finset.univ.filter fun ε : Fin r → Bool ↦
              ∃ x ∈ ℓ, ∀ i : Fin r,
                if ε i then 0 < MvPolynomial.eval x (F i) else MvPolynomial.eval x (F i) < 0).card
          ≤ ∑ _ℓ ∈ L, (D + 1) := by
            refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
            by_cases hex : ∃ ε : Fin r → Bool, ∃ x ∈ ℓ, ∀ i : Fin r,
                if ε i then 0 < MvPolynomial.eval x (F i) else MvPolynomial.eval x (F i) < 0
            · rcases hL ℓ hℓ with ⟨p, v, _, rfl⟩
              have hnot : ∀ i : Fin r, ∃ t : ℝ,
                  MvPolynomial.eval (fun j ↦ p j + t * v j) (F i) ≠ 0 := by
                rcases hex with ⟨ε, _, ⟨t, rfl⟩, hε⟩
                intro i
                refine ⟨t, ?_⟩
                have hi := hε i
                have heq : (fun j ↦ p j + t * v j) = p + t • v := by
                  ext j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [heq]
                cases h : ε i <;> simp [h] at hi <;> linarith
              refine card_signCells_met_by_line_le F p v hnot _ fun ε hε ↦ ?_
              rcases (Finset.mem_filter.mp hε).2 with ⟨_, ⟨t, rfl⟩, ht⟩
              refine ⟨t, fun i ↦ ?_⟩
              have heq : (fun j ↦ p j + t * v j) = p + t • v := by
                ext j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [heq]; exact ht i
            · push Not at hex
              have hempty : (Finset.univ.filter fun ε : Fin r → Bool ↦
                  ∃ x ∈ ℓ, ∀ i : Fin r,
                    if ε i then 0 < MvPolynomial.eval x (F i)
                    else MvPolynomial.eval x (F i) < 0) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro ε _ h
                rcases h with ⟨x, hx, hε⟩
                obtain ⟨i, hi⟩ := hex ε x hx
                exact hi (hε i)
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le _
        _ = (D + 1) * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_Lcell_real : ∑ ε : Fin r → Bool, ((L_cell ε).card : ℝ) ≤ 9 * Real.sqrt M * n := by
      have h1 : ∑ ε : Fin r → Bool, ((L_cell ε).card : ℝ) ≤ ((D : ℝ) + 1) * n := by
        have hcast : ((∑ ε : Fin r → Bool, (L_cell ε).card : ℕ) : ℝ) ≤
            (((D + 1) * L.card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsum_Lcell
        simpa [n, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
      have hD1 : (D : ℝ) + 1 ≤ 9 * Real.sqrt M := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hD1 hn0)
    -- Per-cell Cauchy–Schwarz bound on `cellPt ε`.
    have hcell_bound : ∀ ε : Fin r → Bool,
        kr * ((cellPt ε).card : ℝ) ≤
          ((L_cell ε).card : ℝ) + (m / M) * Real.sqrt ((L_cell ε).card : ℝ) := by
      intro ε
      have hcell_le : ((cellPt ε).card : ℝ) ≤ m / M := by
        rw [le_div_iff₀ hM_pos]
        have hnat : (cellPt ε).card * 2 ^ r ≤ S.card := by
          have := hFcell ε
          calc (cellPt ε).card * 2 ^ r ≤ (S.card / 2 ^ r) * 2 ^ r :=
                Nat.mul_le_mul_right _ this
            _ ≤ S.card := Nat.div_mul_le_self _ _
        have hcast : (((cellPt ε).card * 2 ^ r : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hnat
        simpa [m, M, Nat.cast_mul] using hcast
      have hI_lo : kr * ((cellPt ε).card : ℝ) ≤
          ((∑ p ∈ cellPt ε, ((L_cell ε).filter fun ℓ ↦ p ∈ ℓ).card : ℕ) : ℝ) := by
        have hnat : k * (cellPt ε).card ≤
            ∑ p ∈ cellPt ε, ((L_cell ε).filter fun ℓ ↦ p ∈ ℓ).card := by
          calc k * (cellPt ε).card
              = ∑ _p ∈ cellPt ε, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ p ∈ cellPt ε, ((L_cell ε).filter fun ℓ ↦ p ∈ ℓ).card := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
                have hpε := (Finset.mem_filter.mp hp).2
                have hsub : L.filter (fun ℓ ↦ p ∈ ℓ) ⊆ (L_cell ε).filter (fun ℓ ↦ p ∈ ℓ) := by
                  intro ℓ hℓ
                  rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hpℓ⟩
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨hℓL, p, hpℓ, hpε⟩, hpℓ⟩
                exact (hrich p hpS).trans (Finset.card_le_card hsub)
        have hcast : ((k * (cellPt ε).card : ℕ) : ℝ) ≤
            ((∑ p ∈ cellPt ε, ((L_cell ε).filter fun ℓ ↦ p ∈ ℓ).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [kr, Nat.cast_mul] using hcast
      have hinter_ε : ∀ ℓ₁ ∈ L_cell ε, ∀ ℓ₂ ∈ L_cell ε, ℓ₁ ≠ ℓ₂ → ∀ x y,
          x ∈ ℓ₁ → x ∈ ℓ₂ → y ∈ ℓ₁ → y ∈ ℓ₂ → x = y :=
        fun ℓ₁ h₁ ℓ₂ h₂ ↦ hinter ℓ₁ (Finset.mem_filter.mp h₁).1 ℓ₂ (Finset.mem_filter.mp h₂).1
      have hI_hi := card_incidences_le_cauchy_schwarz (cellPt ε) (L_cell ε) hinter_ε
      have hmul := mul_le_mul_of_nonneg_right hcell_le (Real.sqrt_nonneg ((L_cell ε).card : ℝ))
      linarith
    -- Sum per-cell bounds over all `2^r = M` cells and bound `∑ √|L_ε|` via Cauchy–Schwarz.
    let X : ℝ := ∑ ε : Fin r → Bool, Real.sqrt ((L_cell ε).card : ℝ)
    have hX_sq : X ^ 2 ≤ M * (9 * Real.sqrt M * n) := by
      have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (Fin r → Bool))
        (fun ε ↦ Real.sqrt ((L_cell ε).card : ℝ))
      have hcard_univ : ((Finset.univ : Finset (Fin r → Bool)).card : ℝ) = M := by
        simp [M]
      have hsq_eq : ∑ ε : Fin r → Bool, (Real.sqrt ((L_cell ε).card : ℝ)) ^ 2 =
          ∑ ε : Fin r → Bool, ((L_cell ε).card : ℝ) :=
        Finset.sum_congr rfl fun ε _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
      rw [hcard_univ, hsq_eq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hsum_Lcell_real hM_pos.le)
    have hX_le : X ≤ (kr / 4) * M := by
      have h144 : 144 * n ≤ kr ^ 2 * Real.sqrt M := by
        refine le_of_sq_le_sq_nonneg (by positivity) ?_
        have hT_mul : (12 : ℝ) ^ 4 * n ^ 2 ≤ kr ^ 4 * M := by
          have hkr4 : 0 < kr ^ 4 := by positivity
          have := (div_le_iff₀ hkr4).mp hr_ge
          linarith
        have hrhs : (kr ^ 2 * Real.sqrt M) ^ 2 = kr ^ 4 * M := by
          rw [mul_pow, Real.sq_sqrt hM_pos.le]; ring
        rw [hrhs]
        linarith
      have hsq_cmp : M * (9 * Real.sqrt M * n) ≤ ((kr / 4) * M) ^ 2 := by
        have h1 : 144 * n * Real.sqrt M ≤ kr ^ 2 * M := by
          calc 144 * n * Real.sqrt M
              ≤ (kr ^ 2 * Real.sqrt M) * Real.sqrt M :=
                mul_le_mul_of_nonneg_right h144 (Real.sqrt_nonneg M)
            _ = kr ^ 2 * (Real.sqrt M) ^ 2 := by ring
            _ = kr ^ 2 * M := by rw [Real.sq_sqrt hM_pos.le]
        have h2 : M * (144 * n * Real.sqrt M) ≤ M * (kr ^ 2 * M) :=
          mul_le_mul_of_nonneg_left h1 hM_pos.le
        have h3 : M * (9 * Real.sqrt M * n) = (1 / 16 : ℝ) * (M * (144 * n * Real.sqrt M)) := by
          ring
        have h4 : ((kr / 4) * M) ^ 2 = (1 / 16 : ℝ) * (M * (kr ^ 2 * M)) := by ring
        linarith
      exact le_of_sq_le_sq_nonneg (by positivity) (hX_sq.trans hsq_cmp)
    have hSoff_le : (S_off.card : ℝ) ≤ m / 4 + 2592 * (n ^ 2 / kr ^ 3) := by
      have hsum_cells : kr * (S_off.card : ℝ) ≤
          (∑ ε : Fin r → Bool, ((L_cell ε).card : ℝ)) + (m / M) * X := by
        have h1 : kr * (S_off.card : ℝ) = ∑ ε : Fin r → Bool, kr * ((cellPt ε).card : ℝ) := by
          rw [hSoff_eq, ← Finset.mul_sum]; push_cast; rfl
        rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ε _ ↦ hcell_bound ε
      have hmX : (m / M) * X ≤ (kr / 4) * m := by
        calc (m / M) * X ≤ (m / M) * ((kr / 4) * M) :=
              mul_le_mul_of_nonneg_left hX_le (div_nonneg hm0 hM_pos.le)
          _ = (kr / 4) * m := by field_simp
      have h9Mn : 9 * Real.sqrt M * n ≤ 2592 * (n ^ 2 / kr ^ 2) := by
        calc 9 * Real.sqrt M * n
            ≤ 9 * (288 * n / kr ^ 2) * n := by
              nlinarith [mul_le_mul_of_nonneg_right hsqrtM_le hn0]
          _ = 2592 * (n ^ 2 / kr ^ 2) := by ring
      have hkr_Soff : kr * (S_off.card : ℝ) ≤ (kr / 4) * m + 2592 * (n ^ 2 / kr ^ 2) := by
        linarith
      have hdiv : (S_off.card : ℝ) ≤ ((kr / 4) * m + 2592 * (n ^ 2 / kr ^ 2)) / kr :=
        (le_div_iff₀' hkr_pos).mpr hkr_Soff
      have hsimp : ((kr / 4) * m + 2592 * (n ^ 2 / kr ^ 2)) / kr =
          m / 4 + 2592 * (n ^ 2 / kr ^ 3) := by
        field_simp
      linarith
    -- Bound `S_on` using `f = ∏ i, F i`.
    let f : MvPolynomial (Fin 2) ℝ := ∏ i : Fin r, F i
    have hf_props := totalDegree_finset_prod_ne_zero Finset.univ F (fun i _ ↦ hFne i)
    have hf_deg : f.totalDegree = D := hf_props.1
    have hf_ne : f ≠ 0 := hf_props.2
    have heval_f : ∀ x : Fin 2 → ℝ,
        MvPolynomial.eval x f = 0 ↔ ∃ i : Fin r, MvPolynomial.eval x (F i) = 0 := by
      intro x
      simp only [f, map_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    let L_on : Finset (Set (Fin 2 → ℝ)) :=
      L.filter fun ℓ ↦ ∀ x ∈ ℓ, MvPolynomial.eval x f = 0
    let L_tr : Finset (Set (Fin 2 → ℝ)) :=
      L.filter fun ℓ ↦ ¬(∀ x ∈ ℓ, MvPolynomial.eval x f = 0)
    have hLon_le : L_on.card ≤ D := by
      rw [← hf_deg]
      exact card_lines_in_zeroSet_2d_le_totalDegree hf_ne
        (fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp hℓ).1)
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
    let S_on_hi : Finset (Fin 2 → ℝ) :=
      S_on.filter fun p ↦ 2 ≤ (L_on.filter fun ℓ ↦ p ∈ ℓ).card
    let S_on_lo : Finset (Fin 2 → ℝ) :=
      S_on.filter fun p ↦ (L_on.filter fun ℓ ↦ p ∈ ℓ).card ≤ 1
    have hSon_split : S_on.card ≤ S_on_hi.card + S_on_lo.card := by
      calc S_on.card ≤ (S_on_hi ∪ S_on_lo).card := by
            refine Finset.card_le_card fun p hp ↦ ?_
            rw [Finset.mem_union]
            by_cases h2 : 2 ≤ (L_on.filter fun ℓ ↦ p ∈ ℓ).card
            · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h2⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨hp, by omega⟩)
        _ ≤ S_on_hi.card + S_on_lo.card := Finset.card_union_le _ _
    -- Points on `≥ 2` lines of `L_on` are uniquely determined by an ordered pair from `L_on`.
    have hSon_hi_nat : S_on_hi.card ≤ D ^ 2 := by
      have hex_pair : ∀ p ∈ S_on_hi, ∃ pq ∈ L_on.offDiag, p ∈ pq.1 ∧ p ∈ pq.2 := by
        intro p hp
        have h2 := (Finset.mem_filter.mp hp).2
        obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (L_on.filter fun ℓ ↦ p ∈ ℓ).card)
        rcases Finset.mem_filter.mp hℓ₁ with ⟨hℓ₁_on, hp₁⟩
        rcases Finset.mem_filter.mp hℓ₂ with ⟨hℓ₂_on, hp₂⟩
        exact ⟨(ℓ₁, ℓ₂), Finset.mem_offDiag.mpr ⟨hℓ₁_on, hℓ₂_on, hne⟩, hp₁, hp₂⟩
      choose g hg_mem hg_inc using hex_pair
      have hg_inj : ∀ p₁ (hp₁ : p₁ ∈ S_on_hi) p₂ (hp₂ : p₂ ∈ S_on_hi),
          g p₁ hp₁ = g p₂ hp₂ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hmem₁ := Finset.mem_offDiag.mp (hg_mem p₁ hp₁)
        have hinc₁ := hg_inc p₁ hp₁
        have hinc₂ := hg_inc p₂ hp₂
        rw [← heq] at hinc₂
        exact hinter (g p₁ hp₁).1 (Finset.mem_filter.mp hmem₁.1).1
          (g p₁ hp₁).2 (Finset.mem_filter.mp hmem₁.2.1).1 hmem₁.2.2
          p₁ p₂ hinc₁.1 hinc₁.2 hinc₂.1 hinc₂.2
      have hcard_le : S_on_hi.card ≤ L_on.offDiag.card := by
        have hattach : S_on_hi.attach.card = S_on_hi.card := Finset.card_attach
        rw [← hattach]
        refine Finset.card_le_card_of_injOn (fun x ↦ g x.1 x.2)
          (fun x _ ↦ hg_mem x.1 x.2) ?_
        intro x _ y _ hxy
        exact Subtype.ext (hg_inj x.1 x.2 y.1 y.2 hxy)
      calc S_on_hi.card ≤ L_on.offDiag.card := hcard_le
        _ = L_on.card * L_on.card - L_on.card := Finset.offDiag_card L_on
        _ ≤ L_on.card ^ 2 := by rw [sq]; exact Nat.sub_le _ _
        _ ≤ D ^ 2 := Nat.pow_le_pow_left hLon_le 2
    have hSon_hi_le : (S_on_hi.card : ℝ) ≤ 1327104 * (n ^ 2 / kr ^ 3) := by
      have h1 : (S_on_hi.card : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hSon_hi_nat
      have hDsq : (D : ℝ) ^ 2 ≤ 64 * M := by
        calc (D : ℝ) ^ 2 ≤ (8 * Real.sqrt M) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 2
          _ = 64 * (Real.sqrt M) ^ 2 := by ring
          _ = 64 * M := by rw [Real.sq_sqrt hM_pos.le]
      have h64M : 64 * M ≤ 1327104 * (n ^ 2 / kr ^ 3) := by
        have hM_bound : 64 * M ≤ (2654208 / kr) * (n ^ 2 / kr ^ 3) := by
          have : 64 * (2 * T) = (2654208 / kr) * (n ^ 2 / kr ^ 3) := by
            dsimp only [T]; field_simp; ring
          linarith
        have hcoeff : 2654208 / kr ≤ 1327104 := by
          rw [div_le_iff₀ hkr_pos]; linarith
        exact hM_bound.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
      exact h1.trans (hDsq.trans h64M)
    -- Points on `≤ 1` line of `L_on` lie on `≥ k - 1 ≥ k / 2` lines of `L_tr`.
    have hSon_lo_le : (S_on_lo.card : ℝ) ≤ 4608 * (n ^ 2 / kr ^ 3) := by
      have htr_inc : ∀ p ∈ S_on_lo, k - 1 ≤ (L_tr.filter fun ℓ ↦ p ∈ ℓ).card := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_on, hle1⟩
        have hpS : p ∈ S := (Finset.mem_filter.mp hp_on).1
        have hcov : L.filter (fun ℓ ↦ p ∈ ℓ) ⊆
            (L_on.filter fun ℓ ↦ p ∈ ℓ) ∪ (L_tr.filter fun ℓ ↦ p ∈ ℓ) := by
          intro ℓ hℓ
          rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hpℓ⟩
          rw [Finset.mem_union]
          by_cases hsub : ∀ x ∈ ℓ, MvPolynomial.eval x f = 0
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓL, hsub⟩, hpℓ⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hℓL, hsub⟩, hpℓ⟩)
        have hsum_le : (L.filter fun ℓ ↦ p ∈ ℓ).card ≤
            (L_on.filter fun ℓ ↦ p ∈ ℓ).card + (L_tr.filter fun ℓ ↦ p ∈ ℓ).card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hkp := hrich p hpS
        omega
      have hnat_bound : (k - 1) * S_on_lo.card ≤ D * L.card := by
        have hlo : (k - 1) * S_on_lo.card ≤
            ∑ p ∈ S_on_lo, (L_tr.filter fun ℓ ↦ p ∈ ℓ).card := by
          calc (k - 1) * S_on_lo.card
              = ∑ _p ∈ S_on_lo, (k - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ p ∈ S_on_lo, (L_tr.filter fun ℓ ↦ p ∈ ℓ).card := Finset.sum_le_sum htr_inc
        have hswap : ∑ p ∈ S_on_lo, (L_tr.filter fun ℓ ↦ p ∈ ℓ).card =
            ∑ ℓ ∈ L_tr, (S_on_lo.filter fun p ↦ p ∈ ℓ).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
        have hhi : ∑ ℓ ∈ L_tr, (S_on_lo.filter fun p ↦ p ∈ ℓ).card ≤ D * L.card := by
          calc ∑ ℓ ∈ L_tr, (S_on_lo.filter fun p ↦ p ∈ ℓ).card
              ≤ ∑ _ℓ ∈ L_tr, D := by
                refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
                rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hnot⟩
                have hsub : S_on_lo.filter (fun p ↦ p ∈ ℓ) ⊆
                    S_on_lo.filter (fun p ↦ p ∈ ℓ ∧ MvPolynomial.eval p f = 0) := by
                  intro p hp
                  rcases Finset.mem_filter.mp hp with ⟨hp_lo, hpℓ⟩
                  have hp_on := (Finset.mem_filter.mp hp_lo).1
                  have hf0 : MvPolynomial.eval p f = 0 :=
                    (heval_f p).mpr (Finset.mem_filter.mp hp_on).2
                  exact Finset.mem_filter.mpr ⟨hp_lo, hpℓ, hf0⟩
                rw [← hf_deg]
                exact (Finset.card_le_card hsub).trans
                  (IsAffineLine.card_filter_zeroSet_le_totalDegree (hL ℓ hℓL) hnot S_on_lo)
            _ = D * L_tr.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ D * L.card := Nat.mul_le_mul_left D (Finset.card_filter_le _ _)
        exact hlo.trans (hswap ▸ hhi)
      have hreal_bound : (kr / 2) * (S_on_lo.card : ℝ) ≤ (D : ℝ) * n := by
        have h1 : ((k - 1 : ℕ) : ℝ) * (S_on_lo.card : ℝ) ≤ (D : ℝ) * n := by
          have hcast : (((k - 1) * S_on_lo.card : ℕ) : ℝ) ≤ ((D * L.card : ℕ) : ℝ) :=
            Nat.cast_le.mpr hnat_bound
          simpa [n, Nat.cast_mul] using hcast
        have hkm1 : kr / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
          have hk1 : ((k - 1 : ℕ) : ℝ) = kr - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          linarith
        exact (mul_le_mul_of_nonneg_right hkm1 (Nat.cast_nonneg _)).trans h1
      have hDn : (D : ℝ) * n ≤ 2304 * (n ^ 2 / kr ^ 2) := by
        calc (D : ℝ) * n ≤ (8 * Real.sqrt M) * n := mul_le_mul_of_nonneg_right hD_le hn0
          _ ≤ (8 * (288 * n / kr ^ 2)) * n := by
              nlinarith [mul_le_mul_of_nonneg_right hsqrtM_le hn0]
          _ = 2304 * (n ^ 2 / kr ^ 2) := by ring
      have hkr_lo : (kr / 2) * (S_on_lo.card : ℝ) ≤ 2304 * (n ^ 2 / kr ^ 2) :=
        hreal_bound.trans hDn
      have hdiv : (S_on_lo.card : ℝ) ≤ (2304 * (n ^ 2 / kr ^ 2)) / (kr / 2) :=
        (le_div_iff₀' (by linarith)).mpr hkr_lo
      have hsimp : (2304 * (n ^ 2 / kr ^ 2)) / (kr / 2) = 4608 * (n ^ 2 / kr ^ 3) := by
        field_simp; ring
      linarith
    -- Combine `S_off`, `S_on_hi`, and `S_on_lo`.
    have hm_sum : m ≤ (S_off.card : ℝ) + (S_on_hi.card : ℝ) + (S_on_lo.card : ℝ) := by
      have hnat : S.card ≤ S_off.card + S_on_hi.card + S_on_lo.card := by omega
      have hcast : (S.card : ℝ) ≤ ((S_off.card + S_on_hi.card + S_on_lo.card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa [m, Nat.cast_add] using hcast
    have hnk_nonneg : 0 ≤ n / kr := div_nonneg hn0 hkr_pos.le
    have hnn : 0 ≤ n ^ 2 / kr ^ 3 := div_nonneg (sq_nonneg n) (pow_nonneg hkr_pos.le 3)
    have hm_34 : (3 / 4 : ℝ) * m ≤ 1334304 * (n ^ 2 / kr ^ 3) := by
      linarith only [hm_sum, hSoff_le, hSon_hi_le, hSon_lo_le]
    change m ≤ 2000000 * (n ^ 2 / kr ^ 3 + n / kr)
    linarith only [hm_34, hnk_nonneg, hnn]

/-! ### Part 3: Generic Quadratic Projection and 3D Szemerédi–Trotter Bound -/

/-- The quadratic projection `π_t : ℝ³ → ℝ²`, `(x₀, x₁, x₂) ↦ (x₀ + t x₂, x₁ + t² x₂)`. -/
private def proj2D (t : ℝ) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![x 0 + t * x 2, x 1 + t ^ 2 * x 2]

private lemma proj2D_add (t : ℝ) (x y : Fin 3 → ℝ) :
    proj2D t (x + y) = proj2D t x + proj2D t y := by
  ext i; fin_cases i <;>
    simp [proj2D, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply] <;> ring

private lemma proj2D_smul (t s : ℝ) (x : Fin 3 → ℝ) :
    proj2D t (s • x) = s • proj2D t x := by
  ext i; fin_cases i <;>
    simp [proj2D, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma proj2D_sub (t : ℝ) (x y : Fin 3 → ℝ) :
    proj2D t (x - y) = proj2D t x - proj2D t y := by
  ext i; fin_cases i <;>
    simp [proj2D, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply] <;> ring

/-- A nonzero quadratic function `t ↦ a + b t + c t²` has at most two real roots. -/
private lemma finite_quad_roots {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ({t : ℝ | a + b * t + c * t ^ 2 = 0}).Finite := by
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hScard
  have h1 : a + b * t₁ + c * t₁ ^ 2 = 0 := hSsub (by simp)
  have h2 : a + b * t₂ + c * t₂ ^ 2 = 0 := hSsub (by simp)
  have h3 : a + b * t₃ + c * t₃ ^ 2 = 0 := hSsub (by simp)
  have h12' : b + c * (t₁ + t₂) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h12) (by linear_combination h1 - h2)
  have h13' : b + c * (t₁ + t₃) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h13) (by linear_combination h1 - h3)
  have hc : c = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h23) (by linear_combination h12' - h13')
  have hb : b = 0 := by linear_combination h12' - (t₁ + t₂) * hc
  have ha : a = 0 := by linear_combination h1 - t₁ * hb - t₁ ^ 2 * hc
  exact h.elim (fun h ↦ h ha) fun h ↦ h.elim (fun h ↦ h hb) fun h ↦ h hc

/-- For any nonzero vector `v ∈ ℝ³`, the set of parameters `t` with `proj2D t v = 0` is finite. -/
private lemma finite_proj2D_eq_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ({t : ℝ | proj2D t v = 0}).Finite := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv; ext i; fin_cases i <;> tauto
  by_cases h0 : v 0 ≠ 0 ∨ v 2 ≠ 0
  · refine (finite_quad_roots (a := v 0) (b := v 2) (c := 0) (by tauto)).subset ?_
    intro t ht
    have h0' := congrFun ht 0
    simp only [proj2D, Matrix.cons_val_zero, Pi.zero_apply] at h0'
    simp only [Set.mem_ofPred_eq]
    linarith
  · push Not at h0
    have h1 : v 1 ≠ 0 := by tauto
    refine (finite_quad_roots (a := v 1) (b := 0) (c := v 2) (Or.inl h1)).subset ?_
    intro t ht
    have h1' := congrFun ht 1
    simp only [proj2D, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1'
    simp only [Set.mem_ofPred_eq]
    linarith

/-- For two linearly independent vectors `u, w ∈ ℝ³`, the set of parameters `t` for which
`proj2D t u` and `proj2D t w` are collinear in `ℝ²` is finite. -/
private lemma finite_proj2D_det_zero {u w : Fin 3 → ℝ}
    (hind : ∀ c : ℝ, u ≠ c • w ∧ w ≠ c • u) :
    ({t : ℝ | proj2D t u 0 * proj2D t w 1 - proj2D t u 1 * proj2D t w 0 = 0}).Finite := by
  let a : ℝ := u 0 * w 1 - u 1 * w 0
  let b : ℝ := u 2 * w 1 - u 1 * w 2
  let c : ℝ := u 0 * w 2 - u 2 * w 0
  have habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨ha, hb, hc⟩
    dsimp only [a, b, c] at ha hb hc
    have hw_ne : w ≠ 0 := fun hw0 ↦ (hind 0).2 (by simp [hw0])
    have hw_coord : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra h; push Not at h; apply hw_ne; ext i; fin_cases i <;> tauto
    rcases hw_coord with hw0 | hw1 | hw2
    · apply (hind (u 0 / w 0)).1
      ext i; fin_cases i
      · change u 0 = (u 0 / w 0) * w 0; exact (div_mul_cancel₀ (u 0) hw0).symm
      · change u 1 = (u 0 / w 0) * w 1; field_simp; linarith
      · change u 2 = (u 0 / w 0) * w 2; field_simp; linarith
    · apply (hind (u 1 / w 1)).1
      ext i; fin_cases i
      · change u 0 = (u 1 / w 1) * w 0; field_simp; linarith
      · change u 1 = (u 1 / w 1) * w 1; exact (div_mul_cancel₀ (u 1) hw1).symm
      · change u 2 = (u 1 / w 1) * w 2; field_simp; linarith
    · apply (hind (u 2 / w 2)).1
      ext i; fin_cases i
      · change u 0 = (u 2 / w 2) * w 0; field_simp; linarith
      · change u 1 = (u 2 / w 2) * w 1; field_simp; linarith
      · change u 2 = (u 2 / w 2) * w 2; exact (div_mul_cancel₀ (u 2) hw2).symm
  refine (finite_quad_roots habc).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq, proj2D, Matrix.cons_val_zero, Matrix.cons_val_one] at ht ⊢
  simp only [a, b, c]
  linarith

/-- For two distinct affine lines `ℓ₁, ℓ₂ ⊆ ℝ³`, only finitely many parameters `t` satisfy
`proj2D t '' ℓ₁ = proj2D t '' ℓ₂`. -/
private lemma finite_proj2D_image_eq {ℓ₁ ℓ₂ : Set (Fin 3 → ℝ)}
    (h₁ : IsAffineLine ℓ₁) (h₂ : IsAffineLine ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    ({t : ℝ | proj2D t '' ℓ₁ = proj2D t '' ℓ₂}).Finite := by
  rcases h₁ with ⟨p₁, v₁, hv₁, rfl⟩
  rcases h₂ with ⟨p₂, v₂, hv₂, rfl⟩
  by_cases hdep : ∃ c : ℝ, v₁ = c • v₂ ∨ v₂ = c • v₁
  · -- Parallel lines: `p₂ - p₁` and `v₁` are linearly independent in `ℝ³`.
    have hind : ∀ c : ℝ, (p₂ - p₁) ≠ c • v₁ ∧ v₁ ≠ c • (p₂ - p₁) := by
      intro c
      have hdir : ∃ μ : ℝ, μ ≠ 0 ∧ v₂ = μ • v₁ := by
        rcases hdep with ⟨a, ha | ha⟩
        · have ha0 : a ≠ 0 := by rintro rfl; exact hv₁ (by simp [ha])
          refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
          rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
        · have ha0 : a ≠ 0 := by rintro rfl; exact hv₂ (by simp [ha])
          exact ⟨a, ha0, ha⟩
      rcases hdir with ⟨μ, hμ, hv2_eq⟩
      have hnot_mem : ∀ s : ℝ, p₂ - p₁ ≠ s • v₁ := by
        intro s hs
        apply hne
        ext x
        simp only [Set.mem_ofPred_eq, hv2_eq]
        constructor
        · rintro ⟨r, rfl⟩
          refine ⟨(r - s) / μ, ?_⟩
          rw [smul_smul, div_mul_cancel₀ _ hμ]
          ext i
          have hsi := congrFun hs i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsi ⊢
          linarith
        · rintro ⟨r, rfl⟩
          refine ⟨s + r * μ, ?_⟩
          ext i
          have hsi := congrFun hs i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsi ⊢
          linarith
      refine ⟨hnot_mem c, fun hv1_eq ↦ ?_⟩
      have hc0 : c ≠ 0 := by rintro rfl; exact hv₁ (by simp [hv1_eq])
      apply hnot_mem c⁻¹
      rw [hv1_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    refine (finite_proj2D_det_zero hind).subset ?_
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    have hp2_mem : proj2D t p₂ ∈ proj2D t '' {x | ∃ s : ℝ, x = p₁ + s • v₁} := by
      rw [ht]
      exact ⟨p₂, ⟨0, by simp⟩, rfl⟩
    rcases hp2_mem with ⟨_, ⟨s, rfl⟩, hs_eq⟩
    rw [proj2D_add, proj2D_smul] at hs_eq
    have hsub : proj2D t (p₂ - p₁) = s • proj2D t v₁ := by
      rw [proj2D_sub, ← hs_eq]; ext i; simp
    rw [hsub]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · -- Non-parallel lines: `v₁` and `v₂` are linearly independent in `ℝ³`.
    push Not at hdep
    refine ((finite_proj2D_det_zero hdep).union (finite_proj2D_eq_zero hv₁)).subset ?_
    intro t ht
    by_cases hv1t : proj2D t v₁ = 0
    · exact Or.inr hv1t
    · left
      simp only [Set.mem_ofPred_eq] at ht ⊢
      have hm0 : proj2D t p₂ ∈ proj2D t '' {x | ∃ s : ℝ, x = p₁ + s • v₁} := by
        rw [ht]; exact ⟨p₂, ⟨0, by simp⟩, rfl⟩
      have hm1 : proj2D t (p₂ + v₂) ∈ proj2D t '' {x | ∃ s : ℝ, x = p₁ + s • v₁} := by
        rw [ht]; exact ⟨p₂ + v₂, ⟨1, by simp⟩, rfl⟩
      rcases hm0 with ⟨_, ⟨s₀, rfl⟩, hs0⟩
      rcases hm1 with ⟨_, ⟨s₁, rfl⟩, hs1⟩
      rw [proj2D_add, proj2D_smul] at hs0 hs1
      rw [proj2D_add] at hs1
      have hv2_eq : proj2D t v₂ = (s₁ - s₀) • proj2D t v₁ := by
        ext i
        have h0i := congrFun hs0 i
        have h1i := congrFun hs1 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0i h1i ⊢
        linarith
      rw [hv2_eq]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- **3D Szemerédi–Trotter `k`-Rich Points Bound**: for `2 ≤ k`, any finite set `S ⊆ ℝ³` of
points each lying on at least `k` lines of a finite family `L` of affine lines in `ℝ³` satisfies
`|S| ≤ 2000000 * (|L|² / k³ + |L| / k)`. -/
theorem card_richPoints3D_st (S : Finset (Fin 3 → ℝ)) (L : Finset (Set (Fin 3 → ℝ)))
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ) {k : ℕ} (hk : 2 ≤ k)
    [∀ p : Fin 3 → ℝ, DecidablePred fun ℓ : Set (Fin 3 → ℝ) ↦ p ∈ ℓ]
    (hrich : ∀ p ∈ S, k ≤ (L.filter fun ℓ ↦ p ∈ ℓ).card) :
    (S.card : ℝ) ≤
      2000000 * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  let badPts : Set ℝ :=
    ⋃ pq ∈ (S.offDiag : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))),
      {t : ℝ | proj2D t (pq.1 - pq.2) = 0}
  let badDirs : Set ℝ :=
    ⋃ ℓ ∈ (L : Set (Set (Fin 3 → ℝ))),
      {t : ℝ | ¬IsAffineLine (proj2D t '' ℓ)}
  let badLines : Set ℝ :=
    ⋃ ℓp ∈ (L.offDiag : Set (Set (Fin 3 → ℝ) × Set (Fin 3 → ℝ))),
      {t : ℝ | proj2D t '' ℓp.1 = proj2D t '' ℓp.2}
  have hfin_pts : badPts.Finite := S.offDiag.finite_toSet.biUnion fun pq hpq ↦
    finite_proj2D_eq_zero (sub_ne_zero.mpr (Finset.mem_offDiag.mp hpq).2.2)
  have hfin_dirs : badDirs.Finite := L.finite_toSet.biUnion fun ℓ hℓ ↦ by
    rcases hL ℓ hℓ with ⟨p, v, hv, rfl⟩
    refine (finite_proj2D_eq_zero hv).subset ?_
    intro t ht
    by_contra hvne
    apply ht
    refine ⟨proj2D t p, proj2D t v, hvne, ?_⟩
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, by rw [proj2D_add, proj2D_smul]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨p + s • v, ⟨s, rfl⟩, by rw [proj2D_add, proj2D_smul]⟩
  have hfin_lines : badLines.Finite := L.offDiag.finite_toSet.biUnion fun ℓp hℓp ↦ by
    rcases Finset.mem_offDiag.mp hℓp with ⟨h1, h2, hne⟩
    exact finite_proj2D_image_eq (hL ℓp.1 h1) (hL ℓp.2 h2) hne
  have hbad_fin : (badPts ∪ badDirs ∪ badLines).Finite :=
    (hfin_pts.union hfin_dirs).union hfin_lines
  have hgood_nonempty : (Set.univ \ (badPts ∪ badDirs ∪ badLines)).Nonempty :=
    (Set.infinite_univ.sdiff hbad_fin).nonempty
  obtain ⟨t, _, ht_good⟩ := hgood_nonempty
  have ht_pts : t ∉ badPts := fun h ↦ ht_good (Or.inl (Or.inl h))
  have ht_dirs : t ∉ badDirs := fun h ↦ ht_good (Or.inl (Or.inr h))
  have ht_lines : t ∉ badLines := fun h ↦ ht_good (Or.inr h)
  have hS_inj : Set.InjOn (proj2D t) (S : Set (Fin 3 → ℝ)) := by
    intro p hp q hq heq
    by_contra hne
    apply ht_pts
    refine Set.mem_iUnion₂.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, proj2D_sub, heq, sub_self]
  have hL_inj : Set.InjOn (fun ℓ ↦ proj2D t '' ℓ) (L : Set (Set (Fin 3 → ℝ))) := by
    intro ℓ₁ h₁ ℓ₂ h₂ heq
    by_contra hne
    apply ht_lines
    exact Set.mem_iUnion₂.mpr ⟨(ℓ₁, ℓ₂), Finset.mem_offDiag.mpr ⟨h₁, h₂, hne⟩, heq⟩
  let S' : Finset (Fin 2 → ℝ) := S.image (proj2D t)
  let L' : Finset (Set (Fin 2 → ℝ)) := L.image (fun ℓ ↦ proj2D t '' ℓ)
  have hS'_card : S'.card = S.card := Finset.card_image_of_injOn hS_inj
  have hL'_card : L'.card = L.card := Finset.card_image_of_injOn hL_inj
  have hL'_aff : ∀ ℓ' ∈ L', IsAffineLine ℓ' := by
    intro ℓ' hℓ'
    rcases Finset.mem_image.mp hℓ' with ⟨ℓ, hℓ, rfl⟩
    by_contra hnot
    exact ht_dirs (Set.mem_iUnion₂.mpr ⟨ℓ, hℓ, hnot⟩)
  have hrich' : ∀ q ∈ S', k ≤ (L'.filter fun ℓ' ↦ q ∈ ℓ').card := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hsub : (L.filter fun ℓ ↦ p ∈ ℓ).image (fun ℓ ↦ proj2D t '' ℓ) ⊆
        L'.filter (fun ℓ' ↦ proj2D t p ∈ ℓ') := by
      intro ℓ' hℓ'
      rcases Finset.mem_image.mp hℓ' with ⟨ℓ, hℓ, rfl⟩
      rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hpℓ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hℓL, ⟨p, hpℓ, rfl⟩⟩
    have hinj_filt : Set.InjOn (fun ℓ ↦ proj2D t '' ℓ)
        ((L.filter fun ℓ ↦ p ∈ ℓ : Finset (Set (Fin 3 → ℝ))) : Set (Set (Fin 3 → ℝ))) :=
      hL_inj.mono (by intro ℓ hℓ; exact (Finset.mem_filter.mp hℓ).1)
    calc k ≤ (L.filter fun ℓ ↦ p ∈ ℓ).card := hrich p hp
      _ = ((L.filter fun ℓ ↦ p ∈ ℓ).image (fun ℓ ↦ proj2D t '' ℓ)).card :=
          (Finset.card_image_of_injOn hinj_filt).symm
      _ ≤ (L'.filter fun ℓ' ↦ proj2D t p ∈ ℓ').card := Finset.card_le_card hsub
  have h2d := card_richPoints2D_le S' L' hL'_aff hk hrich'
  rwa [hS'_card, hL'_card] at h2d

end PaperLib.Configuration
