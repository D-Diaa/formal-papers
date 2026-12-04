module

public import PaperLib.NumberTheory.Analytic.FermatQuotient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.NumberTheory.Analytic.ErdosTuran
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Short-Interval Fermat-Quotient Exponential Sums

This module develops the theory of short-interval exponential sums twisted by Fermat
quotients, $S_p(m; X, Y) = \sum_{\lfloor X \rfloor < n \le \lfloor X + Y \rfloor} \psi_{p, m}(n)$,
all proved unconditionally under standard Lean axioms:

1. **Short-interval Fermat-quotient exponential sums** (`PaperLib.Int.fermatQuotientExpSum`):
   definition over `Finset.Ioc ⌊X⌋ ⌊X + Y⌋`, coprime-filter formulas via
   `PaperLib.Int.fermatQuotient` and `PaperLib.Int.fermatQuotientRep`, and reduction to canonical
   residues $b \in \{1, \dots, p - 1\}$ when $[X, X + Y] \subseteq [0, p]$.
2. **Unconditional base cases and hypothesis sharpness**: $p^2$-periodicity, exact vanishing on
   intervals of length $k p^2$ when $p \nmid m$, the exact dyadic bound $|S_2(m; X, Y)| \le 1$
   (and $\le \sqrt{Y}\, 2^{3/8}$ for $Y \ge 1$) when $2 \nmid m$, the short-range bound
   $|S_p(m; X, Y)| \le 2 \sqrt{Y}\, p^{3/8}$ for $1 \le Y \le p^{3/4}$, and counterexamples
   proving the necessity of $p \nmid m$ and $1 \le Y$.
3. **Fourth-moment bound** (`PaperLib.Int.sum_fourth_moment_fermatQuotientPhase_le`): elementary
   fourth moment over $\mathbb{Z}/p^2\mathbb{Z}$ for odd primes $p$ and $B \le p$,
   $\sum_{x=0}^{p^2-1} |\sum_{b=1}^B \psi_{p,m}(x + b)|^4 \le 2 B^2 p^2 + 2 B^4 p$.
4. **Pólya–Vinogradov bound for $q = p^2$**
   (`PaperLib.Int.norm_fermatQuotientExpSum_le_polya_vinogradov`): for every prime $p$,
   $p \nmid m$, $X \in \mathbb{R}$, and $Y \ge 0$, $|S_p(m; X, Y)| \le 4 p \log p$.
5. **Unconditional Burgess ($r = 2$) short-interval bound**
   (`PaperLib.Int.exists_norm_fermatQuotientExpSum_le`,
   `PaperLib.Int.exists_norm_sum_Icc_fermatQuotientRep_le`): combining the fourth moment,
   Burgess's amplification method with $r = 2$, and the Pólya–Vinogradov bound yields
   $|S_p(m; X, Y)| \ll \sqrt{Y}\, p^{3/8} \log p$ uniformly for all primes $p$, frequencies
   $p \nmid m$, $X \in \mathbb{R}$, and $Y \ge 1$.

## Main declarations

- `PaperLib.Int.fermatQuotientExpSum`, `PaperLib.Int.fermatQuotientExpSum_def`,
  `PaperLib.Int.fermatQuotientExpSum_eq_sum_filter`,
  `PaperLib.Int.fermatQuotientExpSum_eq_sum_filter_rep`,
  `PaperLib.Int.fermatQuotientExpSum_eq_sum_Icc_sub_one`.
- `PaperLib.Int.fermatQuotientExpSum_add_int_mul_sq`,
  `PaperLib.Int.fermatQuotientExpSum_nat_mul_sq`,
  `PaperLib.Int.norm_fermatQuotientExpSum_two_le_one`,
  `PaperLib.Int.norm_fermatQuotientExpSum_two_le`,
  `PaperLib.Int.norm_fermatQuotientExpSum_le_of_le_rpow`,
  `PaperLib.Int.fermatQuotientExpSum_zero_nat_mul_sq_of_dvd`,
  `PaperLib.Int.not_exists_fermatQuotientExpSum_bound_of_dvd`,
  `PaperLib.Int.not_exists_fermatQuotientExpSum_bound_without_not_dvd`,
  `PaperLib.Int.fermatQuotientExpSum_one_sub_half_eq_one`,
  `PaperLib.Int.not_exists_fermatQuotientExpSum_three_one_bound_of_pos`,
  `PaperLib.Int.not_exists_fermatQuotientExpSum_bound_of_pos`.
- `PaperLib.Int.sum_fourth_moment_fermatQuotientPhase_le`,
  `PaperLib.Int.norm_fermatQuotientExpSum_le_polya_vinogradov`,
  `PaperLib.Int.exists_norm_fermatQuotientExpSum_le`,
  `PaperLib.Int.exists_norm_sum_Icc_fermatQuotientRep_le`.
-/

public section

namespace PaperLib.Int

/-! ### 1. Short-Interval Fermat-Quotient Exponential Sum -/

section ShortIntervalExpSum

/-- The short-interval Fermat-quotient exponential sum
$S_p(m; X, Y) = \sum_{\lfloor X \rfloor < n \le \lfloor X + Y \rfloor} \psi_{p, m}(n) \in
\mathbb{C}$. -/
noncomputable def fermatQuotientExpSum (p : ℕ) (m : ℤ) (X Y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, Int.fermatQuotientPhase p m n

/-- Definitional unfolding of `Int.fermatQuotientExpSum`. -/
theorem fermatQuotientExpSum_def (p : ℕ) (m : ℤ) (X Y : ℝ) :
    Int.fermatQuotientExpSum p m X Y =
      ∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, Int.fermatQuotientPhase p m n := by rfl

/-- At interval length $Y = 0$, the short-interval Fermat-quotient exponential sum vanishes. -/
@[simp, grind =]
theorem fermatQuotientExpSum_zero_right (p : ℕ) (m : ℤ) (X : ℝ) :
    Int.fermatQuotientExpSum p m X 0 = 0 := by simp [fermatQuotientExpSum_def]

/-- When $\lfloor X + Y \rfloor \le \lfloor X \rfloor$, `Int.fermatQuotientExpSum p m X Y = 0`. -/
theorem fermatQuotientExpSum_of_floor_le {X Y : ℝ} (h : ⌊X + Y⌋ ≤ ⌊X⌋) (p : ℕ) (m : ℤ) :
    Int.fermatQuotientExpSum p m X Y = 0 := by
  rw [fermatQuotientExpSum_def, Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]

/-- Whenever $Y \le 0$, `Int.fermatQuotientExpSum p m X Y` vanishes. -/
theorem fermatQuotientExpSum_of_nonpos {Y : ℝ} (hY : Y ≤ 0) (p : ℕ) (m : ℤ) (X : ℝ) :
    Int.fermatQuotientExpSum p m X Y = 0 :=
  fermatQuotientExpSum_of_floor_le (Int.floor_mono (by linarith)) p m

/-- Negating the frequency conjugates `Int.fermatQuotientExpSum`. -/
theorem fermatQuotientExpSum_neg_left (p : ℕ) (m : ℤ) (X Y : ℝ) :
    Int.fermatQuotientExpSum p (-m) X Y = star (Int.fermatQuotientExpSum p m X Y) := by
  simp_rw [fermatQuotientExpSum_def, star_sum, fermatQuotientPhase_neg_left]

/-- Expressing `Int.fermatQuotientExpSum` as a sum over integers $n \in (\lfloor X \rfloor,
\lfloor X + Y \rfloor]$ not divisible by $p$. -/
theorem fermatQuotientExpSum_eq_sum_filter (p : ℕ) (m : ℤ) (X Y : ℝ) :
    Int.fermatQuotientExpSum p m X Y =
      ∑ n ∈ (Finset.Ioc ⌊X⌋ ⌊X + Y⌋).filter (fun n : ℤ ↦ ¬ (p : ℤ) ∣ n),
        CircleMethod.stdExp (((m : ℝ) * (Int.fermatQuotient p n : ℝ)) / (p : ℝ)) := by
  rw [fermatQuotientExpSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : (p : ℤ) ∣ n <;> simp [hn, fermatQuotientPhase_of_not_dvd]

/-- Expressing `Int.fermatQuotientExpSum` in terms of the canonical representative
`Int.fermatQuotientRep` when $p$ is prime. -/
theorem fermatQuotientExpSum_eq_sum_filter_rep {p : ℕ} (hp : p.Prime) (m : ℤ) (X Y : ℝ) :
    Int.fermatQuotientExpSum p m X Y =
      ∑ n ∈ (Finset.Ioc ⌊X⌋ ⌊X + Y⌋).filter (fun n : ℤ ↦ ¬ (p : ℤ) ∣ n),
        CircleMethod.stdExp (((m : ℝ) * (Int.fermatQuotientRep p n : ℝ)) / (p : ℝ)) := by
  rw [fermatQuotientExpSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : (p : ℤ) ∣ n <;> simp [hn, fermatQuotientPhase_eq_stdExp_rep, hp]

/-- Fundamental-residue representation of `Int.fermatQuotientExpSum`: when $p$ is prime,
$0 \le X$, $0 \le Y$, and $X + Y \le p$, the sum reduces to canonical coprime residues
$b \in \{1, \dots, p - 1\}$ lying in $(X, X + Y]$. -/
theorem fermatQuotientExpSum_eq_sum_Icc_sub_one {p : ℕ} {X Y : ℝ} (hp : p.Prime)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y ≤ (p : ℝ)) (m : ℤ) :
    Int.fermatQuotientExpSum p m X Y =
      ∑ b ∈ (Finset.Icc 1 (p - 1)).filter (fun b : ℕ ↦ X < (b : ℝ) ∧ (b : ℝ) ≤ X + Y),
        CircleMethod.stdExp (((m : ℝ) * (Int.fermatQuotientRep p (b : ℤ) : ℝ)) / (p : ℝ)) := by
  have hX_nn : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX
  have hXY_nn : 0 ≤ ⌊X + Y⌋ := Int.floor_nonneg.mpr (add_nonneg hX hY)
  rw [fermatQuotientExpSum_eq_sum_filter_rep hp, ← Int.toNat_of_nonneg hX_nn,
    ← Int.toNat_of_nonneg hXY_nn]
  symm
  refine Finset.sum_nbij' (fun b : ℕ ↦ (b : ℤ)) (fun n : ℤ ↦ n.toNat) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    rcases hb with ⟨⟨hb₁, hb₂⟩, hbX, hbXY⟩
    have hndvd : ¬ (p : ℤ) ∣ (b : ℤ) := by
      exact_mod_cast Nat.not_dvd_of_pos_of_lt hb₁ (Nat.lt_of_le_pred hp.pos hb₂)
    have hfl_lt : (⌊X⌋.toNat : ℤ) < (b : ℤ) := by
      rw [Int.toNat_of_nonneg hX_nn]; exact Int.floor_lt.mpr (by exact_mod_cast hbX)
    have hle_fl : (b : ℤ) ≤ (⌊X + Y⌋.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hXY_nn]; exact Int.le_floor.mpr (by exact_mod_cast hbXY)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hfl_lt, hle_fl⟩, hndvd⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases hn with ⟨⟨hn₁, hn₂⟩, hndvd⟩
    have hn_cast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have hX_lt : X < (n : ℝ) := Int.floor_lt.mp (by rwa [Int.toNat_of_nonneg hX_nn] at hn₁)
    have hn_le_XY : (n : ℝ) ≤ X + Y :=
      Int.le_floor.mp (by rwa [Int.toNat_of_nonneg hXY_nn] at hn₂)
    have hn_le_p : n ≤ (p : ℤ) := by exact_mod_cast hn_le_XY.trans hXY
    have hn_ne_p : n ≠ (p : ℤ) := fun heq ↦ hndvd (heq ▸ dvd_refl _)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [hn_cast], by rwa [hn_cast]⟩
  · exact fun b _ ↦ Int.toNat_natCast b
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    exact Int.toNat_of_nonneg (by omega)
  · exact fun _ _ ↦ rfl

end ShortIntervalExpSum

/-! ### 2. Unconditional Base Cases and Hypothesis Sharpness -/

section BaseCasesAndSharpness

private lemma card_Ioc_floor_eq_sub {Y : ℝ} (hY : 0 ≤ Y) (X : ℝ) :
    ((Finset.Ioc ⌊X⌋ ⌊X + Y⌋).card : ℝ) = (⌊X + Y⌋ : ℝ) - (⌊X⌋ : ℝ) := by
  have hZ : ((Finset.Ioc ⌊X⌋ ⌊X + Y⌋).card : ℤ) = ⌊X + Y⌋ - ⌊X⌋ := by
    rw [Int.card_Ioc, Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono (by linarith)))]
  exact_mod_cast hZ

private lemma card_Ioc_floor_le_two_mul {Y : ℝ} (hY : 1 ≤ Y) (X : ℝ) :
    ((Finset.Ioc ⌊X⌋ ⌊X + Y⌋).card : ℝ) ≤ 2 * Y := by
  linarith [card_Ioc_floor_eq_sub (by linarith) X, Int.floor_le (X + Y), Int.lt_floor_add_one X]

/-- **$p^2$-translation periodicity** of `Int.fermatQuotientExpSum`: for every prime $p$, all
integers $m, k \in \mathbb{Z}$, and all $X, Y \in \mathbb{R}$,
$S_p(m; X + k p^2, Y) = S_p(m; X, Y)$. -/
theorem fermatQuotientExpSum_add_int_mul_sq {p : ℕ} (hp : p.Prime) (m : ℤ) (X Y : ℝ) (k : ℤ) :
    Int.fermatQuotientExpSum p m (X + (k : ℝ) * (p : ℝ) ^ 2) Y =
      Int.fermatQuotientExpSum p m X Y := by
  let S : ℤ := k * (p : ℤ) ^ 2
  have hS : (k : ℝ) * (p : ℝ) ^ 2 = (S : ℝ) := by dsimp [S]; push_cast; ring
  have hfl₁ : ⌊X + (k : ℝ) * (p : ℝ) ^ 2⌋ = ⌊X⌋ + S := by rw [hS, Int.floor_add_intCast]
  have hfl₂ : ⌊X + (k : ℝ) * (p : ℝ) ^ 2 + Y⌋ = ⌊X + Y⌋ + S := by
    rw [show X + (k : ℝ) * (p : ℝ) ^ 2 + Y = (X + Y) + (S : ℝ) by rw [hS]; ring,
      Int.floor_add_intCast]
  rw [fermatQuotientExpSum_def, fermatQuotientExpSum_def, hfl₁, hfl₂]
  symm
  refine Finset.sum_nbij' (fun n : ℤ ↦ n + S) (fun n' : ℤ ↦ n' - S) ?_ ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
  · intro n' hn'; rw [Finset.mem_Ioc] at hn' ⊢; omega
  · intro n _; omega
  · intro n' _; omega
  · intro n _; exact (fermatQuotientPhase_add_mul_sq hp m n k).symm

/-- **Complete $p^2$-period vanishing** of `Int.fermatQuotientExpSum`: for every prime $p$, every
$m \in \mathbb{Z}$ with $p \nmid m$, every $X \in \mathbb{R}$, and every $k \in \mathbb{N}$,
$S_p(m; X, k p^2) = 0$. -/
theorem fermatQuotientExpSum_nat_mul_sq {p : ℕ} {m : ℤ} (hp : p.Prime) (hm : ¬ (p : ℤ) ∣ m)
    (X : ℝ) (k : ℕ) :
    Int.fermatQuotientExpSum p m X ((k : ℝ) * (p : ℝ) ^ 2) = 0 := by
  have hfl : ⌊X + (k : ℝ) * (p : ℝ) ^ 2⌋ = ⌊X⌋ + (k : ℤ) * (p : ℤ) ^ 2 := by
    rw [show (k : ℝ) * (p : ℝ) ^ 2 = (((k : ℤ) * (p : ℤ) ^ 2 : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
  rw [fermatQuotientExpSum_def, hfl]
  exact sum_Ioc_fermatQuotientPhase_sq_mul hp hm ⌊X⌋ k

/-- **Exact dyadic bound at $p = 2$**: for every odd frequency $m \in \mathbb{Z}$ ($2 \nmid m$),
every $X \in \mathbb{R}$, and every $Y \ge 0$, $|S_2(m; X, Y)| \le 1$. -/
theorem norm_fermatQuotientExpSum_two_le_one {m : ℤ} {Y : ℝ} (hm : ¬ (2 : ℤ) ∣ m) (hY : 0 ≤ Y)
    (X : ℝ) :
    ‖Int.fermatQuotientExpSum 2 m X Y‖ ≤ 1 := by
  let A : ℤ := ⌊X⌋
  let B : ℤ := ⌊X + Y⌋
  have hAB : A ≤ B := Int.floor_mono (by linarith)
  let N : ℕ := (B - A).toNat
  let q : ℕ := N / 4
  let r : ℕ := N % 4
  have hN : N = 4 * q + r := (Nat.div_add_mod N 4).symm
  have hr : r < 4 := Nat.mod_lt N (by positivity)
  let Z : ℤ := A + (q : ℤ) * ((2 : ℕ) : ℤ) ^ 2
  have hB_eq : B = Z + (r : ℤ) := by
    have hBA : (N : ℤ) = B - A := Int.toNat_of_nonneg (sub_nonneg.mpr hAB)
    have hqr : (N : ℤ) = 4 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hN
    dsimp [Z]; omega
  have hAZ : A ≤ Z := by dsimp [Z]; omega
  have hZB : Z ≤ Z + (r : ℤ) := by omega
  have hunion : Finset.Ioc A B = Finset.Ioc A Z ∪ Finset.Ioc Z (Z + (r : ℤ)) := by
    rw [hB_eq]; exact (Finset.Ioc_union_Ioc_eq_Ioc hAZ hZB).symm
  have hdisj : Disjoint (Finset.Ioc A Z) (Finset.Ioc Z (Z + (r : ℤ))) := by
    rw [Finset.disjoint_left]; intro n hn₁ hn₂; rw [Finset.mem_Ioc] at hn₁ hn₂; omega
  have hexp : Int.fermatQuotientExpSum 2 m X Y =
      ∑ n ∈ Finset.Ioc Z (Z + (r : ℤ)), Int.fermatQuotientPhase 2 m n := by
    rw [fermatQuotientExpSum_def, show ⌊X⌋ = A from rfl, show ⌊X + Y⌋ = B from rfl,
      hunion, Finset.sum_union hdisj,
      sum_Ioc_fermatQuotientPhase_sq_mul Nat.prime_two hm A q, zero_add]
  rw [hexp]
  interval_cases r
  · simp
  · have hIoc : Finset.Ioc Z (Z + ((1 : ℕ) : ℤ)) = {Z + 1} := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton, Nat.cast_one]; omega
    rw [hIoc, Finset.sum_singleton]; exact norm_fermatQuotientPhase_le_one 2 m (Z + 1)
  · have hIoc : Finset.Ioc Z (Z + ((2 : ℕ) : ℤ)) = insert (Z + 1) {Z + 2} := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat]
      omega
    rw [hIoc, Finset.sum_insert (by simp), Finset.sum_singleton]
    by_cases hd : (2 : ℤ) ∣ Z + 1
    · rw [fermatQuotientPhase_of_dvd hd m, zero_add]
      exact norm_fermatQuotientPhase_le_one 2 m (Z + 2)
    · rw [fermatQuotientPhase_of_dvd (by omega : (2 : ℤ) ∣ Z + 2) m, add_zero]
      exact norm_fermatQuotientPhase_le_one 2 m (Z + 1)
  · have hfull := sum_Ioc_fermatQuotientPhase_sq Nat.prime_two hm Z
    have hsplit : Finset.Ioc Z (Z + ((2 : ℕ) : ℤ) ^ 2) =
        insert (Z + 4) (Finset.Ioc Z (Z + ((3 : ℕ) : ℤ))) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Nat.cast_ofNat]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hfull
    rw [eq_neg_of_add_eq_zero_right hfull, norm_neg]
    exact norm_fermatQuotientPhase_le_one 2 m (Z + 4)

/-- **Heath-Brown's bound at $p = 2$** under standard Lean axioms: for every odd frequency
$m \in \mathbb{Z}$ ($2 \nmid m$), every $X \in \mathbb{R}$, and every $Y \ge 1$,
$|S_2(m; X, Y)| \le \sqrt{Y}\, 2^{3/8}$. -/
theorem norm_fermatQuotientExpSum_two_le {m : ℤ} {Y : ℝ} (hm : ¬ (2 : ℤ) ∣ m) (hY : 1 ≤ Y)
    (X : ℝ) :
    ‖Int.fermatQuotientExpSum 2 m X Y‖ ≤ Real.sqrt Y * (2 : ℝ) ^ (3 / 8 : ℝ) := by
  have h1 := norm_fermatQuotientExpSum_two_le_one hm (by linarith) X
  have hsqrt : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY
  have hrpow : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  exact h1.trans (by nlinarith)

/-- **Short-interval trivial regime**: for every prime $p$, every $m \in \mathbb{Z}$, every
$X \in \mathbb{R}$, and every $Y$ with $1 \le Y \le p^{3/4}$,
$|S_p(m; X, Y)| \le 2 \sqrt{Y}\, p^{3/8}$. -/
theorem norm_fermatQuotientExpSum_le_of_le_rpow {p : ℕ} {Y : ℝ} (hp : p.Prime) (hY₁ : 1 ≤ Y)
    (hY₂ : Y ≤ (p : ℝ) ^ (3 / 4 : ℝ)) (m : ℤ) (X : ℝ) :
    ‖Int.fermatQuotientExpSum p m X Y‖ ≤ 2 * Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) := by
  have htri : ‖Int.fermatQuotientExpSum p m X Y‖ ≤ ((Finset.Ioc ⌊X⌋ ⌊X + Y⌋).card : ℝ) := by
    rw [fermatQuotientExpSum_def]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, ‖Int.fermatQuotientPhase p m n‖
        ≤ ∑ _n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ norm_fermatQuotientPhase_le_one p m n
      _ = ((Finset.Ioc ⌊X⌋ ⌊X + Y⌋).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.Ioc ⌊X⌋ ⌊X + Y⌋).card : ℝ) ≤ 2 * Y := card_Ioc_floor_le_two_mul hY₁ X
  have hsqrt_le : Real.sqrt Y ≤ (p : ℝ) ^ (3 / 8 : ℝ) := by
    calc Real.sqrt Y ≤ Real.sqrt ((p : ℝ) ^ (3 / 4 : ℝ)) := Real.sqrt_le_sqrt hY₂
      _ = ((p : ℝ) ^ (3 / 4 : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = (p : ℝ) ^ ((3 / 4 : ℝ) * (1 / 2 : ℝ)) :=
          (Real.rpow_mul (Nat.cast_pos.mpr hp.pos).le _ _).symm
      _ = (p : ℝ) ^ (3 / 8 : ℝ) := by norm_num
  have hY_eq : 2 * Y = 2 * Real.sqrt Y * Real.sqrt Y := by
    rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * Real.sqrt Y)]

/-- When $p$ is prime and $p \mid m$, the complete-period exponential sum over $(0, k p^2]$
exhibits zero cancellation and equals $k p (p - 1)$. -/
theorem fermatQuotientExpSum_zero_nat_mul_sq_of_dvd {p : ℕ} {m : ℤ} (hp : p.Prime)
    (hm : (p : ℤ) ∣ m) (k : ℕ) :
    Int.fermatQuotientExpSum p m 0 ((k : ℝ) * (p : ℝ) ^ 2) = ((k * p * (p - 1) : ℕ) : ℂ) := by
  have hfl₁ : ⌊(0 : ℝ) + (k : ℝ) * (p : ℝ) ^ 2⌋ = ((k * p ^ 2 : ℕ) : ℤ) := by
    rw [zero_add, show (k : ℝ) * (p : ℝ) ^ 2 = (((k * p ^ 2 : ℕ) : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
  rw [fermatQuotientExpSum_def, Int.floor_zero, hfl₁]
  have hbij : (∑ n ∈ Finset.Ioc (0 : ℤ) ((k * p ^ 2 : ℕ) : ℤ), Int.fermatQuotientPhase p m n) =
      ∑ b ∈ Finset.Icc 1 (k * p ^ 2), Int.fermatQuotientPhase p m (b : ℤ) := by
    symm
    refine Finset.sum_nbij' (fun b : ℕ ↦ (b : ℤ)) (fun n : ℤ ↦ n.toNat) ?_ ?_ ?_ ?_ ?_
    · intro b hb; rw [Finset.mem_Icc] at hb; rw [Finset.mem_Ioc]; omega
    · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Icc]; omega
    · exact fun b _ ↦ Int.toNat_natCast b
    · intro n hn; rw [Finset.mem_Ioc] at hn; exact Int.toNat_of_nonneg (by omega)
    · exact fun _ _ ↦ rfl
  have hboole : (∑ b ∈ Finset.Icc 1 (k * p ^ 2), Int.fermatQuotientPhase p m (b : ℤ)) =
      (((Finset.Icc 1 (k * p ^ 2)).filter (fun b : ℕ ↦ ¬ p ∣ b)).card : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hpb : p ∣ b
    · simp [hpb, fermatQuotientPhase_of_dvd (Int.ofNat_dvd.mpr hpb) m]
    · simp [hpb, fermatQuotientPhase_of_dvd_left hp.ne_zero hm (mt Int.ofNat_dvd.mp hpb)]
  have hdvd_eq : (Finset.Icc 1 (k * p ^ 2)).filter (fun b : ℕ ↦ p ∣ b) =
      (Finset.Icc 1 (k * p)).map ⟨fun j ↦ j * p, mul_left_injective₀ hp.ne_zero⟩ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hb₁, hb₂⟩, q, rfl⟩
      refine ⟨q, ⟨?_, ?_⟩, mul_comm q p⟩
      · rcases eq_or_ne q 0 with rfl | hq0
        · simp at hb₁
        · omega
      · exact Nat.le_of_mul_le_mul_right (by simpa [sq, mul_assoc, mul_comm p] using hb₂) hp.pos
    · rintro ⟨j, ⟨hj₁, hj₂⟩, rfl⟩
      refine ⟨⟨hj₁.trans (Nat.le_mul_of_pos_right j hp.pos), ?_⟩, dvd_mul_left p j⟩
      calc j * p ≤ (k * p) * p := Nat.mul_le_mul_right p hj₂
        _ = k * p ^ 2 := by ring
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (k * p ^ 2))
    (fun b : ℕ ↦ p ∣ b)
  rw [hdvd_eq, Finset.card_map, Nat.card_Icc, Nat.card_Icc,
    show k * p + 1 - 1 = k * p by omega, show k * p ^ 2 + 1 - 1 = k * p ^ 2 by omega] at hpart
  have hndvd_card :
      ((Finset.Icc 1 (k * p ^ 2)).filter (fun b : ℕ ↦ ¬ p ∣ b)).card = k * p * (p - 1) := by
    have hsub : k * p ^ 2 - k * p = k * p * (p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq, mul_assoc]
    omega
  rw [hbij, hboole, hndvd_card]

/-- **Sharpness of $p \nmid m$ at a fixed multiple of $p$**: when $p$ is prime and $p \mid m$, no
real constant $C$ satisfies $|S_p(m; X, Y)| \le C \sqrt{Y}\, p^{3/8}$ for all $X \in \mathbb{R}$
and $Y \ge 1$. -/
theorem not_exists_fermatQuotientExpSum_bound_of_dvd {p : ℕ} {m : ℤ} (hp : p.Prime)
    (hm : (p : ℤ) ∣ m) :
    ¬ ∃ C : ℝ, ∀ (X Y : ℝ), 1 ≤ Y →
      ‖Int.fermatQuotientExpSum p m X Y‖ ≤ C * Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 1 (C * (p : ℝ) ^ (3 / 8 : ℝ))
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hB₂ : C * (p : ℝ) ^ (3 / 8 : ℝ) ≤ B := le_max_right _ _
  let k : ℕ := ⌈B ^ 2⌉₊ + 1
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_gt : B ^ 2 < (k : ℝ) := by dsimp [k]; push_cast; linarith [Nat.le_ceil (B ^ 2)]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have heval := hC 0 ((k : ℝ) * (p : ℝ) ^ 2) (by nlinarith)
  rw [fermatQuotientExpSum_zero_nat_mul_sq_of_dvd hp hm k, Complex.norm_natCast] at heval
  have hp_sub : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ p - 1 by have := hp.two_le; omega)
  have hlhs : (k : ℝ) * (p : ℝ) ≤ ((k * p * (p - 1) : ℕ) : ℝ) := by
    push_cast; exact le_mul_of_one_le_right (by positivity) hp_sub
  have hsqrt : Real.sqrt ((k : ℝ) * (p : ℝ) ^ 2) = Real.sqrt (k : ℝ) * (p : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hrhs : C * Real.sqrt ((k : ℝ) * (p : ℝ) ^ 2) * (p : ℝ) ^ (3 / 8 : ℝ) ≤
      (B * Real.sqrt (k : ℝ)) * (p : ℝ) := by
    calc C * Real.sqrt ((k : ℝ) * (p : ℝ) ^ 2) * (p : ℝ) ^ (3 / 8 : ℝ)
        = (C * (p : ℝ) ^ (3 / 8 : ℝ)) * (Real.sqrt (k : ℝ) * (p : ℝ)) := by rw [hsqrt]; ring
      _ ≤ B * (Real.sqrt (k : ℝ) * (p : ℝ)) := mul_le_mul_of_nonneg_right hB₂ (by positivity)
      _ = (B * Real.sqrt (k : ℝ)) * (p : ℝ) := by ring
  have hk_le : (k : ℝ) ≤ B * Real.sqrt (k : ℝ) := by nlinarith [hlhs.trans (heval.trans hrhs)]
  have hsq : (k : ℝ) ^ 2 ≤ B ^ 2 * (k : ℝ) := by
    calc (k : ℝ) ^ 2 ≤ (B * Real.sqrt (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hk_le 2
      _ = B ^ 2 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      _ = B ^ 2 * (k : ℝ) := by rw [Real.mul_self_sqrt (by positivity)]
  nlinarith

/-- **Sharpness of the coprimality hypothesis $\neg (p \mid m)$**: for every prime $p$, omitting
$\neg (p \mid m)$ from Heath-Brown's bound is false, as no constant $C$ bounds
$|S_p(m; X, Y)|$ by $C \sqrt{Y}\, p^{3/8}$ uniformly across all $m \in \mathbb{Z}$,
$X \in \mathbb{R}$, and $Y \ge 1$. -/
theorem not_exists_fermatQuotientExpSum_bound_without_not_dvd {p : ℕ} (hp : p.Prime) :
    ¬ ∃ C : ℝ, ∀ (m : ℤ) (X Y : ℝ), 1 ≤ Y →
      ‖Int.fermatQuotientExpSum p m X Y‖ ≤ C * Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) := by
  rintro ⟨C, hC⟩
  exact not_exists_fermatQuotientExpSum_bound_of_dvd hp (dvd_refl (p : ℤ)) ⟨C, hC (p : ℤ)⟩

/-- For any prime $p$, frequency $m \in \mathbb{Z}$, and $\varepsilon \in (0, 1)$, the
short-interval sum $S_p(m; 1 - \varepsilon / 2, \varepsilon)$ isolates the single integer $n = 1$
and equals $1$. -/
theorem fermatQuotientExpSum_one_sub_half_eq_one {p : ℕ} {ε : ℝ} (hp : p.Prime) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (m : ℤ) :
    Int.fermatQuotientExpSum p m (1 - ε / 2) ε = 1 := by
  have hfl₀ : ⌊1 - ε / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hfl₁ : ⌊1 - ε / 2 + ε⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hIoc : Finset.Ioc (0 : ℤ) 1 = {1} := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
  rw [fermatQuotientExpSum_def, hfl₀, hfl₁, hIoc, Finset.sum_singleton,
    fermatQuotientPhase_one hp m]

/-- **Sharpness of $1 \le Y$ at $p = 3$, $m = 1$**: no real constant $C$ satisfies
$|S_3(1; X, Y)| \le C \sqrt{Y}\, 3^{3/8}$ for all $X \in \mathbb{R}$ and all $Y > 0$. -/
theorem not_exists_fermatQuotientExpSum_three_one_bound_of_pos :
    ¬ ∃ C : ℝ, ∀ (X Y : ℝ), 0 < Y →
      ‖Int.fermatQuotientExpSum 3 1 X Y‖ ≤ C * Real.sqrt Y * (3 : ℝ) ^ (3 / 8 : ℝ) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 1 (C * (3 : ℝ) ^ (3 / 8 : ℝ))
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hB₂ : C * (3 : ℝ) ^ (3 / 8 : ℝ) ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by linarith
  let ε : ℝ := (1 / (2 * B)) ^ 2
  have hε₀ : 0 < ε := by positivity
  have hε₁ : ε < 1 := by
    have h2B : 1 / (2 * B) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc ε ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2B 2
      _ < 1 := by norm_num
  have heval := hC (1 - ε / 2) ε hε₀
  rw [fermatQuotientExpSum_one_sub_half_eq_one Nat.prime_three hε₀ hε₁ 1, norm_one] at heval
  have hsqrt : Real.sqrt ε = 1 / (2 * B) := Real.sqrt_sq (by positivity)
  have hrhs : C * Real.sqrt ε * (3 : ℝ) ^ (3 / 8 : ℝ) ≤ 1 / 2 := by
    calc C * Real.sqrt ε * (3 : ℝ) ^ (3 / 8 : ℝ)
        = (C * (3 : ℝ) ^ (3 / 8 : ℝ)) * (1 / (2 * B)) := by rw [hsqrt]; ring
      _ ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_right hB₂ (by positivity)
      _ = 1 / 2 := by field_simp [hB_pos.ne']
  linarith

/-- **Sharpness of the length lower bound $1 \le Y$**: weakening $1 \le Y$ to $0 < Y$ in
Heath-Brown's bound is false, even for prime $p$ and frequencies $p \nmid m$. -/
theorem not_exists_fermatQuotientExpSum_bound_of_pos :
    ¬ ∃ C : ℝ, ∀ (p : ℕ), p.Prime → ∀ (m : ℤ), ¬ (p : ℤ) ∣ m → ∀ (X Y : ℝ), 0 < Y →
      ‖Int.fermatQuotientExpSum p m X Y‖ ≤ C * Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) := by
  rintro ⟨C, hC⟩
  exact not_exists_fermatQuotientExpSum_three_one_bound_of_pos
    ⟨C, hC 3 Nat.prime_three 1 (by decide)⟩

end BaseCasesAndSharpness

/-! ### 3. Elementary Fourth-Moment Estimate -/

section FourthMoment
open Finset

private lemma zmod_natCast_inj_Icc {p a b : ℕ} (hp : p.Prime)
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ p) (hb₁ : 1 ≤ b) (hb₂ : b ≤ p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval := congrArg ZMod.val (show ((a - 1 : ℕ) : ZMod p) = ((b - 1 : ℕ) : ZMod p) by
    rw [Nat.cast_sub ha₁, Nat.cast_sub hb₁, Nat.cast_one, h])
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; omega

private noncomputable def fourthMomentPoly {p : ℕ} (c₁ c₂ c₃ c₄ : ZMod p) : Polynomial (ZMod p) :=
  ((Polynomial.X + Polynomial.C c₁) + (Polynomial.X + Polynomial.C c₂)) *
      (Polynomial.X + Polynomial.C c₃) * (Polynomial.X + Polynomial.C c₄) -
    ((Polynomial.X + Polynomial.C c₃) + (Polynomial.X + Polynomial.C c₄)) *
      (Polynomial.X + Polynomial.C c₁) * (Polynomial.X + Polynomial.C c₂)

private lemma fourthMomentPoly_eq_quadratic {p : ℕ} (c₁ c₂ c₃ c₄ : ZMod p) :
    fourthMomentPoly c₁ c₂ c₃ c₄ = Polynomial.C (c₃ + c₄ - c₁ - c₂) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (c₃ * c₄ - c₁ * c₂)) * Polynomial.X +
      Polynomial.C ((c₁ + c₂) * c₃ * c₄ - (c₃ + c₄) * c₁ * c₂) := by
  unfold fourthMomentPoly; simp only [map_add, map_sub, map_mul, map_ofNat]; ring

private lemma natDegree_fourthMomentPoly_le {p : ℕ} (c₁ c₂ c₃ c₄ : ZMod p) :
    (fourthMomentPoly c₁ c₂ c₃ c₄).natDegree ≤ 2 := by
  rw [fourthMomentPoly_eq_quadratic]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_C_mul_X_pow_le _ _) ((Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_X_le.trans (by norm_num))))) (by rw [Polynomial.natDegree_C]; omega))

private lemma fourthMomentPoly_ne_zero_of_not_diag {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {c₁ c₂ c₃ c₄ : ZMod p} (hnd : ¬ ((c₁ = c₃ ∧ c₂ = c₄) ∨ (c₁ = c₄ ∧ c₂ = c₃))) :
    fourthMomentPoly c₁ c₂ c₃ c₄ ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩; intro hzero
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h2 ↦ by
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
    have := hp.two_le; omega
  have hq := fourthMomentPoly_eq_quadratic c₁ c₂ c₃ c₄
  have hc2 : (fourthMomentPoly c₁ c₂ c₃ c₄).coeff 2 = c₃ + c₄ - c₁ - c₂ := by
    rw [hq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hc1 : (fourthMomentPoly c₁ c₂ c₃ c₄).coeff 1 = 2 * (c₃ * c₄ - c₁ * c₂) := by
    rw [hq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  rw [hzero, Polynomial.coeff_zero] at hc2 hc1
  have hsum : c₁ + c₂ = c₃ + c₄ := by linear_combination hc2
  have hprod : c₁ * c₂ = c₃ * c₄ :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hc1.symm).resolve_left h2_ne)).symm
  rcases mul_eq_zero.mp (by linear_combination c₁ * hsum - hprod : (c₁ - c₃) * (c₁ - c₄) = 0)
    with h | h <;> [exact hnd (Or.inl ⟨sub_eq_zero.mp h, by linear_combination hsum - h⟩);
      exact hnd (Or.inr ⟨sub_eq_zero.mp h, by linear_combination hsum - h⟩)]

private lemma norm_sum_range_fourth_fiber {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m)
    (b₀ h₁ h₂ h₃ h₄ : ℕ) :
    ‖∑ a ∈ range p,
        Int.fermatQuotientPhase p m ((a : ℤ) * (p : ℤ) + ((b₀ : ℤ) + (h₁ : ℤ))) *
        Int.fermatQuotientPhase p m ((a : ℤ) * (p : ℤ) + ((b₀ : ℤ) + (h₂ : ℤ))) *
        star (Int.fermatQuotientPhase p m ((a : ℤ) * (p : ℤ) + ((b₀ : ℤ) + (h₃ : ℤ)))) *
        star (Int.fermatQuotientPhase p m ((a : ℤ) * (p : ℤ) + ((b₀ : ℤ) + (h₄ : ℤ))))‖ ≤
      if (fourthMomentPoly (h₁ : ZMod p) (h₂ : ZMod p) (h₃ : ZMod p) (h₄ : ZMod p)).eval
          (b₀ : ZMod p) = 0 then (p : ℝ) else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩; let φ := Int.fermatQuotientPhase p m
  let u₁ : ℤ := (b₀ : ℤ) + h₁; let u₂ : ℤ := (b₀ : ℤ) + h₂
  let u₃ : ℤ := (b₀ : ℤ) + h₃; let u₄ : ℤ := (b₀ : ℤ) + h₄
  by_cases hd : (p : ℤ) ∣ u₁ ∨ (p : ℤ) ∣ u₂ ∨ (p : ℤ) ∣ u₃ ∨ (p : ℤ) ∣ u₄
  · rw [sum_eq_zero fun a _ ↦ by
      dsimp only [u₁, u₂, u₃, u₄] at hd; rcases hd with h | h | h | h <;>
        (rw [fermatQuotientPhase_of_dvd (dvd_add (dvd_mul_left (p : ℤ) (a : ℤ)) h) m]; simp),
      norm_zero]; split_ifs <;> positivity
  · push Not at hd; rcases hd with ⟨hu₁, hu₂, hu₃, hu₄⟩
    let C₀ : ℂ := φ u₁ * φ u₂ * star (φ u₃) * star (φ u₄)
    let c : ℤ := m * ((((u₃ : ZMod p)⁻¹.val : ℤ) + ((u₄ : ZMod p)⁻¹.val : ℤ)) -
      (((u₁ : ZMod p)⁻¹.val : ℤ) + ((u₂ : ZMod p)⁻¹.val : ℤ)))
    change ‖∑ a ∈ range p, _‖ ≤ _
    rw [show (∑ a ∈ range p, φ ((a : ℤ) * p + u₁) * φ ((a : ℤ) * p + u₂) *
          star (φ ((a : ℤ) * p + u₃)) * star (φ ((a : ℤ) * p + u₄))) =
        C₀ * ∑ a ∈ range p, CircleMethod.stdExp (((a : ℝ) * (c : ℝ)) / (p : ℝ)) by
      rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_; dsimp only [φ]
      rw [fermatQuotientPhase_mul_prime_add hp hu₁ m a,
        fermatQuotientPhase_mul_prime_add hp hu₂ m a, fermatQuotientPhase_mul_prime_add hp hu₃ m a,
        fermatQuotientPhase_mul_prime_add hp hu₄ m a]
      simp only [star_mul, CircleMethod.star_stdExp, neg_neg, Int.cast_natCast]
      rw [← show CircleMethod.stdExp (-(((m : ℝ) * (a : ℝ) * ((u₁ : ZMod p)⁻¹.val : ℝ)) / p)) *
          CircleMethod.stdExp (-(((m : ℝ) * (a : ℝ) * ((u₂ : ZMod p)⁻¹.val : ℝ)) / p)) *
          CircleMethod.stdExp (((m : ℝ) * (a : ℝ) * ((u₃ : ZMod p)⁻¹.val : ℝ)) / p) *
          CircleMethod.stdExp (((m : ℝ) * (a : ℝ) * ((u₄ : ZMod p)⁻¹.val : ℝ)) / p) =
          CircleMethod.stdExp (((a : ℝ) * (c : ℝ)) / (p : ℝ)) by
        rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
        congr 1; dsimp [c]; push_cast; ring]
      dsimp [C₀, φ]; ring, norm_mul, show ‖C₀‖ = 1 by
      simp [C₀, φ, norm_fermatQuotientPhase_of_not_dvd hu₁, norm_fermatQuotientPhase_of_not_dvd hu₂,
        norm_fermatQuotientPhase_of_not_dvd hu₃, norm_fermatQuotientPhase_of_not_dvd hu₄],
      one_mul, CircleMethod.sum_range_stdExp_int_mul_div]
    by_cases hpc : (p : ℤ) ∣ c
    · have hne : ∀ u : ℤ, ¬ (p : ℤ) ∣ u → (u : ZMod p) ≠ 0 :=
        fun u hu h ↦ hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h)
      have hinv : (u₃ : ZMod p)⁻¹ + (u₄ : ZMod p)⁻¹ - ((u₁ : ZMod p)⁻¹ + (u₂ : ZMod p)⁻¹) = 0 :=
        (mul_eq_zero.mp (by simpa [c, ZMod.natCast_zmod_val] using
          (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hpc)).resolve_left (hne m hm)
      have heval : (fourthMomentPoly (h₁ : ZMod p) (h₂ : ZMod p) (h₃ : ZMod p) (h₄ : ZMod p)).eval
            (b₀ : ZMod p) = 0 := by
        have hmul := congrArg (fun z : ZMod p ↦
          -((u₁ : ZMod p) * (u₂ : ZMod p) * (u₃ : ZMod p) * (u₄ : ZMod p)) * z) hinv
        simp only [mul_zero] at hmul; simpa [fourthMomentPoly, u₁, u₂, u₃, u₄] using
          (by rw [← hmul]; field_simp [hne u₁ hu₁, hne u₂ hu₂, hne u₃ hu₃, hne u₄ hu₄]; ring :
            ((u₁ : ZMod p) + (u₂ : ZMod p)) * (u₃ : ZMod p) * (u₄ : ZMod p) -
            ((u₃ : ZMod p) + (u₄ : ZMod p)) * (u₁ : ZMod p) * (u₂ : ZMod p) = 0)
      simp [hpc, heval]
    · simp only [hpc, ↓reduceIte, norm_zero]; split_ifs <;> positivity

/-- **Elementary fourth-moment bound** for short Fermat-quotient phase sums: for every odd prime
$p$, every frequency $m \in \mathbb{Z}$ with $p \nmid m$, and every $B \le p$,
\[
  \sum_{x = 0}^{p^2 - 1} \left|\sum_{b = 1}^{B} \psi_{p, m}(x + b)\right|^4
  \le 2 B^2 p^2 + 2 B^4 p.
\] -/
theorem sum_fourth_moment_fermatQuotientPhase_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) {B : ℕ} (hB : B ≤ p) :
    ∑ x ∈ Finset.range (p ^ 2),
      ‖∑ b ∈ Finset.Icc 1 B, Int.fermatQuotientPhase p m ((x : ℤ) + (b : ℤ))‖ ^ 4 ≤
      2 * (B : ℝ) ^ 2 * (p : ℝ) ^ 2 + 2 * (B : ℝ) ^ 4 * (p : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ := Int.fermatQuotientPhase p m; let S := Icc 1 B; let T4 := (S ×ˢ S) ×ˢ (S ×ˢ S)
  let g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun h₁ h₂ h₃ h₄ x ↦
    φ ((x : ℤ) + h₁) * φ ((x : ℤ) + h₂) * star (φ ((x : ℤ) + h₃)) * star (φ ((x : ℤ) + h₄))
  change ∑ x ∈ range (p ^ 2), ‖∑ b ∈ S, φ ((x : ℤ) + (b : ℤ))‖ ^ 4 ≤ _
  simp_rw [show ∀ x : ℕ, ‖∑ b ∈ S, φ ((x : ℤ) + (b : ℤ))‖ ^ 4 =
      (∑ t ∈ T4, g t.1.1 t.1.2 t.2.1 t.2.2 x).re from fun x ↦ by
    let F : ℕ → ℂ := fun b ↦ φ ((x : ℤ) + (b : ℤ)); let z : ℂ := ∑ b ∈ S, F b
    rw [show ‖z‖ ^ 4 = (z * z * star z * star z).re by
      rw [show z * z * star z * star z = ((‖z‖ ^ 4 : ℝ) : ℂ) by
        rw [show z * z * star z * star z = (z * star z) * (z * star z) by ring,
          Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring,
        Complex.ofReal_re]]
    congr 1; rw [show z * z * star z * star z =
        ((∑ b ∈ S, F b) * (∑ b ∈ S, F b)) * ((∑ b ∈ S, star (F b)) * (∑ b ∈ S, star (F b))) by
      dsimp only [z]; rw [star_sum]; ring, sum_mul_sum, sum_mul_sum,
      ← sum_product', ← sum_product', sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun _ _ ↦ by dsimp [g, F]; ring, ← Complex.re_sum]
  rw [sum_comm, Complex.re_sum]
  let isDiag : (ℕ × ℕ) × (ℕ × ℕ) → Prop :=
    fun t ↦ (t.1.1 = t.2.1 ∧ t.1.2 = t.2.2) ∨ (t.1.1 = t.2.2 ∧ t.1.2 = t.2.1)
  have hterm_le : ∀ t ∈ T4, (∑ x ∈ range (p ^ 2), g t.1.1 t.1.2 t.2.1 t.2.2 x).re ≤
      (if isDiag t then (p : ℝ) ^ 2 else 0) + 2 * (p : ℝ) := fun t ht ↦ by
    set P := fourthMomentPoly (t.1.1 : ZMod p) (t.1.2 : ZMod p) (t.2.1 : ZMod p) (t.2.2 : ZMod p)
    have hsplit : (∑ x ∈ range (p ^ 2), g t.1.1 t.1.2 t.2.1 t.2.2 x).re ≤
        ∑ b₀ ∈ range p, if P.eval (b₀ : ZMod p) = 0 then (p : ℝ) else 0 := by
      rw [show ∑ x ∈ range (p ^ 2), g t.1.1 t.1.2 t.2.1 t.2.2 x =
          ∑ b₀ ∈ range p, ∑ a ∈ range p, g t.1.1 t.1.2 t.2.1 t.2.2 (a * p + b₀) by
        rw [← sum_product']
        refine sum_nbij' (fun x ↦ (x % p, x / p)) (fun ab ↦ ab.2 * p + ab.1)
          (fun x hx ↦ mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hp.pos),
            mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa [sq] using mem_range.mp hx))⟩)
          (fun ab hab ↦ by simp only [mem_product, mem_range] at hab ⊢; nlinarith [sq p])
          (fun x _ ↦ Nat.div_add_mod' x p) (fun ab hab ↦ by
            simp only [mem_product, mem_range] at hab; ext <;> dsimp
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hab.1]
            · rw [mul_comm ab.2 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hab.1, add_zero])
          (fun x _ ↦ congrArg _ (Nat.div_add_mod' x p).symm), Complex.re_sum]
      refine sum_le_sum fun b₀ _ ↦ (Complex.re_le_norm _).trans ?_
      simpa only [g, φ, P, Nat.cast_add, Nat.cast_mul, add_assoc] using
        norm_sum_range_fourth_fiber hp hm b₀ t.1.1 t.1.2 t.2.1 t.2.2
    refine hsplit.trans ?_; by_cases hd : isDiag t
    · simp only [hd, ↓reduceIte]
      have h1 : (∑ b₀ ∈ range p, if P.eval (b₀ : ZMod p) = 0 then (p : ℝ) else 0) ≤ (p : ℝ) ^ 2 :=
        (sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg p]).trans
          (by rw [sum_const, card_range, nsmul_eq_mul, sq])
      linarith [Nat.cast_nonneg (α := ℝ) p]
    · simp only [hd, ↓reduceIte, zero_add]
      have inj : ∀ {a b}, a ∈ S → b ∈ S → (a : ZMod p) = (b : ZMod p) → a = b := fun ha hb h ↦
        zmod_natCast_inj_Icc hp (mem_Icc.mp ha).1 ((mem_Icc.mp ha).2.trans hB)
          (mem_Icc.mp hb).1 ((mem_Icc.mp hb).2.trans hB) h
      obtain ⟨⟨hh₁, hh₂⟩, ⟨hh₃, hh₄⟩⟩ : (t.1.1 ∈ S ∧ t.1.2 ∈ S) ∧ (t.2.1 ∈ S ∧ t.2.2 ∈ S) := by
        simpa [T4, mem_product] using ht
      have hP0 : P ≠ 0 := fourthMomentPoly_ne_zero_of_not_diag hp hp2 (by
        rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)
        · exact hd (Or.inl ⟨inj hh₁ hh₃ e₁, inj hh₂ hh₄ e₂⟩)
        · exact hd (Or.inr ⟨inj hh₁ hh₄ e₁, inj hh₂ hh₃ e₂⟩))
      have hcard_nat : ((range p).filter (fun b₀ : ℕ ↦ P.eval (b₀ : ZMod p) = 0)).card ≤ 2 :=
        (card_le_card_of_injOn (fun b₀ : ℕ ↦ (b₀ : ZMod p)) (fun b₀ hb₀ ↦ by
            simp only [mem_coe, mem_filter, mem_range] at hb₀
            rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]; exact hb₀.2)
          (fun a ha b hb hab ↦ by
            simp only [mem_coe, mem_filter, mem_range] at ha hb
            have hval := congrArg ZMod.val hab
            rwa [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hval)).trans
          ((Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' P).trans (natDegree_fourthMomentPoly_le _ _ _ _)))
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nat) (Nat.cast_nonneg p)
  have hdiag_card : (T4.filter isDiag).card ≤ 2 * B ^ 2 :=
    (card_le_card (fun t ht ↦ by
      rw [mem_filter] at ht; rw [mem_union]; rcases ht.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (mem_image.mpr ⟨t.1, (mem_product.mp ht.1).1, by ext <;> simp [h1, h2]⟩)
      · exact Or.inr (mem_image.mpr ⟨t.1, (mem_product.mp ht.1).1, by ext <;> simp [h1, h2]⟩) :
      T4.filter isDiag ⊆ (S ×ˢ S).image (fun ab ↦ (ab, ab)) ∪
        (S ×ˢ S).image (fun ab ↦ (ab, (ab.2, ab.1))))).trans ((card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans (by simp [S]; ring_nf; exact le_rfl)))
  refine (sum_le_sum hterm_le).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    show T4.card = B ^ 4 by simp [T4, S]; ring]
  have hdR : ((T4.filter isDiag).card : ℝ) ≤ 2 * (B : ℝ) ^ 2 := by exact_mod_cast hdiag_card
  push_cast; nlinarith [sq_nonneg (p : ℝ)]

end FourthMoment

/-! ### 4. Pólya–Vinogradov Bound for $q = p^2$ -/

section PolyaVinogradov
open Finset

private noncomputable def blockSum (p : ℕ) (m M : ℤ) (N : ℕ) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)), Int.fermatQuotientPhase p m n

private lemma norm_blockSum_le (p : ℕ) (m M : ℤ) (N : ℕ) : ‖blockSum p m M N‖ ≤ (N : ℝ) :=
  (norm_sum_le _ _).trans ((sum_le_sum fun n _ ↦ norm_fermatQuotientPhase_le_one p m n).trans
    (by rw [sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc, add_sub_cancel_left]; simp))

private lemma blockSum_add (p : ℕ) (m M : ℤ) (N₁ N₂ : ℕ) :
    blockSum p m M (N₁ + N₂) = blockSum p m M N₁ + blockSum p m (M + (N₁ : ℤ)) N₂ := by
  unfold blockSum; rw [show Ioc M (M + ((N₁ + N₂ : ℕ) : ℤ)) =
      Ioc M (M + (N₁ : ℤ)) ∪ Ioc (M + (N₁ : ℤ)) (M + (N₁ : ℤ) + (N₂ : ℤ)) by
    rw [Nat.cast_add, ← add_assoc]
    exact (Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm, sum_union
      (disjoint_left.mpr fun _ h1 h2 ↦ by rw [mem_Ioc] at h1 h2; omega)]

private lemma fermatQuotientExpSum_eq_blockSum {Y : ℝ} (hY : 0 ≤ Y) (p : ℕ) (m : ℤ) (X : ℝ) :
    Int.fermatQuotientExpSum p m X Y = blockSum p m ⌊X⌋ (⌊X + Y⌋ - ⌊X⌋).toNat := by
  rw [fermatQuotientExpSum_def, blockSum,
    Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono (by linarith))), add_sub_cancel]

private lemma fermatQuotientExpSum_eq_blockSum_mod_sq {p : ℕ} (hp : p.Prime)
    {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (X : ℝ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ (M' : ℤ) (r : ℕ), r < p ^ 2 ∧ Int.fermatQuotientExpSum p m X Y = blockSum p m M' r := by
  rw [fermatQuotientExpSum_eq_blockSum hY]; let N := (⌊X + Y⌋ - ⌊X⌋).toNat
  refine ⟨⌊X⌋ + ((N / p ^ 2 : ℕ) : ℤ) * (p : ℤ) ^ 2, N % p ^ 2, Nat.mod_lt N (pow_pos hp.pos 2), ?_⟩
  rw [show blockSum p m ⌊X⌋ N = blockSum p m ⌊X⌋ (N / p ^ 2 * p ^ 2) +
      blockSum p m (⌊X⌋ + ((N / p ^ 2 * p ^ 2 : ℕ) : ℤ)) (N % p ^ 2) by
    conv_lhs => rw [← Nat.div_add_mod' N (p ^ 2)]; exact blockSum_add p m ⌊X⌋ _ _,
    show blockSum p m ⌊X⌋ (N / p ^ 2 * p ^ 2) = 0 by
      unfold blockSum; rw [Nat.cast_mul, Nat.cast_pow]
      exact sum_Ioc_fermatQuotientPhase_sq_mul hp hm ⌊X⌋ (N / p ^ 2),
    zero_add, Nat.cast_mul, Nat.cast_pow]

private lemma harmonic_Icc_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ Icc 1 n, (1 / (u : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext u; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne',
      show 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) by
        push_cast; field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]; ring] at h1
    linarith

private lemma norm_sum_range_stdExp_div_le {p t : ℕ} (hp : p.Prime)
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ p - 1) (k : ℕ) :
    ‖∑ j ∈ range k, CircleMethod.stdExp (((j : ℝ) * (t : ℝ)) / (p : ℝ))‖ ≤
      (p : ℝ) / (2 * ((if t ≤ p / 2 then t else p - t : ℕ) : ℝ)) := by
  set d : ℕ := if t ≤ p / 2 then t else p - t; set θ : ℝ := (t : ℝ) / (p : ℝ)
  set ζ : ℂ := CircleMethod.stdExp θ; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by dsimp [d]; split_ifs <;> omega)
  have h2d_le : (2 : ℝ) * (d : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (show 2 * d ≤ p by dsimp [d]; split_ifs <;> omega)
  have hprod : ‖1 - ζ‖ * ‖∑ j ∈ range k,
      CircleMethod.stdExp (((j : ℝ) * (t : ℝ)) / (p : ℝ))‖ ≤ 2 := by
    rw [← norm_mul, show (1 - ζ) * ∑ j ∈ range k,
        CircleMethod.stdExp (((j : ℝ) * (t : ℝ)) / (p : ℝ)) = 1 - ζ ^ k by
      simp_rw [show ∀ j : ℕ, CircleMethod.stdExp (((j : ℝ) * (t : ℝ)) / (p : ℝ)) = ζ ^ j from
        fun j ↦ by rw [mul_div_assoc, CircleMethod.stdExp_nat_mul]]
      simpa [mul_comm] using geom_sum_mul_neg ζ k]
    exact (norm_sub_le _ _).trans (by
      rw [norm_one, norm_pow, CircleMethod.norm_stdExp, one_pow]; norm_num)
  have hd_eq : Real.distInt θ = (d : ℝ) / (p : ℝ) := by
    have hdp_le : (d : ℝ) / (p : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hp_pos (by norm_num)).mpr (by linarith)
    by_cases hhalf : t ≤ p / 2
    · have hd' : d = t := by simp [d, hhalf]
      rw [Real.distInt_eq_abs_of_abs_le_half, abs_of_nonneg (by positivity), hd']
      dsimp [θ]; rwa [abs_of_nonneg (by positivity), ← hd']
    · have hd' : d = p - t := by simp [d, hhalf]
      have hsub : θ - 1 = -((d : ℝ) / (p : ℝ)) := by
        rw [show (d : ℝ) = (p : ℝ) - (t : ℝ) by rw [hd', Nat.cast_sub (by omega)]]
        dsimp [θ]; field_simp [hp_pos.ne']; ring
      rw [← Real.distInt_sub_one, Real.distInt_eq_abs_of_abs_le_half, hsub, abs_neg,
        abs_of_nonneg (by positivity)]; rwa [hsub, abs_neg, abs_of_nonneg (by positivity)]
  have hmul : 4 * ((d : ℝ) / (p : ℝ)) *
      ‖∑ j ∈ range k, CircleMethod.stdExp (((j : ℝ) * (t : ℝ)) / (p : ℝ))‖ ≤ 2 :=
    (mul_le_mul_of_nonneg_right
      (hd_eq ▸ CircleMethod.four_mul_distInt_le_norm_one_sub_stdExp θ) (norm_nonneg _)).trans hprod
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
  have : 4 * ((d : ℝ) / (p : ℝ)) * (p : ℝ) = 4 * (d : ℝ) := by field_simp [hp_pos.ne']
  have := mul_le_mul_of_nonneg_right hmul hp_pos.le; nlinarith

/-- **Pólya–Vinogradov bound for prime-square Fermat-quotient sums**: for every prime $p$,
every frequency $m \in \mathbb{Z}$ with $p \nmid m$, every $X \in \mathbb{R}$, and every $Y \ge 0$,
\[
  |S_p(m; X, Y)| \le 4 p \log p.
\] -/
theorem norm_fermatQuotientExpSum_le_polya_vinogradov {p : ℕ} (hp : p.Prime)
    {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (X : ℝ) {Y : ℝ} (hY : 0 ≤ Y) :
    ‖Int.fermatQuotientExpSum p m X Y‖ ≤ 4 * (p : ℝ) * Real.log (p : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨M', r, hr, hsum_eq⟩ := fermatQuotientExpSum_eq_blockSum_mod_sq hp hm X hY
  rw [hsum_eq]; let k := r / p; let s := r % p
  rw [show blockSum p m M' r = blockSum p m M' (k * p) + blockSum p m (M' + ((k * p : ℕ) : ℤ)) s by
    conv_lhs => rw [← Nat.div_add_mod' r p]; exact blockSum_add p m M' (k * p) s]
  have htail : ‖blockSum p m (M' + ((k * p : ℕ) : ℤ)) s‖ ≤ (p : ℝ) :=
    (norm_blockSum_le p m _ s).trans (by exact_mod_cast (Nat.mod_lt r hp.pos).le)
  have hmain_eq : ∀ k' : ℕ, blockSum p m M' (k' * p) = ∑ b ∈ Icc 1 p, ∑ j ∈ range k',
      Int.fermatQuotientPhase p m ((j : ℤ) * (p : ℤ) + (M' + (b : ℤ))) := fun k' ↦ by
    induction k' with
    | zero => simp [blockSum]
    | succ k' ih =>
      rw [Nat.succ_mul, blockSum_add, ih]
      simp_rw [sum_range_succ, sum_add_distrib]; congr 1; unfold blockSum
      exact sum_nbij' (fun n ↦ (n - (M' + ((k' * p : ℕ) : ℤ))).toNat)
        (fun b ↦ (M' + ((k' * p : ℕ) : ℤ)) + (b : ℤ))
        (fun _ hn ↦ by rw [mem_Ioc] at hn; rw [mem_Icc]; omega)
        (fun _ hb ↦ by rw [mem_Icc] at hb; rw [mem_Ioc]; omega)
        (fun _ hn ↦ by rw [mem_Ioc] at hn; omega) (fun _ hb ↦ by rw [mem_Icc] at hb; omega)
        (fun _ hn ↦ by rw [mem_Ioc] at hn; congr 1; push_cast; omega)
  have hmain_bound : ‖blockSum p m M' (k * p)‖ ≤ (p : ℝ) * (1 + Real.log (p : ℝ)) := by
    let U := (Icc 1 p).filter (fun b : ℕ ↦ ¬ (p : ℤ) ∣ M' + (b : ℤ))
    let G : ℕ → ℝ := fun t ↦ ‖∑ j ∈ range k, CircleMethod.stdExp (((j : ℝ) * (t : ℝ)) / (p : ℝ))‖
    let f : ℕ → ℕ := fun b ↦ ((-m : ZMod p) * ((M' + (b : ℤ) : ℤ) : ZMod p)⁻¹).val
    rw [hmain_eq k, show (∑ b ∈ Icc 1 p, ∑ j ∈ range k,
          Int.fermatQuotientPhase p m ((j : ℤ) * (p : ℤ) + (M' + (b : ℤ)))) =
        ∑ b ∈ U, ∑ j ∈ range k,
          Int.fermatQuotientPhase p m ((j : ℤ) * (p : ℤ) + (M' + (b : ℤ))) by
      rw [sum_filter]; refine sum_congr rfl fun b _ ↦ ?_
      by_cases hd : (p : ℤ) ∣ M' + (b : ℤ)
      · simp only [hd, not_true_eq_false, ↓reduceIte]
        exact sum_eq_zero fun _ _ ↦ fermatQuotientPhase_of_dvd (dvd_add (dvd_mul_left _ _) hd) m
      · simp [hd]]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_congr rfl (fun b hb ↦ by
      have hnd := (mem_filter.mp hb).2
      rw [show (∑ j ∈ range k, Int.fermatQuotientPhase p m ((j : ℤ) * (p : ℤ) + (M' + (b : ℤ)))) =
          Int.fermatQuotientPhase p m (M' + (b : ℤ)) *
            ∑ j ∈ range k, CircleMethod.stdExp (((j : ℝ) * ((f b : ℕ) : ℝ)) / (p : ℝ)) by
        rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
        rw [fermatQuotientPhase_mul_prime_add hp hnd m j]; congr 1
        obtain ⟨q', hq'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
          (by simp [f] : ((-(m * (((M' + (b : ℤ) : ℤ) : ZMod p)⁻¹.val : ℤ)) : ℤ) : ZMod p) =
            (((f b : ℕ) : ℤ) : ZMod p))
        have hdiff : -((m : ℝ) * (((M' + (b : ℤ) : ℤ) : ZMod p)⁻¹.val : ℝ)) =
            ((f b : ℕ) : ℝ) - (p : ℝ) * (q' : ℝ) := by
          exact_mod_cast (show -(m * (((M' + (b : ℤ) : ℤ) : ZMod p)⁻¹.val : ℤ)) =
            (f b : ℤ) - (p : ℤ) * q' by linear_combination -hq')
        simp only [Int.cast_natCast]
        rw [show -(((m : ℝ) * (j : ℝ) * (((M' + (b : ℤ) : ℤ) : ZMod p)⁻¹.val : ℝ)) / (p : ℝ)) =
            ((j : ℝ) * ((f b : ℕ) : ℝ)) / (p : ℝ) - (((j : ℤ) * q' : ℤ) : ℝ) by
          rw [← neg_div, show -((m : ℝ) * (j : ℝ) * (((M' + (b : ℤ) : ℤ) : ZMod p)⁻¹.val : ℝ)) =
            (j : ℝ) * (-((m : ℝ) * (((M' + (b : ℤ) : ℤ) : ZMod p)⁻¹.val : ℝ))) by ring, hdiff]
          push_cast; field_simp [Nat.cast_ne_zero.mpr hp.ne_zero],
          CircleMethod.stdExp_sub_intCast],
        norm_mul, norm_fermatQuotientPhase_of_not_dvd hnd, one_mul] :
      ∀ b ∈ U, ‖∑ j ∈ range k,
        Int.fermatQuotientPhase p m ((j : ℤ) * (p : ℤ) + (M' + (b : ℤ)))‖ = G (f b))]
    have hm_ne : (-m : ZMod p) ≠ 0 := fun h ↦
      hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp (neg_eq_zero.mp (by simpa using h)))
    rw [show ∑ b ∈ U, G (f b) = ∑ t ∈ Icc 1 (p - 1), G t by
      refine sum_nbij f (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ hfeq ↦ ?_)
        (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [U, mem_filter, mem_Icc] at hb; rw [mem_Icc]
        have hne_f := mul_ne_zero hm_ne (inv_ne_zero (fun h ↦
          hb.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)))
        have : 0 < f b := Nat.pos_of_ne_zero fun h0 ↦ hne_f ((ZMod.val_eq_zero _).mp h0)
        have hf_lt : f b < p := ZMod.val_lt _; omega
      · simp only [U, mem_coe, mem_filter, mem_Icc] at hb₁ hb₂
        exact zmod_natCast_inj_Icc hp hb₁.1.1 hb₁.1.2 hb₂.1.1 hb₂.1.2 (add_left_cancel (by
          simpa using inv_injective (mul_left_cancel₀ hm_ne (ZMod.val_injective p hfeq)) :
            (M' : ZMod p) + b₁ = M' + b₂))
      · rw [mem_coe, mem_Icc] at ht
        have ht_lt : t < p := by have := hp.two_le; omega
        have ht_ne : (t : ZMod p) ≠ 0 := fun h0 ↦ by
          have := (ZMod.val_eq_zero (t : ZMod p)).mpr h0
          rw [ZMod.val_natCast_of_lt ht_lt] at this; omega
        let z : ZMod p := (-m : ZMod p) * (t : ZMod p)⁻¹ - (M' : ZMod p)
        let b : ℕ := if z.val = 0 then p else z.val
        have hMb : ((M' + (b : ℤ) : ℤ) : ZMod p) = (-m : ZMod p) * (t : ZMod p)⁻¹ := by
          have hb_cast : (b : ZMod p) = z := by
            dsimp [b]; split_ifs with hz0
            · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero z).mp hz0).symm
            · exact ZMod.natCast_zmod_val z
          push_cast; rw [hb_cast]; dsimp [z]; ring
        refine ⟨b, mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr (by
          dsimp [b]; split_ifs with hz0; · exact ⟨hp.pos, le_rfl⟩
          · have := ZMod.val_lt z; omega), fun hd ↦ mul_ne_zero hm_ne (inv_ne_zero ht_ne)
            (hMb.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd))⟩), ?_⟩
        dsimp [f]; rw [hMb, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul,
          ZMod.val_natCast_of_lt ht_lt]]
    let H : ℕ → ℝ := fun u ↦ (p : ℝ) / (2 * (u : ℝ))
    refine (sum_le_sum fun t ht ↦ norm_sum_range_stdExp_div_le hp
      (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 k).trans ?_
    rw [← sum_filter_add_sum_filter_not (Icc 1 (p - 1)) (· ≤ p / 2)]
    let L := (Icc 1 (p - 1)).filter (· ≤ p / 2)
    let R := (Icc 1 (p - 1)).filter (fun t ↦ ¬ t ≤ p / 2)
    have hL : (∑ t ∈ L, (p : ℝ) / (2 * ((if t ≤ p / 2 then t else p - t : ℕ) : ℝ))) ≤
        ∑ u ∈ Icc 1 (p / 2), H u := by
      rw [show (∑ t ∈ L, (p : ℝ) / (2 * ((if t ≤ p / 2 then t else p - t : ℕ) : ℝ))) =
          ∑ t ∈ L, H t from sum_congr rfl fun t ht ↦ by simp [H, (mem_filter.mp ht).2]]
      exact sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
        rw [mem_filter, mem_Icc] at ht; exact mem_Icc.mpr ⟨ht.1.1, ht.2⟩)
        (fun _ _ _ ↦ by positivity)
    have hR : (∑ t ∈ R, (p : ℝ) / (2 * ((if t ≤ p / 2 then t else p - t : ℕ) : ℝ))) ≤
        ∑ u ∈ Icc 1 (p / 2), H u := by
      rw [show (∑ t ∈ R, (p : ℝ) / (2 * ((if t ≤ p / 2 then t else p - t : ℕ) : ℝ))) =
          ∑ t ∈ R, H (p - t) from sum_congr rfl fun t ht ↦ by simp [H, (mem_filter.mp ht).2],
        show ∑ t ∈ R, H (p - t) = ∑ u ∈ R.image (fun t ↦ p - t), H u from
          (sum_image fun a ha b hb hab ↦ by
            rw [mem_coe, mem_filter, mem_Icc] at ha hb; omega).symm]
      exact sum_le_sum_of_subset_of_nonneg (fun u hu ↦ by
        rcases mem_image.mp hu with ⟨t, ht, rfl⟩
        rw [mem_filter, mem_Icc] at ht; rw [mem_Icc]; omega) (fun _ _ _ ↦ by positivity)
    have hlog_le : Real.log ((p / 2 : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by have := hp.two_le; omega))
        (by exact_mod_cast Nat.div_le_self p 2)
    exact (add_le_add hL hR).trans (by
      rw [show (∑ u ∈ Icc 1 (p / 2), H u) + (∑ u ∈ Icc 1 (p / 2), H u) =
          (p : ℝ) * ∑ u ∈ Icc 1 (p / 2), (1 / (u : ℝ)) by
        rw [← two_mul, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
      exact mul_le_mul_of_nonneg_left
        ((harmonic_Icc_le_one_add_log (by have := hp.two_le; omega)).trans (by linarith))
        (by positivity))
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log (p : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ (p : ℝ))]
  have hadd := (norm_add_le _ _).trans (add_le_add hmain_bound htail)
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

end PolyaVinogradov

/-! ### 5. Unconditional Burgess ($r = 2$) Short-Interval Bound -/

section BurgessShortInterval
open Finset

private lemma blockSum_shift_identity (p : ℕ) (m M : ℤ) {N h : ℕ} (hh : h ≤ N) :
    blockSum p m M N - blockSum p m (M + (h : ℤ)) N =
      blockSum p m M h - blockSum p m (M + (N : ℤ)) h := by
  have h1 : blockSum p m M N = blockSum p m M h + blockSum p m (M + (h : ℤ)) (N - h) := by
    conv_lhs => rw [← Nat.add_sub_of_le hh]; exact blockSum_add p m M h (N - h)
  have h2 : blockSum p m (M + (h : ℤ)) N =
      blockSum p m (M + (h : ℤ)) (N - h) + blockSum p m (M + (N : ℤ)) h := by
    conv_lhs => rw [← Nat.sub_add_cancel hh]
    rw [blockSum_add, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hh]
  linear_combination h1 - h2

private lemma sum_Icc_gcd_div_le {A : ℕ} (hA : 1 ≤ A) :
    ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A, (Nat.gcd a₁ a₂ : ℝ) / (a₁ : ℝ) ≤
      (A : ℝ) * (1 + Real.log (A : ℝ)) ^ 2 := by
  let S := Icc 1 A
  have hswap : (∑ a₁ ∈ S, ∑ a₂ ∈ S, ∑ g ∈ S.filter (fun g ↦ g ∣ a₁ ∧ g ∣ a₂), (g : ℝ) / (a₁ : ℝ)) =
      ∑ g ∈ S, (∑ a₁ ∈ S.filter (g ∣ ·), (g : ℝ) / (a₁ : ℝ)) * ((S.filter (g ∣ ·)).card : ℝ) := by
    simp_rw [sum_filter]; conv_lhs => arg 2; ext a₁; rw [sum_comm]
    rw [sum_comm]; refine sum_congr rfl fun g _ ↦ ?_
    rw [card_filter, Nat.cast_sum, sum_mul]; refine sum_congr rfl fun a₁ _ ↦ ?_; rw [mul_sum]
    exact sum_congr rfl fun a₂ _ ↦ by
      by_cases h1 : g ∣ a₁ <;> by_cases h2 : g ∣ a₂ <;> simp [h1, h2]
  have hinner : ∀ g ∈ S,
      (∑ a₁ ∈ S.filter (g ∣ ·), (g : ℝ) / (a₁ : ℝ)) * ((S.filter (g ∣ ·)).card : ℝ) ≤
        ((A : ℝ) / (g : ℝ)) * (∑ u ∈ S, (1 / (u : ℝ))) := fun g hg ↦ by
    rw [mem_Icc] at hg; have hg_pos : 0 < g := by omega
    have himg : S.filter (g ∣ ·) = (Icc 1 (A / g)).image (g * ·) := by
      ext a; simp only [mem_filter, mem_Icc, mem_image, S]; constructor
      · rintro ⟨⟨ha₁, ha₂⟩, u, rfl⟩
        refine ⟨u, ⟨?_, (Nat.le_div_iff_mul_le hg_pos).mpr (by rwa [mul_comm])⟩, rfl⟩
        by_contra hu; push Not at hu; interval_cases u; simp at ha₁
      · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
        have hle := (Nat.le_div_iff_mul_le hg_pos).mp hu₂; rw [mul_comm] at hle
        exact ⟨⟨by nlinarith, hle⟩, dvd_mul_right g u⟩
    have hcard : ((S.filter (g ∣ ·)).card : ℝ) ≤ (A : ℝ) / (g : ℝ) := by
      rw [himg, card_image_of_injective _ (mul_right_injective₀ hg_pos.ne'), Nat.card_Icc,
        Nat.add_sub_cancel, le_div_iff₀ (Nat.cast_pos.mpr hg_pos)]
      exact_mod_cast Nat.div_mul_le_self A g
    have hsum : (∑ a₁ ∈ S.filter (g ∣ ·), (g : ℝ) / (a₁ : ℝ)) ≤ ∑ u ∈ S, (1 / (u : ℝ)) := by
      rw [himg, sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hg_pos.ne' h),
        show (∑ u ∈ Icc 1 (A / g), (g : ℝ) / ((g * u : ℕ) : ℝ)) =
            ∑ u ∈ Icc 1 (A / g), (1 / (u : ℝ)) from sum_congr rfl fun u _ ↦ by
          rw [Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr hg_pos.ne']]
      exact sum_le_sum_of_subset_of_nonneg (fun u hu ↦ by
        rw [mem_Icc] at hu ⊢; exact ⟨hu.1, hu.2.trans (Nat.div_le_self A g)⟩)
        (fun _ _ _ ↦ by positivity)
    exact (mul_le_mul hsum hcard (by positivity) (sum_nonneg fun _ _ ↦ by positivity)).trans
      (mul_comm _ _).le
  refine ((sum_le_sum fun a₁ ha₁ ↦ sum_le_sum fun a₂ ha₂ ↦ by
    rw [mem_Icc] at ha₁ ha₂
    exact single_le_sum (f := fun g : ℕ ↦ (g : ℝ) / (a₁ : ℝ)) (fun _ _ ↦ by positivity)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left a₂ (by omega),
        (Nat.gcd_le_left a₂ (by omega)).trans ha₁.2⟩,
        Nat.gcd_dvd_left a₁ a₂, Nat.gcd_dvd_right a₁ a₂⟩)).trans
    (hswap.le.trans (sum_le_sum hinner))).trans ((show
      (∑ g ∈ S, ((A : ℝ) / (g : ℝ)) * (∑ u ∈ S, (1 / (u : ℝ)))) =
        (A : ℝ) * (∑ u ∈ S, (1 / (u : ℝ))) ^ 2 by
      rw [← sum_mul, sq, ← mul_assoc]; congr 1
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
      (harmonic_Icc_le_one_add_log hA) 2) (by positivity)))

private lemma burgess_pair_card_le {p A N a₁ a₂ : ℕ} (hp : p.Prime)
    (hAp : A < p) (h2AN : 2 * A * N < p ^ 2) (ha₁ : a₁ ∈ Icc 1 A) (ha₂ : a₂ ∈ Icc 1 A) (M : ℤ) :
    ((range (p ^ 2)).filter (fun x : ℕ ↦
      (∃ n₁ ∈ Ioc M (M + (N : ℤ)), (n₁ : ZMod (p ^ 2)) = (a₁ : ZMod (p ^ 2)) * x) ∧
      (∃ n₂ ∈ Ioc M (M + (N : ℤ)), (n₂ : ZMod (p ^ 2)) = (a₂ : ZMod (p ^ 2)) * x))).card ≤
      1 + 2 * (N / (a₁ / Nat.gcd a₁ a₂)) := by
  classical
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩; rw [mem_Icc] at ha₁ ha₂
  set g := Nat.gcd a₁ a₂; set a₁' := a₁ / g; set a₂' := a₂ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a₂ (by omega)
  have ha₁_eq : g * a₁' = a₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ a₂)
  have ha₂_eq : g * a₂' = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ a₂)
  have ha₁'_pos : 0 < a₁' := Nat.div_pos (Nat.gcd_le_left a₂ (by omega)) hg_pos
  have hcop_a₁p : Nat.Coprime a₁ (p ^ 2) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2
  have hcop_g : Nat.Coprime g (p ^ 2) := hcop_a₁p.coprime_dvd_left (Nat.gcd_dvd_left a₁ a₂)
  have hcop_a₁' : Nat.Coprime a₁' (p ^ 2) := hcop_a₁p.coprime_dvd_left ⟨g, by rw [mul_comm, ha₁_eq]⟩
  set S := (range (p ^ 2)).filter (fun x : ℕ ↦
    (∃ n₁ ∈ Ioc M (M + (N : ℤ)), (n₁ : ZMod (p ^ 2)) = (a₁ : ZMod (p ^ 2)) * x) ∧
    (∃ n₂ ∈ Ioc M (M + (N : ℤ)), (n₂ : ZMod (p ^ 2)) = (a₂ : ZMod (p ^ 2)) * x))
  rcases S.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩; · rw [hE, card_empty]; omega
  obtain ⟨⟨n₁₀, hn₁₀I, hn₁₀eq⟩, ⟨n₂₀, hn₂₀I, hn₂₀eq⟩⟩ := (mem_filter.mp hx₀).2
  let tFun : ℕ → ℤ := fun x ↦
    if hx : x ∈ S then (((mem_filter.mp hx).2.1.choose) - n₁₀) / (a₁' : ℤ) else 0
  have ha₁Z : (a₁ : ZMod (p ^ 2)) = (g : ZMod (p ^ 2)) * a₁' := by rw [← Nat.cast_mul, ha₁_eq]
  have ha₂Z : (a₂ : ZMod (p ^ 2)) = (g : ZMod (p ^ 2)) * a₂' := by rw [← Nat.cast_mul, ha₂_eq]
  have hmem_t : ∀ x (hx : x ∈ S), tFun x ∈ Icc (-((N / a₁' : ℕ) : ℤ)) ((N / a₁' : ℕ) : ℤ) ∧
      (tFun x : ZMod (p ^ 2)) = (g : ZMod (p ^ 2)) * ((x : ZMod (p ^ 2)) - x₀) := fun x hx ↦ by
    set n₁ := (mem_filter.mp hx).2.1.choose; have hn₁ := (mem_filter.mp hx).2.1.choose_spec
    obtain ⟨n₂, hn₂I, h2eq⟩ := (mem_filter.mp hx).2.2
    have h1b : |n₁ - n₁₀| ≤ (N : ℤ) := abs_le.mpr (by
      have := mem_Ioc.mp hn₁.1; have := mem_Ioc.mp hn₁₀I; constructor <;> omega)
    have h2b : |n₂ - n₂₀| ≤ (N : ℤ) := abs_le.mpr (by
      have := mem_Ioc.mp hn₂I; have := mem_Ioc.mp hn₂₀I; constructor <;> omega)
    obtain ⟨q', hq'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ 2)).mp
      (by push_cast; rw [hn₁.2, h2eq, hn₁₀eq, hn₂₀eq, ha₁Z, ha₂Z]; ring :
        (((a₂' : ℤ) * (n₁ - n₁₀) : ℤ) : ZMod (p ^ 2)) =
          (((a₁' : ℤ) * (n₂ - n₂₀) : ℤ) : ZMod (p ^ 2)))
    have hcross : (a₂' : ℤ) * (n₁ - n₁₀) = (a₁' : ℤ) * (n₂ - n₂₀) := by
      have h2ANZ : 2 * (A : ℤ) * (N : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast h2AN
      have hp1 := mul_le_mul (by exact_mod_cast (Nat.div_le_self a₁ g).trans ha₁.2 :
        (a₁' : ℤ) ≤ A) h2b (abs_nonneg _) (Int.natCast_nonneg A)
      have hp2 := mul_le_mul (by exact_mod_cast (Nat.div_le_self a₂ g).trans ha₂.2 :
        (a₂' : ℤ) ≤ A) h1b (abs_nonneg _) (Int.natCast_nonneg A)
      have habs := abs_sub ((a₁' : ℤ) * (n₂ - n₂₀)) ((a₂' : ℤ) * (n₁ - n₁₀))
      simp only [abs_mul, Nat.abs_cast] at habs
      have hq'0 : q' = 0 := by
        by_contra hqne
        have : ((p ^ 2 : ℕ) : ℤ) ≤ |(a₁' : ℤ) * (n₂ - n₂₀) - (a₂' : ℤ) * (n₁ - n₁₀)| := by
          rw [hq', abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Int.one_le_abs hqne)
        linarith
      rw [hq'0, mul_zero] at hq'; omega
    have ht_eq : n₁ - n₁₀ = (a₁' : ℤ) * tFun x := by
      simp only [tFun, hx, ↓reduceDIte]
      exact (Int.mul_ediv_cancel' ((Nat.isCoprime_iff_coprime.mpr
        (Nat.coprime_div_gcd_div_gcd hg_pos)).dvd_of_dvd_mul_left ⟨n₂ - n₂₀, by linarith⟩)).symm
    refine ⟨mem_Icc.mpr (abs_le.mp ?_), ((ZMod.isUnit_iff_coprime a₁' (p ^ 2)).mpr
        hcop_a₁').mul_left_cancel (by
      have hcast := congrArg (Int.cast (R := ZMod (p ^ 2))) ht_eq
      push_cast at hcast; rw [← hcast, hn₁.2, hn₁₀eq, ha₁Z]; ring)⟩
    have habs_mul : a₁' * (tFun x).natAbs ≤ N := by
      exact_mod_cast (by
        rw [Int.natCast_natAbs, ← Nat.abs_cast a₁', ← abs_mul, ← ht_eq]; exact h1b :
        (a₁' : ℤ) * ((tFun x).natAbs : ℤ) ≤ (N : ℤ))
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le ha₁'_pos).mpr (by rwa [mul_comm])
  have hle_Icc := card_le_card_of_injOn tFun (fun x hx ↦ mem_coe.mpr (hmem_t x (mem_coe.mp hx)).1)
    (fun x hx y hy hxy ↦ by
      have hx' := mem_coe.mp hx; have hy' := mem_coe.mp hy
      have hz : (g : ZMod (p ^ 2)) * ((x : ZMod (p ^ 2)) - x₀) = (g : ZMod (p ^ 2)) * (y - x₀) := by
        rw [← (hmem_t x hx').2, ← (hmem_t y hy').2, hxy]
      have hval := congrArg ZMod.val
        (sub_left_inj.mp (((ZMod.isUnit_iff_coprime g (p ^ 2)).mpr hcop_g).mul_left_cancel hz))
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx').1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy').1)] at hval)
  rw [Int.card_Icc] at hle_Icc; omega

private lemma burgess_nu_second_moment_le {p A N : ℕ} (hp : p.Prime)
    (hA₁ : 1 ≤ A) (hAp : A < p) (hAN : A ≤ N) (h2AN : 2 * A * N < p ^ 2) (M : ℤ) :
    ∑ x ∈ range (p ^ 2), (((Icc 1 A ×ˢ Ioc M (M + (N : ℤ))).filter
      (fun an ↦ (an.2 : ZMod (p ^ 2)) = (an.1 : ZMod (p ^ 2)) * x)).card : ℝ) ^ 2 ≤
      4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by
  classical
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let I := Ioc M (M + (N : ℤ)); let R := range (p ^ 2)
  let P : ℕ → ℕ → ℤ → Prop := fun a x n ↦ (n : ZMod (p ^ 2)) = (a : ZMod (p ^ 2)) * x
  let c : ℕ → ℕ → ℕ := fun a x ↦ (I.filter (P a x)).card
  have hnu_eq : ∀ x : ℕ, (((Icc 1 A ×ˢ I).filter (fun an ↦ P an.1 x an.2)).card : ℝ) =
      ∑ a ∈ Icc 1 A, (c a x : ℝ) := fun x ↦ by
    rw [card_filter, sum_product, Nat.cast_sum]
    exact sum_congr rfl fun a _ ↦ by dsimp only [c]; rw [card_filter]
  have hc_le_one : ∀ a x : ℕ, c a x ≤ 1 := fun a x ↦ card_le_one.mpr fun n₁ hn₁ n₂ hn₂ ↦ by
    simp only [mem_filter, I, mem_Ioc, P] at hn₁ hn₂
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub n₁ n₂ (p ^ 2)).mp
      (hn₁.2.trans hn₂.2.symm)
    have hN_lt : N < p ^ 2 := by nlinarith
    have hdiff : |n₂ - n₁| < ((p ^ 2 : ℕ) : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have : ((p ^ 2 : ℕ) : ℤ) ≤ |n₂ - n₁| := by
        rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Int.one_le_abs hkne)
      omega
    rw [hk0, mul_zero] at hk; omega
  change ∑ x ∈ R, (((Icc 1 A ×ˢ I).filter (fun an ↦ P an.1 x an.2)).card : ℝ) ^ 2 ≤ _
  rw [show (∑ x ∈ R, (((Icc 1 A ×ˢ I).filter (fun an ↦ P an.1 x an.2)).card : ℝ) ^ 2) =
      ∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A, ∑ x ∈ R, (c a₁ x : ℝ) * (c a₂ x : ℝ) by
    simp_rw [hnu_eq, sq, sum_mul, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm]
  have hpair : ∀ a₁ ∈ Icc 1 A, ∀ a₂ ∈ Icc 1 A, ∑ x ∈ R, (c a₁ x : ℝ) * (c a₂ x : ℝ) ≤
      1 + 2 * (N : ℝ) * (Nat.gcd a₁ a₂ : ℝ) / (a₁ : ℝ) := fun a₁ ha₁ a₂ ha₂ ↦ by
    let S := R.filter (fun x : ℕ ↦ (∃ n₁ ∈ I, P a₁ x n₁) ∧ (∃ n₂ ∈ I, P a₂ x n₂))
    have hsum_le : ∑ x ∈ R, (c a₁ x : ℝ) * (c a₂ x : ℝ) ≤ (S.card : ℝ) := by
      rw [show (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) by simp, sum_filter]
      refine sum_le_sum fun x _ ↦ ?_
      have hpos : ∀ a : ℕ, 0 < c a x ↔ ∃ n ∈ I, P a x n :=
        fun a ↦ by simp [c, card_pos, Finset.Nonempty]
      by_cases hx : (∃ n₁ ∈ I, P a₁ x n₁) ∧ (∃ n₂ ∈ I, P a₂ x n₂)
      · simp only [hx.1, hx.2, and_self, ↓reduceIte]
        exact (mul_le_mul (by exact_mod_cast hc_le_one a₁ x : (c a₁ x : ℝ) ≤ 1)
          (by exact_mod_cast hc_le_one a₂ x : (c a₂ x : ℝ) ≤ 1)
          (Nat.cast_nonneg _) zero_le_one).trans (by norm_num)
      · simp only [hx, ↓reduceIte]; by_cases h1 : c a₁ x = 0; · simp [h1]
        · have h2 : c a₂ x = 0 := by
            by_contra h2ne
            exact hx ⟨(hpos a₁).mp (Nat.pos_of_ne_zero h1), (hpos a₂).mp (Nat.pos_of_ne_zero h2ne)⟩
          simp [h2]
    have hScard : (S.card : ℝ) ≤ 1 + 2 * ((N / (a₁ / Nat.gcd a₁ a₂) : ℕ) : ℝ) := by
      norm_cast; exact burgess_pair_card_le hp hAp h2AN ha₁ ha₂ M
    have hdiv_le : ((N / (a₁ / Nat.gcd a₁ a₂) : ℕ) : ℝ) ≤
        (N : ℝ) * (Nat.gcd a₁ a₂ : ℝ) / (a₁ : ℝ) := by
      set d := a₁ / Nat.gcd a₁ a₂
      have h1 : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N d
      have ha₁R : (Nat.gcd a₁ a₂ : ℝ) * (d : ℝ) = (a₁ : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ a₂)
      rw [le_div_iff₀ (Nat.cast_pos.mpr (mem_Icc.mp ha₁).1), ← ha₁R]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.gcd a₁ a₂)]
    linarith [show 2 * ((N : ℝ) * (Nat.gcd a₁ a₂ : ℝ) / (a₁ : ℝ)) =
      2 * (N : ℝ) * (Nat.gcd a₁ a₂ : ℝ) / (a₁ : ℝ) by ring]
  have hlog_le := Real.log_le_log (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < A)
    (by exact_mod_cast hAp.le : (A : ℝ) ≤ p)
  have hlog_nn : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA₁)
  have hsum_step : (∑ a₁ ∈ Icc 1 A, ∑ a₂ ∈ Icc 1 A, ∑ x ∈ R, (c a₁ x : ℝ) * (c a₂ x : ℝ)) ≤
      (A : ℝ) ^ 2 + 2 * (N : ℝ) * ((A : ℝ) * (1 + Real.log (p : ℝ)) ^ 2) :=
    (sum_le_sum fun a₁ ha₁ ↦ sum_le_sum fun a₂ ha₂ ↦ hpair a₁ ha₁ a₂ ha₂).trans (by
      simp_rw [sum_add_distrib, sum_const, Nat.card_Icc, show A + 1 - 1 = A by omega,
        nsmul_eq_mul, mul_one, mul_div_assoc, ← mul_sum]
      rw [show (A : ℝ) * (A : ℝ) = (A : ℝ) ^ 2 by ring]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((sum_Icc_gcd_div_le hA₁).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg A))) (by positivity)))
  have hAN_R : (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAN
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) N),
    show 0 ≤ (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 by positivity,
    show 1 ≤ (1 + Real.log (p : ℝ)) ^ 2 by nlinarith]

private lemma norm_blockSum_burgess {p : ℕ} (hp : p.Prime) (hp_big : 32 ^ 4 ≤ p)
    {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ), N ≤ ⌊(p : ℝ) ^ (5 / 4 : ℝ)⌋₊ → ∀ (M : ℤ),
      ‖blockSum p m M N‖ ≤
        16 * Real.sqrt (N : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (1 + Real.log (p : ℝ)) := by
  classical
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos; have hp2 : p ≠ 2 := by omega
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hsqrt_log : 1 ≤ Real.sqrt (1 + Real.log (p : ℝ)) := Real.one_le_sqrt.mpr (by linarith)
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN_le M; by_cases hsmall : (N : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ)
    · have hsqrt_le : Real.sqrt (N : ℝ) ≤ (p : ℝ) ^ (3 / 8 : ℝ) :=
        (Real.sqrt_le_sqrt hsmall).trans (by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]; norm_num)
      have h1 : ‖blockSum p m M N‖ ≤ Real.sqrt (N : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) :=
        (norm_blockSum_le p m M N).trans (by
          conv_lhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
          exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
      nlinarith [show 0 ≤ Real.sqrt (N : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) by positivity]
    · push Not at hsmall
      have hNR_le : (N : ℝ) ≤ (p : ℝ) ^ (5 / 4 : ℝ) :=
        (Nat.le_floor_iff (Real.rpow_nonneg hp_pos.le _)).mp hN_le
      set B : ℕ := ⌊Real.sqrt (p : ℝ)⌋₊; set A : ℕ := N / (16 * B)
      have hp14 : (32 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
        (by rw [← Real.rpow_mul (by norm_num)]; norm_num :
          (32 : ℝ) = ((32 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ)).le.trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_big) (by norm_num))
      have hB_ge : 1024 ≤ B := Nat.le_floor (by
        rw [show Real.sqrt (p : ℝ) = ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num]
        nlinarith)
      have hB_le_sqrt : (B : ℝ) ≤ Real.sqrt (p : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hsqrt_le_2B : Real.sqrt (p : ℝ) ≤ 2 * (B : ℝ) := by
        have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
        linarith [Nat.lt_floor_add_one (Real.sqrt (p : ℝ))]
      have hB_le_p : B ≤ p := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
        exact_mod_cast hB_le_sqrt.trans (Real.sqrt_le_iff.mpr ⟨hp_pos.le, by nlinarith⟩)
      have hA_ge_2 : 2 ≤ A := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have h34 : (p : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]; norm_num
        have : 32 * B ≤ N := by
          exact_mod_cast (by nlinarith [Real.sqrt_nonneg (p : ℝ)] : (32 : ℝ) * B ≤ N)
        omega)
      have h16AB : 16 * A * B ≤ N := by
        have h := Nat.div_mul_le_self N (16 * B); change A * (16 * B) ≤ N at h; linarith
      have hN_le_32AB : (N : ℝ) ≤ 32 * (A : ℝ) * (B : ℝ) := by
        have hdm := Nat.div_add_mod' N (16 * B); change A * (16 * B) + N % (16 * B) = N at hdm
        have := Nat.mod_lt N (show 0 < 16 * B by omega)
        exact_mod_cast (show N ≤ 32 * A * B by nlinarith)
      have hA_rpow : (A : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) / 8 := by
        have : 16 * (A : ℝ) * (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast h16AB
        have h54 : (p : ℝ) ^ (5 / 4 : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]; norm_num
        nlinarith [Real.sqrt_pos.mpr hp_pos, Nat.cast_nonneg (α := ℝ) A]
      have hAp : A < p := by
        have hp34 : (p : ℝ) ^ (3 / 4 : ℝ) ≤ (p : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le)
            (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
        exact_mod_cast (hA_rpow.trans_lt (by linarith : (p : ℝ) ^ (3 / 4 : ℝ) / 8 < (p : ℝ)))
      have h2AN : 2 * A * N < p ^ 2 := by
        have hsq : (p : ℝ) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) = (p : ℝ) ^ 2 := by
          rw [← Real.rpow_add hp_pos]; norm_num
        exact_mod_cast (show (2 * A * N : ℝ) < (p : ℝ) ^ 2 by
          nlinarith [Nat.cast_nonneg (α := ℝ) A, Real.rpow_nonneg hp_pos.le (3 / 4 : ℝ)])
      let K : ℝ := Real.sqrt (N : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) * Real.sqrt (1 + Real.log (p : ℝ))
      let IA := Icc 1 A; let IB := Icc 1 B; let I := Ioc M (M + (N : ℤ)); let R := range (p ^ 2)
      have htail_ab : ∀ a ∈ IA, ∀ b ∈ IB,
          ‖blockSum p m M N - blockSum p m (M + ((a * b : ℕ) : ℤ)) N‖ ≤ 8 * K := fun a ha b hb ↦ by
        rw [mem_Icc] at ha hb; have hab_le_AB : a * b ≤ A * B := Nat.mul_le_mul ha.2 hb.2
        have hab_lt_N : a * b < N := by nlinarith
        have h16ab : 16 * ((a * b : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (show 16 * (a * b) ≤ N by nlinarith)
        have hsqrt_ab : Real.sqrt ((a * b : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) / 4 :=
          (Real.sqrt_le_sqrt (by linarith : ((a * b : ℕ) : ℝ) ≤ (N : ℝ) / 16)).trans (by
            rw [Real.sqrt_div (Nat.cast_nonneg N), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)])
        have h1 := ih (a * b) hab_lt_N (hab_lt_N.le.trans hN_le) M
        have h2 := ih (a * b) hab_lt_N (hab_lt_N.le.trans hN_le) (M + (N : ℤ))
        rw [blockSum_shift_identity p m M hab_lt_N.le]
        exact (norm_sub_le _ _).trans (by
          dsimp [K] at *; nlinarith [show 0 ≤ (p : ℝ) ^ (3 / 8 : ℝ) *
            Real.sqrt (1 + Real.log (p : ℝ)) by positivity])
      let ν : ℕ → ℕ := fun x ↦ ((IA ×ˢ I).filter
        (fun an ↦ (an.2 : ZMod (p ^ 2)) = (an.1 : ZMod (p ^ 2)) * x)).card
      let T : ℕ → ℝ := fun x ↦ ‖∑ b ∈ IB, Int.fermatQuotientPhase p m ((x : ℤ) + (b : ℤ))‖
      have hcopA : ∀ a ∈ IA, Nat.Coprime a (p ^ 2) := fun a ha ↦ by
        rw [mem_Icc] at ha; exact ((hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm).pow_right 2
      let phi : ℕ × ℤ → ℕ := fun an ↦ if ha : an.1 ∈ IA then
          ((an.2 : ZMod (p ^ 2)) *
            (((ZMod.unitOfCoprime an.1 (hcopA an.1 ha))⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))).val
        else 0
      have hphi_iff : ∀ an ∈ IA ×ˢ I, ∀ x ∈ R,
          ((an.2 : ZMod (p ^ 2)) = (an.1 : ZMod (p ^ 2)) * x) ↔ phi an = x := by
        intro an han x hx; have ha := (mem_product.mp han).1
        let u : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime an.1 (hcopA an.1 ha)
        have hu_val : (u : ZMod (p ^ 2)) = (an.1 : ZMod (p ^ 2)) := ZMod.coe_unitOfCoprime _ _
        have hu_mul : (u : ZMod (p ^ 2)) * ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        simp only [phi, ha, ↓reduceDIte]; constructor
        · intro heq
          rw [show (an.2 : ZMod (p ^ 2)) * ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = x by
            rw [heq, ← hu_val, mul_comm (u : ZMod (p ^ 2)), mul_assoc, hu_mul, mul_one],
            ZMod.val_natCast_of_lt (mem_range.mp hx)]
        · intro hval
          rw [show (x : ZMod (p ^ 2)) =
              (an.2 : ZMod (p ^ 2)) * ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) by
            rw [← hval, ZMod.natCast_zmod_val], ← hu_val, mul_comm (an.2 : ZMod (p ^ 2)),
            ← mul_assoc, hu_mul, one_mul]
      have hphi_maps : ∀ an ∈ IA ×ˢ I, phi an ∈ R := fun an han ↦ by
        simp only [phi, (mem_product.mp han).1, ↓reduceDIte, R, mem_range]; exact ZMod.val_lt _
      have hnu_sum : ∑ x ∈ R, (ν x : ℝ) = (A : ℝ) * (N : ℝ) := by
        have hfib := sum_fiberwise_of_maps_to (f := fun _ ↦ (1 : ℕ)) hphi_maps
        simp only [sum_const, smul_eq_mul, mul_one] at hfib
        exact_mod_cast ((show ∑ x ∈ R, ν x = (IA ×ˢ I).card by
          rw [← hfib]; refine sum_congr rfl fun x hx ↦ congrArg card ?_
          ext an; simp only [mem_filter]
          exact and_congr_right fun han ↦ hphi_iff an han x hx).trans
          (by simp [IA, I, Int.card_Ioc]))
      have hmain_le_nu : ‖∑ a ∈ IA, ∑ b ∈ IB, blockSum p m (M + ((a * b : ℕ) : ℤ)) N‖ ≤
          ∑ x ∈ R, (ν x : ℝ) * T x := by
        rw [show (∑ a ∈ IA, ∑ b ∈ IB, blockSum p m (M + ((a * b : ℕ) : ℤ)) N) =
            ∑ an ∈ IA ×ˢ I, ∑ b ∈ IB,
              Int.fermatQuotientPhase p m (an.2 + (an.1 : ℤ) * (b : ℤ)) by
          simp_rw [show ∀ a b : ℕ, blockSum p m (M + ((a * b : ℕ) : ℤ)) N =
              ∑ n ∈ I, Int.fermatQuotientPhase p m (n + (a : ℤ) * (b : ℤ)) from fun a b ↦ by
            unfold blockSum
            exact sum_nbij' (fun n ↦ n - (a : ℤ) * (b : ℤ)) (fun n ↦ n + (a : ℤ) * (b : ℤ))
              (fun _ hn ↦ by rw [mem_Ioc] at hn ⊢; push_cast at hn; omega)
              (fun _ hn ↦ by rw [mem_Ioc] at hn ⊢; push_cast; omega)
              (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by congr 1; ring)]
          rw [sum_product]; exact sum_congr rfl fun _ _ ↦ sum_comm]
        refine (norm_sum_le _ _).trans ?_
        rw [sum_congr rfl fun an han ↦ (by
          have ha := (mem_product.mp han).1
          have hndvd : ¬ (p : ℤ) ∣ (an.1 : ℤ) := by
            rw [mem_Icc] at ha; exact_mod_cast Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          have hmod_an := (hphi_iff an han (phi an) (hphi_maps an han)).mpr rfl
          rw [show (∑ b ∈ IB, Int.fermatQuotientPhase p m (an.2 + (an.1 : ℤ) * (b : ℤ))) =
              Int.fermatQuotientPhase p m (an.1 : ℤ) *
                ∑ b ∈ IB, Int.fermatQuotientPhase p m (((phi an : ℕ) : ℤ) + (b : ℤ)) by
            rw [mul_sum]; refine sum_congr rfl fun b _ ↦ ?_
            rw [← fermatQuotientPhase_mul hp]; refine fermatQuotientPhase_modEq_sq hp ?_ m
            rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]; push_cast; rw [hmod_an]; ring,
            norm_mul, norm_fermatQuotientPhase_of_not_dvd hndvd, one_mul] :
          ‖∑ b ∈ IB, Int.fermatQuotientPhase p m (an.2 + (an.1 : ℤ) * (b : ℤ))‖ = T (phi an)),
          ← sum_fiberwise_of_maps_to hphi_maps]
        refine sum_le_sum fun x hx ↦ ?_
        rw [sum_congr rfl fun an han ↦ by rw [(mem_filter.mp han).2], sum_const, nsmul_eq_mul,
          show (IA ×ˢ I).filter (fun an ↦ phi an = x) = (IA ×ˢ I).filter
              (fun an ↦ (an.2 : ZMod (p ^ 2)) = (an.1 : ZMod (p ^ 2)) * x) by
            ext an; simp only [mem_filter]
            exact and_congr_right fun han ↦ (hphi_iff an han x hx).symm]
      let s1 := ∑ x ∈ R, (ν x : ℝ); let s2 := ∑ x ∈ R, (ν x : ℝ) ^ 2
      let s4 := ∑ x ∈ R, T x ^ 4; let sT := ∑ x ∈ R, (ν x : ℝ) * T x
      let sT2 := ∑ x ∈ R, (ν x : ℝ) * T x ^ 2
      have hT4 : s4 ≤ 4 * (p : ℝ) ^ 3 := by
        have hB2 : (B : ℝ) ^ 2 ≤ (p : ℝ) :=
          (pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le_sqrt 2).trans (Real.sq_sqrt hp_pos.le).le
        exact (sum_fourth_moment_fermatQuotientPhase_le hp hp2 hm hB_le_p).trans
          (by nlinarith [show (B : ℝ) ^ 4 ≤ (p : ℝ) ^ 2 by nlinarith])
      have hcs1 : sT ^ 2 ≤ s1 * sT2 := by
        simpa only [sT, s1, sT2, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _)] using sum_mul_sq_le_sq_mul_sq R
          (fun x ↦ Real.sqrt (ν x : ℝ)) (fun x ↦ Real.sqrt (ν x : ℝ) * T x)
      have hcs2 : sT2 ^ 2 ≤ s2 * s4 := by
        have h := sum_mul_sq_le_sq_mul_sq R (fun x ↦ (ν x : ℝ)) (fun x ↦ T x ^ 2)
        simp_rw [show ∀ x, (T x ^ 2) ^ 2 = T x ^ 4 from fun _ ↦ by ring] at h; exact h
      have hmain_nu_le : sT ≤ (A : ℝ) * (B : ℝ) * (8 * K) :=
        le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) (by
          have hnu2 : s2 ≤ 4 * (A : ℝ) * (N : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 :=
            burgess_nu_second_moment_le hp (by omega) hAp (Nat.div_le_self N _) h2AN M
          have hstep1 : sT ^ 4 ≤
              16 * (A : ℝ) ^ 3 * (N : ℝ) ^ 3 * (p : ℝ) ^ 3 * (1 + Real.log (p : ℝ)) ^ 2 := by
            have ha : sT ^ 4 ≤ s1 ^ 2 * sT2 ^ 2 := by
              have := pow_le_pow_left₀ (sq_nonneg _) hcs1 2; rwa [← pow_mul, mul_pow] at this
            exact (ha.trans (by
              rw [show s1 = (A : ℝ) * (N : ℝ) from hnu_sum, mul_assoc]
              exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))).trans ((mul_le_mul
              (mul_le_mul_of_nonneg_left hnu2 (sq_nonneg _)) hT4
              (sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans (by ring_nf; rfl))
          have hK4 : ((A : ℝ) * (B : ℝ) * (8 * K)) ^ 4 = 4096 * (A : ℝ) ^ 4 * (B : ℝ) ^ 4 *
              (N : ℝ) ^ 2 * (p : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 := by
            dsimp [K]; simp only [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
              Real.sq_sqrt (Nat.cast_nonneg N),
              Real.sq_sqrt (by linarith : 0 ≤ 1 + Real.log (p : ℝ))]
            rw [show (((p : ℝ) ^ (3 / 8 : ℝ)) ^ 2) ^ 2 = (p : ℝ) ^ (3 / 2 : ℝ) by
              rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num]; ring
          have hp3 : (p : ℝ) ^ 3 = (p : ℝ) ^ (3 / 2 : ℝ) * (Real.sqrt (p : ℝ)) ^ 3 := by
            rw [show (Real.sqrt (p : ℝ)) ^ 3 = (p : ℝ) ^ (3 / 2 : ℝ) by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num,
              ← Real.rpow_add hp_pos]; norm_num
          have hcore : (N : ℝ) * (Real.sqrt (p : ℝ)) ^ 3 ≤ 256 * (A : ℝ) * (B : ℝ) ^ 4 :=
            (mul_le_mul hN_le_32AB ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_2B 3).trans
              (by ring_nf; rfl)) (by positivity) (by positivity)).trans (by ring_nf; exact le_rfl)
          refine hstep1.trans ?_; rw [hK4, hp3]
          linarith [mul_le_mul_of_nonneg_left hcore (show 0 ≤ 16 * (A : ℝ) ^ 3 * (N : ℝ) ^ 2 *
            (p : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log (p : ℝ)) ^ 2 by positivity)])
      have hAB_norm : ((A : ℝ) * (B : ℝ)) * ‖blockSum p m M N‖ ≤
          sT + (A : ℝ) * (B : ℝ) * (8 * K) := by
        rw [show ((A : ℝ) * (B : ℝ)) * ‖blockSum p m M N‖ =
            ‖∑ a ∈ IA, ∑ b ∈ IB, blockSum p m M N‖ by
          simp only [IA, IB, sum_const, Nat.card_Icc, show A + 1 - 1 = A by omega,
            show B + 1 - 1 = B by omega, nsmul_eq_mul, norm_mul, Complex.norm_natCast]; ring,
          show (∑ a ∈ IA, ∑ b ∈ IB, blockSum p m M N) =
            (∑ a ∈ IA, ∑ b ∈ IB, blockSum p m (M + ((a * b : ℕ) : ℤ)) N) +
            ∑ a ∈ IA, ∑ b ∈ IB, (blockSum p m M N - blockSum p m (M + ((a * b : ℕ) : ℤ)) N) by
            simp_rw [← sum_add_distrib, add_sub_cancel]]
        exact (norm_add_le _ _).trans (add_le_add hmain_le_nu
          (((norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)).trans
            ((sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ htail_ab a ha b hb).trans
              (by simp [IA, IB, Nat.card_Icc, show A + 1 - 1 = A by omega,
                show B + 1 - 1 = B by omega]; ring_nf; exact le_rfl))))
      simpa [K, mul_assoc] using (show ‖blockSum p m M N‖ ≤ 16 * K by
        nlinarith [show (0 : ℝ) < (A : ℝ) * (B : ℝ) by positivity])

/-- **Unconditional Burgess ($r = 2$) short-interval Fermat-quotient exponential sum bound**:
there exists an absolute constant $C > 0$ such that for every prime $p$, every integer $m$ with
$p \nmid m$, and all $X, Y \in \mathbb{R}$ with $Y \ge 1$,
\[
  \left|\sum_{\substack{X < n \le X + Y \\ p \nmid n}} e\!\left(\frac{m Q_p(n)}{p}\right)\right|
  \le C \sqrt{Y}\, p^{3/8} \log p.
\] -/
theorem exists_norm_fermatQuotientExpSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime → ∀ (m : ℤ), ¬ (p : ℤ) ∣ m →
      ∀ (X Y : ℝ), 1 ≤ Y →
        ‖Int.fermatQuotientExpSum p m X Y‖ ≤
          C * Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) * Real.log (p : ℝ) := by
  let C : ℝ := max 64 ((32 ^ 4 : ℝ) ^ 2 / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64) (le_max_left _ _), ?_⟩
  intro p hp m hm X Y hY; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog_ge : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  by_cases hp_small : p < 32 ^ 4
  · obtain ⟨M', r, hr, hsum_eq⟩ :=
      fermatQuotientExpSum_eq_blockSum_mod_sq hp hm X (by linarith : 0 ≤ Y)
    rw [hsum_eq]; have htriv : ‖blockSum p m M' r‖ ≤ (32 ^ 4 : ℝ) ^ 2 :=
      (norm_blockSum_le p m M' r).trans ((by exact_mod_cast hr.le : (r : ℝ) ≤ (p : ℝ) ^ 2).trans
        (pow_le_pow_left₀ hp_pos.le (by exact_mod_cast hp_small.le) 2))
    have h1 : (32 ^ 4 : ℝ) ^ 2 ≤ C * Real.log (p : ℝ) :=
      (by field_simp [hlog2_pos.ne'] :
        (32 ^ 4 : ℝ) ^ 2 = ((32 ^ 4 : ℝ) ^ 2 / Real.log 2) * Real.log 2).le.trans
      (mul_le_mul (le_max_right _ _) hlog_ge hlog2_pos.le (by positivity))
    have h2 : (1 : ℝ) ≤ Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) := by
      nlinarith [Real.one_le_sqrt.mpr hY, Real.one_le_rpow
        (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p) (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    nlinarith [show 0 ≤ C * Real.log (p : ℝ) by positivity]
  · push Not at hp_small; set N : ℕ := (⌊X + Y⌋ - ⌊X⌋).toNat
    have hN_le_2Y : (N : ℝ) ≤ 2 * Y := by
      have hcard := card_Ioc_floor_le_two_mul hY X; rwa [Int.card_Ioc] at hcard
    have hC64 : (64 : ℝ) ≤ C := le_max_left _ _; have hlog_nn : 0 ≤ Real.log (p : ℝ) := by linarith
    have hfac_nn : 0 ≤ Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) * Real.log (p : ℝ) := by positivity
    by_cases hN_range : N ≤ ⌊(p : ℝ) ^ (5 / 4 : ℝ)⌋₊
    · rw [fermatQuotientExpSum_eq_blockSum (by linarith : 0 ≤ Y)]
      have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.sqrt 2 * Real.sqrt Y :=
        (Real.sqrt_le_sqrt hN_le_2Y).trans (Real.sqrt_mul (by norm_num) Y).le
      have hlog_gt1 : 1 ≤ Real.log (p : ℝ) := by
        have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ (2 : ℕ))
          (by exact_mod_cast (show 4 ≤ p by omega) : ((2 : ℝ) ^ (2 : ℕ)) ≤ (p : ℝ))
        rw [Real.log_pow] at h4; norm_num at h4; linarith [Real.log_two_gt_d9]
      have hsqrt_log : Real.sqrt (1 + Real.log (p : ℝ)) ≤ Real.sqrt 2 * Real.log (p : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith : 1 + Real.log (p : ℝ) ≤ 2 * (Real.log (p : ℝ)) ^ 2)).trans
          (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hlog_nn])
      have hburg := (norm_blockSum_burgess hp hp_small hm N hN_range ⌊X⌋).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtN (by norm_num))
          (by positivity)) hsqrt_log (Real.sqrt_nonneg _) (by positivity))
      nlinarith [show 16 * (Real.sqrt 2 * Real.sqrt Y) * (p : ℝ) ^ (3 / 8 : ℝ) *
          (Real.sqrt 2 * Real.log (p : ℝ)) =
          32 * Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) * Real.log (p : ℝ) by
        linear_combination 16 * Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) * Real.log (p : ℝ) *
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · push Not at hN_range
      have hp58_le : (p : ℝ) ^ (5 / 8 : ℝ) ≤ Real.sqrt 2 * Real.sqrt Y := by
        rw [show (p : ℝ) ^ (5 / 8 : ℝ) = Real.sqrt ((p : ℝ) ^ (5 / 4 : ℝ)) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le]; norm_num,
          ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt
          (((Nat.floor_lt (Real.rpow_nonneg hp_pos.le _)).mp hN_range).le.trans hN_le_2Y)
      have hpv : ‖Int.fermatQuotientExpSum p m X Y‖ ≤
          4 * ((Real.sqrt 2 * Real.sqrt Y) * (p : ℝ) ^ (3 / 8 : ℝ)) * Real.log (p : ℝ) :=
        (norm_fermatQuotientExpSum_le_polya_vinogradov hp hm X (by linarith)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
            conv_lhs => rw [show (p : ℝ) = (p : ℝ) ^ (5 / 8 : ℝ) * (p : ℝ) ^ (3 / 8 : ℝ) by
              rw [← Real.rpow_add hp_pos]; norm_num]
            exact mul_le_mul_of_nonneg_right hp58_le (by positivity)) (by norm_num)) hlog_nn)
      nlinarith [(Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans
        (Real.sqrt_sq (by norm_num)).le]

/-- **Canonical-residue short-interval exponential sum bound**: there exists an absolute constant
$C > 0$ such that for every prime $p$, every integer $m$ with $p \nmid m$, and all $X, Y \in
\mathbb{R}$ with $0 \le X$, $1 \le Y$, and $X + Y \le p$,
\[
  \left|\sum_{\substack{1 \le b \le p - 1 \\ X < b \le X + Y}}
    e\!\left(\frac{m q_p(b)}{p}\right)\right|
  \le C \sqrt{Y}\, p^{3/8} \log p.
\] -/
theorem exists_norm_sum_Icc_fermatQuotientRep_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime → ∀ (m : ℤ), ¬ (p : ℤ) ∣ m →
      ∀ (X Y : ℝ), 0 ≤ X → 1 ≤ Y → X + Y ≤ (p : ℝ) →
        ‖∑ b ∈ (Finset.Icc 1 (p - 1)).filter (fun b : ℕ ↦ X < (b : ℝ) ∧ (b : ℝ) ≤ X + Y),
          CircleMethod.stdExp
            (((m : ℝ) * (Int.fermatQuotientRep p (b : ℤ) : ℝ)) / (p : ℝ))‖ ≤
          C * Real.sqrt Y * (p : ℝ) ^ (3 / 8 : ℝ) * Real.log (p : ℝ) := by
  obtain ⟨C, hC_pos, hB⟩ := Int.exists_norm_fermatQuotientExpSum_le
  refine ⟨C, hC_pos, fun p hp m hm X Y hX hY hXY ↦ ?_⟩
  rw [← Int.fermatQuotientExpSum_eq_sum_Icc_sub_one hp hX (by linarith) hXY m]
  exact hB p hp m hm X Y hY

end BurgessShortInterval

end PaperLib.Int
