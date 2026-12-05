module

public import PaperLib.NumberTheory.CongruentPrimes.SquarefreeReciprocal
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discretized Maynard Five-Tuple Simplex Weights and Variational Ratio Bound

This module constructs an explicit piecewise-constant discretization of Maynard's symmetric
five-variable polynomial $5 P_2 - 15(1 - P_1) + 70(1 - P_1) P_2 + 49(1 - P_1)^2$ on a logarithmic
grid of resolution $A = 10000$ over squarefree $W$-coprime integers, and proves under standard Lean
axioms via discrete Vandermonde convolution on integer simplices that the associated diagonal
Selberg sieve ratio exceeds $2$:

* **Logarithmic grid five-tuple weight (`Nat.maynardFiveGridTuple`)**: bounded in $[0, 1]$,
  supported on squarefree $W$-coprime products strictly below $R$, and invariant under inserting a
  coordinate at any index `j : Fin 5` versus appending via `Fin.snoc`.
* **Quantitative diagonal variational bound (`Nat.exists_maynardFiveGridTuple_concentration`)**:
  supplies positive constants $c_D, c_N, B_{\min} > 0$ satisfying
  $\frac{20003}{10000}\, c_D \le 5\, c_N$ such that for every $W$-tricked modulus $W \ge 2$
  divisible by all primes $p \le B_0$ ($B_0 \ge B_{\min}$) and all sufficiently large $R$, the
  diagonal $S_1$ and $S_2$ forms satisfy $(c_D / 64)\, S_W(R)^5 \le D \le c_D L^5$ and
  $c_N L^6 \le N_{\mathrm{diag}}$ where $L = (\varphi(W) / W) \log R$.
* **Boundary evaluation witnesses (`Nat.maynardFiveGridTuple_of_le_one`,
  `Nat.maynardFiveGridTuple_ones`)**: explicit vanishing when $R \le 1$ or on the unit tuple.

## Main declarations

* `Nat.maynardFiveGridTuple`: discretized Maynard five-tuple sieve weight on `Fin 5 → ℕ`.
* `Nat.maynardFiveGridTuple_support`, `Nat.maynardFiveGridTuple_nonneg`,
  `Nat.maynardFiveGridTuple_le_one`, `Nat.maynardFiveGridTuple_insertNth`: support, $[0, 1]$ bounds,
  and coordinate-insertion symmetry.
* `Nat.exists_maynardFiveGridTuple_concentration`: quantitative variational bound achieving
  $5 N_{\mathrm{diag}} / (L D) \ge 20003 / 10000 > 2$.
* `Nat.maynardFiveGridTuple_of_le_one`, `Nat.maynardFiveGridTuple_ones`: concrete boundary
  evaluations.
-/
public section
namespace Nat
/-! ### 1. Rising Binomial Polynomials and Discrete Simplex Vandermonde Identities -/
private def rBinom (r x : ℕ) : ℝ := (((x + r).choose r : ℕ) : ℝ)

private lemma rBinom_zero (x : ℕ) : rBinom 0 x = 1 := by simp [rBinom]

private lemma rBinom_zero_right (r : ℕ) : rBinom r 0 = 1 := by simp [rBinom]

private lemma choose_succ_mul_eq : ∀ n r : ℕ,
    (n + 1).choose (r + 1) * (r + 1) = n.choose r * (n + 1)
  | 0, 0 => rfl
  | 0, _ + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  | n + 1, 0 => by simp
  | n + 1, s + 1 => by
    nlinarith [choose_succ_mul_eq n s, choose_succ_mul_eq n (s + 1),
      Nat.choose_succ_succ (n + 1) (s + 1), Nat.choose_succ_succ n s]

private lemma rBinom_succ (r x : ℕ) :
    rBinom (r + 1) x = rBinom r x * ((x : ℝ) + ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) := by
  unfold rBinom
  have hnat : (x + (r + 1)).choose (r + 1) * (r + 1) = (x + r).choose r * (x + (r + 1)) := by
    simpa [Nat.add_assoc] using choose_succ_mul_eq (x + r) r
  have hcast : (((x + (r + 1)).choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (((x + r).choose r : ℕ) : ℝ) * ((x : ℝ) + ((r + 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
  rw [eq_div_iff (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0), hcast]

private lemma rBinom_pascal (r m : ℕ) :
    rBinom (r + 1) (m + 1) = rBinom r (m + 1) + rBinom (r + 1) m := by
  unfold rBinom
  have hnat : (m + 1 + (r + 1)).choose (r + 1) =
      (m + 1 + r).choose r + (m + (r + 1)).choose (r + 1) := by
    rw [show m + 1 + (r + 1) = (m + r + 1) + 1 by omega,
      show m + 1 + r = m + r + 1 by omega, show m + (r + 1) = m + r + 1 by omega]
    exact Nat.choose_succ_succ (m + r + 1) r
  exact_mod_cast hnat

private lemma sum_Iic_rBinom (a : ℕ) :
    ∀ K : ℕ, ∑ b ∈ Finset.Iic K, rBinom a b = rBinom (a + 1) K
  | 0 => by
    have h0 : Finset.Iic 0 = {0} := by ext b; simp
    rw [h0, Finset.sum_singleton, rBinom_zero_right, rBinom_zero_right]
  | K + 1 => by
    have hIic : Finset.Iic (K + 1) = insert (K + 1) (Finset.Iic K) := by
      ext b; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hIic, Finset.sum_insert (by simp), sum_Iic_rBinom a K, rBinom_pascal]

private lemma sum_Iic_rBinom_mul_rBinom (a : ℕ) :
    ∀ β K : ℕ, ∑ b ∈ Finset.Iic K, rBinom a b * rBinom β (K - b) = rBinom (a + β + 1) K
  | 0, K => by simp_rw [rBinom_zero, mul_one, Nat.add_zero]; exact sum_Iic_rBinom a K
  | β + 1, 0 => by
    have h0 : Finset.Iic 0 = {0} := by ext b; simp
    rw [h0, Finset.sum_singleton, Nat.sub_zero, rBinom_zero_right, rBinom_zero_right, mul_one,
      rBinom_zero_right]
  | β + 1, K + 1 => by
    have hIic : Finset.Iic (K + 1) = insert (K + 1) (Finset.Iic K) := by
      ext b; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    have hsplit : ∀ b ∈ Finset.Iic K, rBinom a b * rBinom (β + 1) (K + 1 - b) =
        rBinom a b * rBinom β (K + 1 - b) + rBinom a b * rBinom (β + 1) (K - b) := fun b hb ↦ by
      have hbK : b ≤ K := Finset.mem_Iic.mp hb
      rw [show K + 1 - b = (K - b) + 1 by omega, rBinom_pascal, mul_add]
    have htop := sum_Iic_rBinom_mul_rBinom a β (K + 1)
    rw [hIic, Finset.sum_insert (by simp), Nat.sub_self, rBinom_zero_right, mul_one] at htop ⊢
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← add_assoc, htop,
      sum_Iic_rBinom_mul_rBinom a (β + 1) K,
      show a + (β + 1) + 1 = (a + β + 1) + 1 by omega]
    exact (rBinom_pascal (a + β + 1) K).symm

private def discreteSimplex (k M : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k ↦ Finset.Iic M)).filter (fun b ↦ (∑ i, b i) ≤ M)

private lemma mem_discreteSimplex_iff {k M : ℕ} {b : Fin k → ℕ} :
    b ∈ discreteSimplex k M ↔ (∑ i, b i) ≤ M := by
  rw [discreteSimplex, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_Iic.mpr
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h), h⟩⟩

private lemma sum_discreteSimplex_rBinom :
    ∀ (k M β : ℕ) (α : Fin k → ℕ),
      (∑ b ∈ discreteSimplex k M,
        (∏ i : Fin k, rBinom (α i) (b i)) * rBinom β (M - ∑ i : Fin k, b i)) =
      rBinom (k + β + ∑ i : Fin k, α i) M
  | 0, M, β, α => by
    have h0 : discreteSimplex 0 M = {Fin.elim0} := by
      ext b
      simp only [mem_discreteSimplex_iff, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
        Finset.mem_singleton, true_iff]
      ext i; exact i.elim0
    rw [h0, Finset.sum_singleton]; simp
  | k + 1, M, β, α => by
    let S := (discreteSimplex k M).sigma (fun b' : Fin k → ℕ ↦ Finset.Iic (M - ∑ i, b' i))
    have hbij : (∑ b ∈ discreteSimplex (k + 1) M,
          (∏ i : Fin (k + 1), rBinom (α i) (b i)) * rBinom β (M - ∑ i : Fin (k + 1), b i)) =
        ∑ p ∈ S, (∏ i : Fin (k + 1), rBinom (α i) (Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2 i)) *
          rBinom β (M - ∑ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2 i) := by
      refine Finset.sum_nbij' (fun b ↦ ⟨Fin.init b, b (Fin.last k)⟩)
        (fun p ↦ Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        have hsum : (∑ i, b i) = (∑ i, Fin.init b i) + b (Fin.last k) := Fin.sum_univ_castSucc b
        have hbM := mem_discreteSimplex_iff.mp hb
        exact Finset.mem_sigma.mpr ⟨mem_discreteSimplex_iff.mpr (by dsimp only; omega),
          Finset.mem_Iic.mpr (by dsimp only; omega)⟩
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        have h1 := mem_discreteSimplex_iff.mp hp1; have h2 := Finset.mem_Iic.mp hp2
        rw [mem_discreteSimplex_iff, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
      · intro b _; exact Fin.snoc_init_self b
      · rintro ⟨b', bl⟩ _; dsimp only
        rw [Fin.init_snoc (α := fun _ ↦ ℕ) bl b', Fin.snoc_last (α := fun _ ↦ ℕ) bl b']
      · intro b _; rw [Fin.snoc_init_self]
    rw [hbij, Finset.sum_sigma]
    have hinner : ∀ b' ∈ discreteSimplex k M,
        (∑ bl ∈ Finset.Iic (M - ∑ i, b' i),
          (∏ i : Fin (k + 1), rBinom (α i) (Fin.snoc (α := fun _ ↦ ℕ) b' bl i)) *
            rBinom β (M - ∑ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ ℕ) b' bl i)) =
        (∏ i : Fin k, rBinom (α i.castSucc) (b' i)) *
          rBinom (α (Fin.last k) + β + 1) (M - ∑ i : Fin k, b' i) := fun b' hb' ↦ by
      have hb'M := mem_discreteSimplex_iff.mp hb'
      have hterm : ∀ bl ∈ Finset.Iic (M - ∑ i, b' i),
          (∏ i : Fin (k + 1), rBinom (α i) (Fin.snoc (α := fun _ ↦ ℕ) b' bl i)) *
            rBinom β (M - ∑ i : Fin (k + 1), Fin.snoc (α := fun _ ↦ ℕ) b' bl i) =
          (∏ i : Fin k, rBinom (α i.castSucc) (b' i)) *
            (rBinom (α (Fin.last k)) bl * rBinom β ((M - ∑ i, b' i) - bl)) := fun bl _ ↦ by
        rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [show M - ((∑ i, b' i) + bl) = (M - ∑ i, b' i) - bl by omega, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_Iic_rBinom_mul_rBinom]
    rw [Finset.sum_congr rfl hinner,
      sum_discreteSimplex_rBinom k M (α (Fin.last k) + β + 1) (fun i ↦ α i.castSucc)]
    congr 1; rw [Fin.sum_univ_castSucc]; omega

attribute [irreducible] discreteSimplex

private lemma rBinom_two_sq (x : ℕ) :
    (rBinom 2 x) ^ 2 = rBinom 2 x - 6 * rBinom 3 x + 6 * rBinom 4 x := by
  simp only [rBinom_succ, rBinom_zero]; push_cast; ring

private lemma sum_discreteSimplex_u (k M β : ℕ) :
    (∑ b ∈ discreteSimplex k M, rBinom β (M - ∑ i : Fin k, b i)) = rBinom (k + β) M := by
  simpa [rBinom_zero] using sum_discreteSimplex_rBinom k M β (fun _ ↦ 0)

private lemma sum_discreteSimplex_q_mul_u (k M β : ℕ) :
    (∑ b ∈ discreteSimplex k M,
      (∑ j : Fin k, rBinom 2 (b j)) * rBinom β (M - ∑ i : Fin k, b i)) =
    (k : ℝ) * rBinom (k + 2 + β) M := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hj : ∀ j : Fin k,
      (∑ b ∈ discreteSimplex k M, rBinom 2 (b j) * rBinom β (M - ∑ i : Fin k, b i)) =
        rBinom (k + 2 + β) M := fun j ↦ by
    let α : Fin k → ℕ := fun i ↦ if i = j then 2 else 0
    have hprod : ∀ b : Fin k → ℕ, (∏ i : Fin k, rBinom (α i) (b i)) = rBinom 2 (b j) := fun b ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ rBinom (α i) (b i)) (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j, rBinom (α i) (b i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [α, (Finset.mem_erase.mp hi).1, rBinom_zero]
      simp [α, hrest]
    have hsum_α : (∑ i : Fin k, α i) = 2 := by simp [α]
    simp_rw [← hprod]
    rw [sum_discreteSimplex_rBinom, hsum_α]
    congr 1; omega
  simp_rw [hj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_discreteSimplex_q_sq_mul_u (k M β : ℕ) :
    (∑ b ∈ discreteSimplex k M,
      (∑ j : Fin k, rBinom 2 (b j)) ^ 2 * rBinom β (M - ∑ i : Fin k, b i)) =
    (k : ℝ) * rBinom (k + 2 + β) M - 6 * (k : ℝ) * rBinom (k + 3 + β) M +
      (k : ℝ) * ((k : ℝ) + 5) * rBinom (k + 4 + β) M := by
  classical
  have hexp : ∀ b : Fin k → ℕ,
      (∑ j : Fin k, rBinom 2 (b j)) ^ 2 * rBinom β (M - ∑ i : Fin k, b i) =
        ∑ p : Fin k × Fin k, rBinom 2 (b p.1) * rBinom 2 (b p.2) *
          rBinom β (M - ∑ i : Fin k, b i) := fun b ↦ by
    rw [sq, Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
    rw [← Finset.univ_product_univ, ← Finset.sum_product']
  simp_rw [hexp]
  rw [Finset.sum_comm,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin k × Fin k ↦ p.1 = p.2)]
  have hdiag : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 = p.2),
      (∑ b ∈ discreteSimplex k M,
        rBinom 2 (b p.1) * rBinom 2 (b p.2) * rBinom β (M - ∑ i : Fin k, b i)) =
      rBinom (k + 2 + β) M - 6 * rBinom (k + 3 + β) M + 6 * rBinom (k + 4 + β) M := fun p hp ↦ by
    have hp_eq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    let α : ℕ → Fin k → ℕ := fun r i ↦ if i = p.1 then r else 0
    have hprod : ∀ (r : ℕ) (b : Fin k → ℕ),
        (∏ i : Fin k, rBinom (α r i) (b i)) = rBinom r (b p.1) := fun r b ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1)]
      have hrest : ∏ i ∈ Finset.univ.erase p.1, rBinom (α r i) (b i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [α, (Finset.mem_erase.mp hi).1, rBinom_zero]
      simp [α, hrest]
    have hpt : ∀ b : Fin k → ℕ,
        rBinom 2 (b p.1) * rBinom 2 (b p.2) * rBinom β (M - ∑ i : Fin k, b i) =
          (∏ i, rBinom (α 2 i) (b i)) * rBinom β (M - ∑ i, b i) -
            6 * ((∏ i, rBinom (α 3 i) (b i)) * rBinom β (M - ∑ i, b i)) +
            6 * ((∏ i, rBinom (α 4 i) (b i)) * rBinom β (M - ∑ i, b i)) := fun b ↦ by
      rw [← hp_eq, ← sq, rBinom_two_sq, hprod 2 b, hprod 3 b, hprod 4 b]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_discreteSimplex_rBinom]
    have hs2 : (∑ i : Fin k, α 2 i) = 2 := by simp [α]
    have hs3 : (∑ i : Fin k, α 3 i) = 3 := by simp [α]
    have hs4 : (∑ i : Fin k, α 4 i) = 4 := by simp [α]
    rw [hs2, hs3, hs4, show k + β + 2 = k + 2 + β by omega,
      show k + β + 3 = k + 3 + β by omega, show k + β + 4 = k + 4 + β by omega]
  have hoff : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ ¬ p.1 = p.2),
      (∑ b ∈ discreteSimplex k M,
        rBinom 2 (b p.1) * rBinom 2 (b p.2) * rBinom β (M - ∑ i : Fin k, b i)) =
      rBinom (k + 4 + β) M := fun p hp ↦ by
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let α : Fin k → ℕ := fun i ↦ if i = p.1 ∨ i = p.2 then 2 else 0
    have hp2_mem : p.2 ∈ (Finset.univ : Finset (Fin k)).erase p.1 :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩
    have hprod : ∀ b : Fin k → ℕ,
        (∏ i : Fin k, rBinom (α i) (b i)) = rBinom 2 (b p.1) * rBinom 2 (b p.2) := fun b ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1),
        ← Finset.mul_prod_erase (Finset.univ.erase p.1) _ hp2_mem]
      have hrest : ∏ i ∈ (Finset.univ.erase p.1).erase p.2, rBinom (α i) (b i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          rcases Finset.mem_erase.mp hi with ⟨hi2, hi1⟩
          simp [α, (Finset.mem_erase.mp hi1).1, hi2, rBinom_zero]
      simp [α, hrest]
    have hsum_α : (∑ i : Fin k, α i) = 4 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1),
        ← Finset.add_sum_erase (Finset.univ.erase p.1) _ hp2_mem]
      have hrest : ∑ i ∈ (Finset.univ.erase p.1).erase p.2, α i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rcases Finset.mem_erase.mp hi with ⟨hi2, hi1⟩
          simp [α, (Finset.mem_erase.mp hi1).1, hi2]
      simp [α, hrest]
    simp_rw [← hprod]
    rw [sum_discreteSimplex_rBinom, hsum_α]; congr 1; omega
  have hcard_diag :
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 = p.2)).card = k := by
    have heq : (Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 = p.2) =
        Finset.univ.image (fun i : Fin k ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨i, rfl, h⟩, by rintro ⟨l, rfl, rfl⟩; rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ,
      Fintype.card_fin]
  have hcard_off :
      (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ ¬ p.1 = p.2)).card : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k × Fin k))
      (fun p ↦ p.1 = p.2) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_diag, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin] at htot
    have hcast : (k : ℝ) +
        (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ ¬ p.1 = p.2)).card : ℝ) =
        (k : ℝ) * (k : ℝ) := by exact_mod_cast htot
    linarith
  rw [Finset.sum_congr rfl hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.sum_const,
    hcard_diag, nsmul_eq_mul, nsmul_eq_mul, hcard_off]
  ring

/-! ### 2. Discretized Maynard Five-Tuple Polynomial and Grid Weight -/

private noncomputable def maynardFivePolyRaw (b : Fin 5 → ℕ) : ℝ :=
  let M : ℝ := 9994
  let u : ℕ := 9994 - ∑ i : Fin 5, b i
  let Q₂ : ℝ := ∑ i : Fin 5, rBinom 2 (b i)
  (-15 * M ^ 2 * rBinom 1 u) + 98 * M * rBinom 2 u + (10 * M + 140 * rBinom 1 u) * Q₂

private noncomputable def maynardFivePoly (b : Fin 5 → ℕ) : ℝ :=
  maynardFivePolyRaw b / (250 * (9994 : ℝ) ^ 3)

private lemma maynardFivePoly_bounds {b : Fin 5 → ℕ} (hb : (∑ i : Fin 5, b i) ≤ 9994) :
    0 ≤ maynardFivePoly b ∧ maynardFivePoly b ≤ 1 := by
  let s : ℝ := ∑ i : Fin 5, (b i : ℝ)
  let u : ℝ := 9994 - s
  let S₂ : ℝ := ∑ i : Fin 5, (b i : ℝ) ^ 2
  have hs_cast : ((∑ i : Fin 5, b i : ℕ) : ℝ) = s := by dsimp [s]; push_cast; rfl
  have hs_le : s ≤ 9994 := by rw [← hs_cast]; exact_mod_cast hb
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hu_nn : 0 ≤ u := by dsimp [u]; linarith
  have hu_nat : ((9994 - ∑ i : Fin 5, b i : ℕ) : ℝ) = u := by
    rw [Nat.cast_sub hb, hs_cast]; dsimp [u]
  have hcs : s ^ 2 ≤ 5 * S₂ := by
    dsimp [s, S₂]; rw [Fin.sum_univ_five, Fin.sum_univ_five]
    nlinarith [sq_nonneg ((b 0 : ℝ) - b 1), sq_nonneg ((b 0 : ℝ) - b 2),
      sq_nonneg ((b 0 : ℝ) - b 3), sq_nonneg ((b 0 : ℝ) - b 4),
      sq_nonneg ((b 1 : ℝ) - b 2), sq_nonneg ((b 1 : ℝ) - b 3),
      sq_nonneg ((b 1 : ℝ) - b 4), sq_nonneg ((b 2 : ℝ) - b 3),
      sq_nonneg ((b 2 : ℝ) - b 4), sq_nonneg ((b 3 : ℝ) - b 4)]
  have hS₂_le : S₂ ≤ s ^ 2 := by
    dsimp [s, S₂]; rw [Fin.sum_univ_five, Fin.sum_univ_five]
    nlinarith [Nat.cast_nonneg (α := ℝ) (b 0), Nat.cast_nonneg (α := ℝ) (b 1),
      Nat.cast_nonneg (α := ℝ) (b 2), Nat.cast_nonneg (α := ℝ) (b 3),
      Nat.cast_nonneg (α := ℝ) (b 4)]
  have hQ₂_eq : (∑ i : Fin 5, rBinom 2 (b i)) = (S₂ + 3 * s + 10) / 2 := by
    have hpt : ∀ i : Fin 5, rBinom 2 (b i) = ((b i : ℝ) ^ 2 + 3 * (b i : ℝ) + 2) / 2 := fun i ↦ by
      simp only [rBinom_succ, rBinom_zero]; push_cast; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [S₂, s]; ring
  have hraw_eq : maynardFivePolyRaw b =
      (-15 * (9994 : ℝ) ^ 2 * (u + 1)) + 49 * (9994 : ℝ) * (u + 1) * (u + 2) +
        (10 * (9994 : ℝ) + 140 * (u + 1)) * ((S₂ + 3 * s + 10) / 2) := by
    unfold maynardFivePolyRaw; rw [hQ₂_eq]
    simp only [rBinom_succ, rBinom_zero, hu_nat]; push_cast; ring
  have hcoef_nn : 0 ≤ 10 * (9994 : ℝ) + 140 * (u + 1) := by linarith
  have hraw_lo : 0 ≤ maynardFivePolyRaw b := by
    have hq_lo : (9994 - u) ^ 2 / 10 ≤ (S₂ + 3 * s + 10) / 2 := by
      rw [show 9994 - u = s by dsimp [u]; ring]; linarith
    have hstep : (-15 * (9994 : ℝ) ^ 2 * (u + 1)) + 49 * (9994 : ℝ) * (u + 1) ^ 2 +
        (10 * (9994 : ℝ) + 140 * (u + 1)) * ((9994 - u) ^ 2 / 10) ≤ maynardFivePolyRaw b := by
      rw [hraw_eq]
      nlinarith [mul_le_mul_of_nonneg_left hq_lo hcoef_nn]
    have hpos_poly : 0 ≤ (-15 * (9994 : ℝ) ^ 2 * (u + 1)) + 49 * (9994 : ℝ) * (u + 1) ^ 2 +
        (10 * (9994 : ℝ) + 140 * (u + 1)) * ((9994 - u) ^ 2 / 10) := by
      nlinarith [sq_nonneg (2 * (219882 : ℝ) * u - 299140540), pow_nonneg hu_nn 3]
    linarith
  have hraw_hi : maynardFivePolyRaw b ≤ 250 * (9994 : ℝ) ^ 3 := by
    have hS₂_hi : S₂ ≤ (9994 : ℝ) ^ 2 := hS₂_le.trans (by nlinarith)
    have hq_hi : (S₂ + 3 * s + 10) / 2 ≤ (9994 : ℝ) ^ 2 := by linarith
    have hu_hi : u ≤ 9994 := by dsimp [u]; linarith
    rw [hraw_eq]; nlinarith [mul_le_mul_of_nonneg_left hq_hi hcoef_nn]
  unfold maynardFivePoly
  exact ⟨div_nonneg hraw_lo (by positivity), (div_le_one (by positivity)).mpr hraw_hi⟩

private noncomputable def maynardFivePolyG4 (b' : Fin 4 → ℕ) : ℝ :=
  ∑ b4 ∈ Finset.Iic (9994 - ∑ i : Fin 4, b' i),
    maynardFivePolyRaw (Fin.snoc (α := fun _ ↦ ℕ) b' b4)

private lemma maynardFivePolyG4_eq (b' : Fin 4 → ℕ) :
    maynardFivePolyG4 b' =
      let M : ℝ := 9994
      let u' : ℕ := 9994 - ∑ i : Fin 4, b' i
      let Q₄ : ℝ := ∑ i : Fin 4, rBinom 2 (b' i)
      ((-15 * M ^ 2 * rBinom 2 u') + 108 * M * rBinom 3 u' + 140 * rBinom 4 u') +
        (10 * M * rBinom 1 u' + 140 * rBinom 2 u') * Q₄ := by
  unfold maynardFivePolyG4
  set u' : ℕ := 9994 - ∑ i : Fin 4, b' i
  set Q₄ : ℝ := ∑ i : Fin 4, rBinom 2 (b' i)
  have hpt : ∀ b4 ∈ Finset.Iic u',
      maynardFivePolyRaw (Fin.snoc (α := fun _ ↦ ℕ) b' b4) =
        (-15 * (9994 : ℝ) ^ 2) * (rBinom 0 b4 * rBinom 1 (u' - b4)) +
        (98 * (9994 : ℝ)) * (rBinom 0 b4 * rBinom 2 (u' - b4)) +
        (10 * (9994 : ℝ) * Q₄) * (rBinom 0 b4 * rBinom 0 (u' - b4)) +
        (140 * Q₄) * (rBinom 0 b4 * rBinom 1 (u' - b4)) +
        (10 * (9994 : ℝ)) * (rBinom 2 b4 * rBinom 0 (u' - b4)) +
        140 * (rBinom 2 b4 * rBinom 1 (u' - b4)) := fun b4 _ ↦ by
    unfold maynardFivePolyRaw
    have hsum5 : (∑ i : Fin 5, Fin.snoc (α := fun _ ↦ ℕ) b' b4 i) = (∑ i : Fin 4, b' i) + b4 :=
      Fin.sum_univ_castSucc (Fin.snoc (α := fun _ ↦ ℕ) b' b4)
    have hsub5 : 9994 - (∑ i : Fin 5, Fin.snoc (α := fun _ ↦ ℕ) b' b4 i) = u' - b4 := by
      rw [hsum5]; dsimp [u']; omega
    have hQ5 : (∑ i : Fin 5, rBinom 2 (Fin.snoc (α := fun _ ↦ ℕ) b' b4 i)) =
        Q₄ + rBinom 2 b4 := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rfl
    rw [hsub5, hQ5, rBinom_zero, rBinom_zero]; ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Iic_rBinom_mul_rBinom]
  ring

private lemma discrete_maynard_five_ratio_gt :
    let I_raw := ∑ b ∈ discreteSimplex 5 9994, (maynardFivePolyRaw b) ^ 2
    let J_raw := ∑ b' ∈ discreteSimplex 4 9994, (maynardFivePolyG4 b') ^ 2
    0 < I_raw ∧ (200056 / 100000 : ℝ) * (10000 : ℝ) * I_raw ≤ 5 * J_raw := by
  have hI_pt : ∀ b : Fin 5 → ℕ, (maynardFivePolyRaw b) ^ 2 =
      let u : ℕ := 9994 - ∑ i : Fin 5, b i; let Q₅ : ℝ := ∑ i : Fin 5, rBinom 2 (b i)
      (-2244604858056291600 : ℝ) * rBinom 1 u + (4495080097709578864 : ℝ) * rBinom 2 u +
      (-8809889010889344 : ℝ) * rBinom 3 u + (5755487194464 : ℝ) * rBinom 4 u +
      (-299040827784000 : ℝ) * (Q₅ * rBinom 1 u) + (-643775902560 : ℝ) * (Q₅ * rBinom 2 u) +
      (822706080 : ℝ) * (Q₅ * rBinom 3 u) + (9988003600 : ℝ) * (Q₅ ^ 2 * rBinom 0 u) +
      (27963600 : ℝ) * (Q₅ ^ 2 * rBinom 1 u) + (39200 : ℝ) * (Q₅ ^ 2 * rBinom 2 u) := fun b ↦ by
    unfold maynardFivePolyRaw
    set Q₅ : ℝ := ∑ i : Fin 5, rBinom 2 (b i); set u : ℕ := 9994 - ∑ i : Fin 5, b i
    simp only [rBinom_succ, rBinom_zero]; push_cast; ring
  have hJ_pt : ∀ b' : Fin 4 → ℕ, (maynardFivePolyG4 b') ^ 2 =
      let u' : ℕ := 9994 - ∑ i : Fin 4, b' i; let Q₄ : ℝ := ∑ i : Fin 4, rBinom 2 (b' i)
      (2244604858056291600 : ℝ) * rBinom 2 u' + (-13477332827833989984 : ℝ) * rBinom 3 u' +
      (13506450668142868528 : ℝ) * rBinom 4 u' + (-32368266018009920 : ℝ) * rBinom 5 u' +
      (16989441180480 : ℝ) * rBinom 6 u' + (10574905600 : ℝ) * rBinom 7 u' +
      (1372000 : ℝ) * rBinom 8 u' + (598501151719200 : ℝ) * (Q₄ * rBinom 2 u') +
      (-896510310876000 : ℝ) * (Q₄ * rBinom 3 u') + (-1657751716480 : ℝ) * (Q₄ * rBinom 4 u') +
      (3161317600 : ℝ) * (Q₄ * rBinom 5 u') + (588000 : ℝ) * (Q₄ * rBinom 6 u') +
      (-9988003600 : ℝ) * (Q₄ ^ 2 * rBinom 1 u') + (19920060400 : ℝ) * (Q₄ ^ 2 * rBinom 2 u') +
      (83832000 : ℝ) * (Q₄ ^ 2 * rBinom 3 u') + (117600 : ℝ) * (Q₄ ^ 2 * rBinom 4 u') :=
    fun b' ↦ by
      rw [maynardFivePolyG4_eq]
      set Q₄ : ℝ := ∑ i : Fin 4, rBinom 2 (b' i); set u' : ℕ := 9994 - ∑ i : Fin 4, b' i
      simp only [rBinom_succ, rBinom_zero]; push_cast; ring
  dsimp only; simp_rw [hI_pt, hJ_pt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_discreteSimplex_u, sum_discreteSimplex_q_mul_u, sum_discreteSimplex_q_sq_mul_u]
  simp only [rBinom_succ, rBinom_zero]; norm_num

private lemma maynardFivePolyG4_div_eq (b' : Fin 4 → ℕ) :
    maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3) =
      ∑ b4 ∈ Finset.Iic (9994 - ∑ i : Fin 4, b' i),
        maynardFivePoly (Fin.snoc (α := fun _ ↦ ℕ) b' b4) := by
  unfold maynardFivePolyG4 maynardFivePoly; rw [Finset.sum_div]

private lemma exists_maynard_five_constants :
    ∃ c_D c_N c_N_main : ℝ, 0 < c_D ∧ 0 < c_N ∧ 0 < c_N_main ∧
      (20003 / 10000 : ℝ) * c_D ≤ 5 * c_N ∧
      c_N = (99999 / 100000 : ℝ) * c_N_main ∧
      (∀ L : ℝ, 0 ≤ L →
        ((100001 / 100000 : ℝ) * (L / 10000)) ^ 5 *
          (∑ b ∈ discreteSimplex 5 9994, (maynardFivePoly b) ^ 2) = c_D * L ^ 5 ∧
        (3 * c_D / 4) * L ^ 5 ≤ ((99999 / 100000 : ℝ) * (L / 10000)) ^ 5 *
          (∑ b ∈ discreteSimplex 5 9994, (maynardFivePoly b) ^ 2)) ∧
      (∀ L : ℝ, ((99999 / 100000 : ℝ) * (L / 10000)) ^ 6 *
        (∑ b' ∈ discreteSimplex 4 9994, (maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3)) ^ 2) =
        c_N_main * L ^ 6) := by
  obtain ⟨hI_raw_pos, hIJ_ratio⟩ := discrete_maynard_five_ratio_gt
  have hscale_pos : (0 : ℝ) < 250 * (9994 : ℝ) ^ 3 := by positivity
  have hI_eq : (∑ b ∈ discreteSimplex 5 9994, (maynardFivePoly b) ^ 2) =
      (∑ b ∈ discreteSimplex 5 9994, (maynardFivePolyRaw b) ^ 2) / (250 * (9994 : ℝ) ^ 3) ^ 2 := by
    unfold maynardFivePoly; simp_rw [div_pow]; rw [← Finset.sum_div]
  have hJ_eq : (∑ b' ∈ discreteSimplex 4 9994,
      (maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3)) ^ 2) =
      (∑ b' ∈ discreteSimplex 4 9994, (maynardFivePolyG4 b') ^ 2) /
        (250 * (9994 : ℝ) ^ 3) ^ 2 := by
    simp_rw [div_pow]; rw [← Finset.sum_div]
  generalize (∑ b ∈ discreteSimplex 5 9994, (maynardFivePolyRaw b) ^ 2) = I_raw at *
  generalize (∑ b' ∈ discreteSimplex 4 9994, (maynardFivePolyG4 b') ^ 2) = J_raw at *
  generalize (250 * (9994 : ℝ) ^ 3) = scale_F at *
  set I_norm : ℝ := I_raw / scale_F ^ 2
  set J_norm : ℝ := J_raw / scale_F ^ 2
  have hI_pos : 0 < I_norm := _root_.div_pos hI_raw_pos (pow_pos hscale_pos 2)
  have hIJ_norm : (200056 / 100000 : ℝ) * 10000 * I_norm ≤ 5 * J_norm := by
    dsimp [I_norm, J_norm]
    calc (200056 / 100000 : ℝ) * 10000 * (I_raw / scale_F ^ 2)
        = ((200056 / 100000 : ℝ) * 10000 * I_raw) / scale_F ^ 2 := by ring
      _ ≤ (5 * J_raw) / scale_F ^ 2 := div_le_div_of_nonneg_right hIJ_ratio (sq_nonneg scale_F)
      _ = 5 * (J_raw / scale_F ^ 2) := by ring
  generalize I_norm = In at hI_pos hIJ_norm hI_eq
  generalize J_norm = Jn at hIJ_norm hJ_eq
  let c_D : ℝ := ((100001 / 100000 : ℝ) / 10000) ^ 5 * In
  let c_N_main : ℝ := ((99999 / 100000 : ℝ) / 10000) ^ 6 * Jn
  let c_N : ℝ := (99999 / 100000 : ℝ) * c_N_main
  have hcD_pos : 0 < c_D := mul_pos (by norm_num) hI_pos
  have hratio_main : (200033 / 100000 : ℝ) * c_D ≤ 5 * c_N_main := by
    calc (200033 / 100000 : ℝ) * c_D
        = ((200033 / 100000 : ℝ) * ((100001 / 100000 : ℝ) / 10000) ^ 5) * In := by
            dsimp [c_D]; ring
      _ ≤ (((99999 / 100000 : ℝ) / 10000) ^ 6 * ((200056 / 100000 : ℝ) * 10000)) * In :=
          mul_le_mul_of_nonneg_right (by norm_num) hI_pos.le
      _ = ((99999 / 100000 : ℝ) / 10000) ^ 6 * ((200056 / 100000 : ℝ) * 10000 * In) := by ring
      _ ≤ ((99999 / 100000 : ℝ) / 10000) ^ 6 * (5 * Jn) :=
          mul_le_mul_of_nonneg_left hIJ_norm (by norm_num)
      _ = 5 * c_N_main := by dsimp [c_N_main]; ring
  have hcNm_pos : 0 < c_N_main := by linarith
  have hcN_pos : 0 < c_N := mul_pos (by norm_num) hcNm_pos
  have hratio : (20003 / 10000 : ℝ) * c_D ≤ 5 * c_N := by
    calc (20003 / 10000 : ℝ) * c_D
        ≤ ((99999 / 100000 : ℝ) * (200033 / 100000 : ℝ)) * c_D :=
          mul_le_mul_of_nonneg_right (by norm_num) hcD_pos.le
      _ = (99999 / 100000 : ℝ) * ((200033 / 100000 : ℝ) * c_D) := by ring
      _ ≤ (99999 / 100000 : ℝ) * (5 * c_N_main) :=
          mul_le_mul_of_nonneg_left hratio_main (by norm_num)
      _ = 5 * c_N := by dsimp [c_N]; ring
  refine ⟨c_D, c_N, c_N_main, hcD_pos, hcN_pos, hcNm_pos, hratio, rfl, fun L hL ↦ ?_, fun L ↦ ?_⟩
  · rw [hI_eq]; refine ⟨by dsimp [c_D]; ring, ?_⟩
    calc (3 * c_D / 4) * L ^ 5
        = ((3 / 4 : ℝ) * ((100001 / 100000 : ℝ) / 10000) ^ 5) * (In * L ^ 5) := by
            dsimp [c_D]; ring
      _ ≤ ((99999 / 100000 : ℝ) / 10000) ^ 5 * (In * L ^ 5) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hI_pos.le (pow_nonneg hL 5))
      _ = ((99999 / 100000 : ℝ) * (L / 10000)) ^ 5 * In := by ring
  · rw [hJ_eq]; dsimp [c_N_main]; ring

attribute [irreducible] maynardFivePolyG4

/-! ### 3. Public Five-Tuple Grid Weight and Symmetry Properties -/

private noncomputable def maynardFiveBinIdx (R u : ℕ) : ℕ :=
  ⌈(10000 : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ - 1

/-- Discretized Maynard five-tuple sieve weight on `Fin 5 → ℕ` at grid scale $A = 10000$,
supported on squarefree $W$-coprime integer products strictly below $R$. -/
noncomputable def maynardFiveGridTuple (W R : ℕ) (u : Fin 5 → ℕ) : ℝ :=
  if (R : ℝ) ^ ((1 : ℝ) / 10000) < 2 then 0
  else if Squarefree (∏ i, u i) ∧ (∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i) ∧
      (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994 then
    maynardFivePoly (fun i ↦ maynardFiveBinIdx R (u i))
  else 0

private lemma maynardFiveGridTuple_def (W R : ℕ) (u : Fin 5 → ℕ) :
    maynardFiveGridTuple W R u =
      if (R : ℝ) ^ ((1 : ℝ) / 10000) < 2 then 0
      else if Squarefree (∏ i, u i) ∧ (∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i) ∧
          (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994 then
        maynardFivePoly (fun i ↦ maynardFiveBinIdx R (u i))
      else 0 :=
  rfl

/-- Boundary evaluation: for $R \le 1$, `Nat.maynardFiveGridTuple W R u = 0` everywhere. -/
theorem maynardFiveGridTuple_of_le_one (W : ℕ) {R : ℕ} (hR : R ≤ 1) (u : Fin 5 → ℕ) :
    maynardFiveGridTuple W R u = 0 := by
  rw [maynardFiveGridTuple_def]
  refine ite_eq_left ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR with rfl | rfl
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; norm_num
  · rw [Nat.cast_one, Real.one_rpow]; norm_num

/-- Boundary evaluation: `Nat.maynardFiveGridTuple` vanishes on the unit tuple `(1, 1, 1, 1, 1)`. -/
theorem maynardFiveGridTuple_ones (W R : ℕ) :
    maynardFiveGridTuple W R (fun _ ↦ 1) = 0 := by
  rw [maynardFiveGridTuple_def]; split_ifs with h1 h2
  · rfl
  · exact absurd (h2.2.1 0).2 (by decide)
  · rfl

private lemma two_le_of_grid_rpow {R : ℕ} (h : ¬ (R : ℝ) ^ ((1 : ℝ) / 10000) < 2) :
    2 ≤ R := by
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : R ≤ 1) with rfl | rfl
  · apply h; rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; norm_num
  · apply h; rw [Nat.cast_one, Real.one_rpow]; norm_num

private lemma prod_lt_R_of_binIdx_sum_le {R : ℕ} (hR2 : 2 ≤ R) {u : Fin 5 → ℕ}
    (hu2 : ∀ i, 2 ≤ u i) (hsum : (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994) :
    (∏ i : Fin 5, u i) < R := by
  have hR_pos : (0 : ℝ) < R := by positivity
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR2)
  have hcoord : ∀ i : Fin 5,
      Real.log (u i : ℝ) ≤
        (((maynardFiveBinIdx R (u i) : ℝ) + 1) / 10000) * Real.log (R : ℝ) := fun i ↦ by
    have hu_pos : 0 < Real.log (u i : ℝ) := Real.log_pos (by exact_mod_cast hu2 i)
    have hceil_pos : 1 ≤ ⌈(10000 : ℝ) * Real.log (u i : ℝ) / Real.log (R : ℝ)⌉₊ :=
      Nat.ceil_pos.mpr (by positivity)
    have hidx : ((maynardFiveBinIdx R (u i) : ℝ) + 1) =
        (⌈(10000 : ℝ) * Real.log (u i : ℝ) / Real.log (R : ℝ)⌉₊ : ℝ) := by
      unfold maynardFiveBinIdx; rw [Nat.cast_sub hceil_pos]; push_cast; ring
    have hle := Nat.le_ceil ((10000 : ℝ) * Real.log (u i : ℝ) / Real.log (R : ℝ))
    rw [← hidx, div_le_iff₀ hlogR] at hle; linarith
  have hprod_pos : (0 : ℝ) < ((∏ i : Fin 5, u i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ lt_of_lt_of_le Nat.zero_lt_two (hu2 i))
  have hlog_prod : Real.log (((∏ i : Fin 5, u i : ℕ) : ℝ)) < Real.log (R : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ ↦ by have := hu2 i; positivity)]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin 5) _ ↦ hcoord i
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hsum_cast : (∑ i : Fin 5, (maynardFiveBinIdx R (u i) : ℝ)) ≤ 9994 := by
      exact_mod_cast hsum
    have h9999 : ((∑ i : Fin 5, (maynardFiveBinIdx R (u i) : ℝ)) + 5 * 1) / 10000 ≤
        9999 / 10000 := by linarith
    nlinarith
  exact_mod_cast (Real.log_lt_log_iff hprod_pos hR_pos).mp hlog_prod

private lemma nat_coprime_prod_right {ι : Type*} (s : Finset ι) (f : ι → ℕ) {a : ℕ}
    (h : ∀ b ∈ s, a.Coprime (f b)) : a.Coprime (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x t)).mul_right
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

private lemma nat_coprime_prod_left {ι : Type*} (s : Finset ι) (f : ι → ℕ) {w : ℕ}
    (h : ∀ i ∈ s, (f i).Coprime w) : (∏ i ∈ s, f i).Coprime w :=
  (nat_coprime_prod_right s f fun i hi ↦ (h i hi).symm).symm

/-- Support property of `Nat.maynardFiveGridTuple`: every tuple with nonzero weight has squarefree
$W$-coprime product strictly below $R$. -/
theorem maynardFiveGridTuple_support {W R : ℕ} {u : Fin 5 → ℕ}
    (h : maynardFiveGridTuple W R u ≠ 0) :
    (∏ i, u i) < R ∧ Squarefree (∏ i, u i) ∧ (∏ i, u i).Coprime W := by
  rw [maynardFiveGridTuple_def] at h
  by_cases h1 : (R : ℝ) ^ ((1 : ℝ) / 10000) < 2
  · exact absurd (ite_eq_left h1) h
  · rw [ite_eq_right h1] at h
    by_cases h2 : Squarefree (∏ i, u i) ∧ (∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i) ∧
        (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994
    · rcases h2 with ⟨hsq, hu_mem, hsum⟩
      exact ⟨prod_lt_R_of_binIdx_sum_le (two_le_of_grid_rpow h1) (fun i ↦ (hu_mem i).2) hsum,
        hsq, nat_coprime_prod_left Finset.univ u
          fun i _ ↦ (mem_sqfreeCoprimeFinset_iff.mp (hu_mem i).1).2.2.2⟩
    · exact absurd (ite_eq_right h2) h

/-- Nonnegativity of `Nat.maynardFiveGridTuple`. -/
theorem maynardFiveGridTuple_nonneg (W R : ℕ) (u : Fin 5 → ℕ) :
    0 ≤ maynardFiveGridTuple W R u := by
  rw [maynardFiveGridTuple_def]; split_ifs with h1 h2
  · exact le_rfl
  · exact (maynardFivePoly_bounds h2.2.2).1
  · exact le_rfl

/-- Upper bound `Nat.maynardFiveGridTuple W R u ≤ 1`. -/
theorem maynardFiveGridTuple_le_one (W R : ℕ) (u : Fin 5 → ℕ) :
    maynardFiveGridTuple W R u ≤ 1 := by
  rw [maynardFiveGridTuple_def]; split_ifs with h1 h2
  · exact zero_le_one
  · exact (maynardFivePoly_bounds h2.2.2).2
  · exact zero_le_one

private lemma fin_prod_insertNth_eq_snoc {M : Type*} [CommMonoid M] {d : ℕ} (g : ℕ → M)
    (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ) :
    (∏ i : Fin (d + 1), g (j.insertNth (α := fun _ ↦ ℕ) r₀ u' i)) =
      ∏ i : Fin (d + 1), g (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i) := by
  rw [Fin.prod_univ_succAbove (fun i ↦ g (j.insertNth (α := fun _ ↦ ℕ) r₀ u' i)) j,
    Fin.prod_univ_castSucc (fun i ↦ g (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i))]
  simp [mul_comm]

private lemma fin_sum_insertNth_eq_snoc {M : Type*} [AddCommMonoid M] {d : ℕ} (g : ℕ → M)
    (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ) :
    (∑ i : Fin (d + 1), g (j.insertNth (α := fun _ ↦ ℕ) r₀ u' i)) =
      ∑ i : Fin (d + 1), g (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i) := by
  rw [Fin.sum_univ_succAbove (fun i ↦ g (j.insertNth (α := fun _ ↦ ℕ) r₀ u' i)) j,
    Fin.sum_univ_castSucc (fun i ↦ g (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i))]
  simp [add_comm]

private lemma fin_forall_insertNth_iff_snoc {d : ℕ} (P : ℕ → Prop)
    (j : Fin (d + 1)) (r₀ : ℕ) (u' : Fin d → ℕ) :
    (∀ i : Fin (d + 1), P (j.insertNth (α := fun _ ↦ ℕ) r₀ u' i)) ↔
      (∀ i : Fin (d + 1), P (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i)) := by
  rw [j.forall_iff_succAbove, Fin.forall_fin_succ']
  simp [and_comm]

/-- Coordinate-insertion symmetry of `Nat.maynardFiveGridTuple`. -/
theorem maynardFiveGridTuple_insertNth (W R : ℕ) (j : Fin 5) (r₀ : ℕ) (u' : Fin 4 → ℕ) :
    maynardFiveGridTuple W R (j.insertNth r₀ u') =
      maynardFiveGridTuple W R (Fin.snoc u' r₀) := by
  have hp := fin_prod_insertNth_eq_snoc id j r₀ u'
  dsimp only [id] at hp
  have hall := fin_forall_insertNth_iff_snoc
    (fun x ↦ x ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ x) j r₀ u'
  have hs := fin_sum_insertNth_eq_snoc (maynardFiveBinIdx R) j r₀ u'
  have hpoly :
      maynardFivePoly (fun i ↦ maynardFiveBinIdx R (j.insertNth (α := fun _ ↦ ℕ) r₀ u' i)) =
        maynardFivePoly (fun i ↦ maynardFiveBinIdx R (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i)) := by
    unfold maynardFivePoly maynardFivePolyRaw
    rw [hs, fin_sum_insertNth_eq_snoc (fun x ↦ rBinom 2 (maynardFiveBinIdx R x)) j r₀ u']
  rw [maynardFiveGridTuple_def, maynardFiveGridTuple_def]
  by_cases h1 : (R : ℝ) ^ ((1 : ℝ) / 10000) < 2
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1, hpoly]
    have hiff : (Squarefree (∏ i, j.insertNth (α := fun _ ↦ ℕ) r₀ u' i) ∧
        (∀ i, j.insertNth (α := fun _ ↦ ℕ) r₀ u' i ∈ sqfreeCoprimeFinset W R ∧
          2 ≤ j.insertNth (α := fun _ ↦ ℕ) r₀ u' i) ∧
        (∑ i, maynardFiveBinIdx R (j.insertNth (α := fun _ ↦ ℕ) r₀ u' i)) ≤ 9994) ↔
      (Squarefree (∏ i, Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i) ∧
        (∀ i, Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i ∈ sqfreeCoprimeFinset W R ∧
          2 ≤ Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i) ∧
        (∑ i, maynardFiveBinIdx R (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i)) ≤ 9994) := by
      rw [hp, hall, hs]
    by_cases h2 : Squarefree (∏ i, Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i) ∧
        (∀ i, Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i ∈ sqfreeCoprimeFinset W R ∧
          2 ≤ Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i) ∧
        (∑ i, maynardFiveBinIdx R (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i)) ≤ 9994
    · rw [ite_eq_left (hiff.mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (fun hc ↦ h2 (hiff.mp hc)), ite_eq_right h2]

/-! ### 4. Grid Bin Partition and Variational Concentration Bound -/

private noncomputable def fiveGridCut (R j : ℕ) : ℝ :=
  (R : ℝ) ^ ((j : ℝ) / 10000)

private noncomputable def fiveGridBin (W R b : ℕ) : Finset ℕ :=
  sqfreeCoprimeFinset W ⌊fiveGridCut R (b + 1)⌋₊ \ sqfreeCoprimeFinset W ⌊fiveGridCut R b⌋₊

private lemma fiveGridCut_mono {R : ℕ} (hR : 1 ≤ R) {i j : ℕ} (hij : i ≤ j) :
    fiveGridCut R i ≤ fiveGridCut R j :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR)
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by norm_num))

private lemma not_grid_rpow_lt_of_cut {R : ℕ} (hR_cut : 2 ≤ fiveGridCut R 1) :
    ¬ (R : ℝ) ^ ((1 : ℝ) / 10000) < 2 := by
  unfold fiveGridCut at hR_cut; norm_num at hR_cut; linarith

private lemma ceil_five_log_le_iff {R u j : ℕ} (hR : 2 ≤ R) (hu : 2 ≤ u) :
    ⌈(10000 : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ j ↔ u ≤ ⌊fiveGridCut R j⌋₊ := by
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu_pos : (0 : ℝ) < u := by positivity
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hx_pos : 0 < fiveGridCut R j := Real.rpow_pos_of_pos hR_pos _
  rw [Nat.ceil_le, div_le_iff₀ hlogR,
    show (j : ℝ) * Real.log (R : ℝ) = (10000 : ℝ) * Real.log (fiveGridCut R j) by
      unfold fiveGridCut; rw [Real.log_rpow hR_pos]; ring,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 10000),
    Real.log_le_log_iff hu_pos hx_pos, Nat.le_floor_iff hx_pos.le]

private lemma mem_fiveGridBin_iff {W R b u : ℕ} (hR_cut : 2 ≤ fiveGridCut R 1) (hb : b ≤ 9994) :
    u ∈ fiveGridBin W R b ↔
      u ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u ∧ maynardFiveBinIdx R u = b := by
  have hR2 : 2 ≤ R := two_le_of_grid_rpow (not_grid_rpow_lt_of_cut hR_cut)
  have htop_le : ⌊fiveGridCut R (b + 1)⌋₊ ≤ R := by
    have hm := fiveGridCut_mono (R := R) (by omega) (by omega : b + 1 ≤ 10000)
    unfold fiveGridCut at hm ⊢
    exact (Nat.floor_mono (by simpa using hm : (R : ℝ) ^ (((b + 1 : ℕ) : ℝ) / 10000) ≤ R)).trans_eq
      (Nat.floor_natCast R)
  constructor
  · intro hu
    rcases Finset.mem_sdiff.mp hu with ⟨hu_in, hu_not⟩
    have huR : u ∈ sqfreeCoprimeFinset W R := sqfreeCoprimeFinset_mono htop_le hu_in
    rw [mem_sqfreeCoprimeFinset_iff] at hu_in hu_not
    rcases hu_in with ⟨hu1, hu_le_b1, hsq, hcop⟩
    have hu_gt_b : ¬ u ≤ ⌊fiveGridCut R b⌋₊ := fun hle ↦ hu_not ⟨hu1, hle, hsq, hcop⟩
    have hcut0 : 1 ≤ ⌊fiveGridCut R b⌋₊ := by
      have h1 : (1 : ℝ) ≤ fiveGridCut R b := by
        simpa [fiveGridCut] using fiveGridCut_mono (R := R) (by omega) (Nat.zero_le b)
      exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast h1)
    have hu2 : 2 ≤ u := by omega
    have hc_le := (ceil_five_log_le_iff hR2 hu2).mpr hu_le_b1
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR2)
    have hlogu : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast hu2)
    have hc_pos : 1 ≤ ⌈(10000 : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ :=
      Nat.ceil_pos.mpr (by positivity)
    have hc_gt : ¬ ⌈(10000 : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ b := by
      rcases eq_or_ne b 0 with rfl | _
      · omega
      · exact fun hle ↦ hu_gt_b ((ceil_five_log_le_iff hR2 hu2).mp hle)
    exact ⟨huR, hu2, by unfold maynardFiveBinIdx; omega⟩
  · rintro ⟨huR, hu2, rfl⟩
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR2)
    have hlogu : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast hu2)
    have hc_pos : 1 ≤ ⌈(10000 : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ :=
      Nat.ceil_pos.mpr (by positivity)
    have hc_eq : ⌈(10000 : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ =
        maynardFiveBinIdx R u + 1 := by unfold maynardFiveBinIdx; omega
    have hu_le_b1 : u ≤ ⌊fiveGridCut R (maynardFiveBinIdx R u + 1)⌋₊ :=
      (ceil_five_log_le_iff hR2 hu2).mp hc_eq.le
    have hu_not_b : ¬ u ≤ ⌊fiveGridCut R (maynardFiveBinIdx R u)⌋₊ := by
      rcases eq_or_ne (maynardFiveBinIdx R u) 0 with h0 | _
      · rw [h0]; unfold fiveGridCut; simp; omega
      · exact fun hle ↦ by have := (ceil_five_log_le_iff hR2 hu2).mpr hle; omega
    rcases mem_sqfreeCoprimeFinset_iff.mp huR with ⟨hu1, _, hsq, hcop⟩
    exact Finset.mem_sdiff.mpr ⟨mem_sqfreeCoprimeFinset_iff.mpr ⟨hu1, hu_le_b1, hsq, hcop⟩,
      fun hmem ↦ hu_not_b (mem_sqfreeCoprimeFinset_iff.mp hmem).2.1⟩

private lemma disjoint_fiveGridBin {W R b₁ b₂ : ℕ} (hR_cut : 2 ≤ fiveGridCut R 1)
    (hb₁ : b₁ ≤ 9994) (hb₂ : b₂ ≤ 9994) (hne : b₁ ≠ b₂) :
    Disjoint (fiveGridBin W R b₁) (fiveGridBin W R b₂) :=
  Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦
    hne (((mem_fiveGridBin_iff hR_cut hb₁).mp hu₁).2.2.symm.trans
      ((mem_fiveGridBin_iff hR_cut hb₂).mp hu₂).2.2)

private lemma pairwiseDisjoint_piFinset_fiveGridBin (k W R : ℕ) (hR_cut : 2 ≤ fiveGridCut R 1) :
    ((discreteSimplex k 9994 : Finset (Fin k → ℕ)) : Set (Fin k → ℕ)).PairwiseDisjoint
      (fun b ↦ Fintype.piFinset (fun i : Fin k ↦ fiveGridBin W R (b i))) ∧
    (discreteSimplex k 9994).biUnion
      (fun b ↦ Fintype.piFinset (fun i : Fin k ↦ fiveGridBin W R (b i))) ⊆
      Fintype.piFinset (fun _ : Fin k ↦ sqfreeCoprimeFinset W R) := by
  refine ⟨fun b₁ hb₁ b₂ hb₂ hne ↦ ?_, Finset.biUnion_subset.mpr fun b hb u hu ↦
    Fintype.mem_piFinset.mpr fun i ↦ ((mem_fiveGridBin_iff hR_cut
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (mem_discreteSimplex_iff.mp hb))).mp (Fintype.mem_piFinset.mp hu i)).1⟩
  have hex : ∃ i, b₁ i ≠ b₂ i := by by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
  have hd := disjoint_fiveGridBin (W := W) hR_cut
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans
      (mem_discreteSimplex_iff.mp hb₁))
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans
      (mem_discreteSimplex_iff.mp hb₂)) hi₀
  exact Finset.disjoint_left.mp hd (Fintype.mem_piFinset.mp hu₁ i₀)
    (Fintype.mem_piFinset.mp hu₂ i₀)

private lemma sum_fiveGridBin_inv_totient_bounds {W R b : ℕ} {K_W : ℝ}
    (hR_cut : 2 ≤ fiveGridCut R 1) (_hb : b ≤ 9994)
    (hKW : ∀ x : ℝ, 1 ≤ x →
      |sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K_W)
    (hL_large : 200000 * K_W ≤ ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / 10000) :
    let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
    (99999 / 100000 : ℝ) * (L / 10000) ≤ ∑ u ∈ fiveGridBin W R b, (u.totient : ℝ)⁻¹ ∧
      ∑ u ∈ fiveGridBin W R b, (u.totient : ℝ)⁻¹ ≤ (100001 / 100000 : ℝ) * (L / 10000) := by
  have hR2 : 2 ≤ R := two_le_of_grid_rpow (not_grid_rpow_lt_of_cut hR_cut)
  have hR_pos : (0 : ℝ) < R := by positivity
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  have hsdiff : ∑ u ∈ fiveGridBin W R b, (u.totient : ℝ)⁻¹ =
      sqfreeTotientSum W (fiveGridCut R (b + 1)) - sqfreeTotientSum W (fiveGridCut R b) := by
    have hs := Finset.sum_sdiff (f := fun u : ℕ ↦ (u.totient : ℝ)⁻¹)
      (sqfreeCoprimeFinset_mono (W := W)
        (Nat.floor_mono (fiveGridCut_mono (R := R) (by omega) (Nat.le_succ b))))
    unfold fiveGridBin; rw [sqfreeTotientSum_def, sqfreeTotientSum_def]; linarith
  have hcut1 : ∀ m : ℕ, 1 ≤ fiveGridCut R m := fun m ↦ by
    simpa [fiveGridCut] using fiveGridCut_mono (R := R) (by omega) (Nat.zero_le m)
  have hlog_m : ∀ m : ℕ, (W.totient : ℝ) / (W : ℝ) * Real.log (fiveGridCut R m) =
      (m : ℝ) * (L / 10000) := fun m ↦ by
    dsimp [L]; unfold fiveGridCut; rw [Real.log_rpow hR_pos]; ring
  have hb1 := hKW (fiveGridCut R (b + 1)) (hcut1 (b + 1))
  have hb0 := hKW (fiveGridCut R b) (hcut1 b)
  rw [hlog_m (b + 1), Nat.cast_add, Nat.cast_one, abs_le] at hb1
  rw [hlog_m b, abs_le] at hb0
  rw [hsdiff]; exact ⟨by linarith, by linarith⟩

private noncomputable def maynardFiveUnsqTuple (W R : ℕ) (u : Fin 5 → ℕ) : ℝ :=
  if (R : ℝ) ^ ((1 : ℝ) / 10000) < 2 then 0
  else if (∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i) ∧
      (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994 then
    maynardFivePoly (fun i ↦ maynardFiveBinIdx R (u i))
  else 0

private lemma maynardFiveUnsqTuple_bounds (W R : ℕ) (u : Fin 5 → ℕ) :
    0 ≤ maynardFiveUnsqTuple W R u ∧ maynardFiveUnsqTuple W R u ≤ 1 ∧
      maynardFiveGridTuple W R u ≤ maynardFiveUnsqTuple W R u := by
  unfold maynardFiveGridTuple maynardFiveUnsqTuple
  by_cases h1 : (R : ℝ) ^ ((1 : ℝ) / 10000) < 2
  · rw [ite_eq_left h1, ite_eq_left h1]; exact ⟨le_rfl, zero_le_one, le_rfl⟩
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i) ∧
        (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994
    · obtain ⟨hb1, hb2⟩ := maynardFivePoly_bounds h2.2
      rw [ite_eq_left h2]
      by_cases hsq : Squarefree (∏ i, u i)
      · rw [ite_eq_left ⟨hsq, h2⟩]; exact ⟨hb1, hb2, le_rfl⟩
      · rw [ite_eq_right (fun h ↦ hsq h.1)]; exact ⟨hb1, hb2, hb1⟩
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2)]; exact ⟨le_rfl, zero_le_one, le_rfl⟩

private lemma sum_piFinset_prod {k : ℕ} {S : Finset ℕ} (t : Fin k → Finset ℕ)
    (ht : ∀ i, t i ⊆ S) (w : ℕ → ℝ) :
    (∑ u ∈ Fintype.piFinset t, ∏ i : Fin k, w (u i)) = ∏ i : Fin k, ∑ a ∈ t i, w a := by
  have hpt : ∀ u : Fin k → ℕ, (∏ i : Fin k, if u i ∈ t i then w (u i) else 0) =
      if ∀ i, u i ∈ t i then ∏ i : Fin k, w (u i) else 0 := fun u ↦ by
    by_cases h : ∀ i, u i ∈ t i
    · rw [ite_eq_left h]; exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (h i)
    · rw [ite_eq_right h]; push Not at h; rcases h with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  have hlhs : (∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
      ∏ i : Fin k, if u i ∈ t i then w (u i) else 0) =
      ∑ u ∈ Fintype.piFinset t, ∏ i : Fin k, w (u i) := by
    simp_rw [hpt, ← Finset.sum_filter]; congr 1; ext u
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ht i (h i), h⟩⟩
  rw [← hlhs, Finset.sum_prod_piFinset S (fun i a ↦ if a ∈ t i then w a else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]; congr 1; ext a
  simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht i h, h⟩⟩

private lemma sum_sqfreeCoprimeFinset_dvd_inv_totient_le {W R p : ℕ} (hp : p.Prime) :
    (∑ u ∈ (sqfreeCoprimeFinset W R).filter (p ∣ ·), (u.totient : ℝ)⁻¹) ≤
      (p.totient : ℝ)⁻¹ * sqfreeTotientSum W (R : ℝ) := by
  set S := sqfreeCoprimeFinset W R; set Sp := S.filter (p ∣ ·)
  have hinj : Set.InjOn (· / p) (Sp : Set ℕ) := fun u₁ hu₁ u₂ hu₂ hdiv ↦ by
    dsimp at hdiv; rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hu₁).2, hdiv,
      Nat.div_mul_cancel (Finset.mem_filter.mp hu₂).2]
  have himg : Sp.image (· / p) ⊆ S := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huS, hdvd⟩
    rcases mem_sqfreeCoprimeFinset_iff.mp huS with ⟨hu1, huR, hsq, hcop⟩
    have hmul : u / p * p = u := Nat.div_mul_cancel hdvd
    exact mem_sqfreeCoprimeFinset_iff.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hu1 hdvd) hp.pos, (Nat.div_le_self u p).trans huR,
        (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).2.1,
        (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hcop)).1⟩
  have hterm : ∀ u ∈ Sp, (u.totient : ℝ)⁻¹ = (p.totient : ℝ)⁻¹ * ((u / p).totient : ℝ)⁻¹ :=
    fun u hu ↦ by
      rcases Finset.mem_filter.mp hu with ⟨huS, hdvd⟩
      have hsq := (mem_sqfreeCoprimeFinset_iff.mp huS).2.2.1
      have hmul : u / p * p = u := Nat.div_mul_cancel hdvd
      have htot : u.totient = (u / p).totient * p.totient := by
        conv_lhs => rw [← hmul]
        exact Nat.totient_mul (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
      rw [htot, Nat.cast_mul, mul_inv, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_image (f := fun a : ℕ ↦ (a.totient : ℝ)⁻¹) hinj,
    ← show ∑ a ∈ S, (a.totient : ℝ)⁻¹ = sqfreeTotientSum W (R : ℝ) by
      rw [sqfreeTotientSum_def, Nat.floor_natCast]]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) (by positivity)

private lemma sum_piFinset_pair_dvd_inv_totient_le {W R p : ℕ} (hp : p.Prime)
    {i₁ i₂ : Fin 5} (hne : i₁ ≠ i₂) :
    (∑ u ∈ (Fintype.piFinset (fun _ : Fin 5 ↦ sqfreeCoprimeFinset W R)).filter
        (fun u ↦ p ∣ u i₁ ∧ p ∣ u i₂),
      (∏ i : Fin 5, ((u i).totient : ℝ))⁻¹) ≤
      ((p.totient : ℝ)⁻¹) ^ 2 * (sqfreeTotientSum W (R : ℝ)) ^ 5 := by
  set S := sqfreeCoprimeFinset W R
  let w : ℕ → ℝ := fun a ↦ (a.totient : ℝ)⁻¹
  have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin 5)).erase i₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
  rw [Finset.sum_filter]
  have hpt : ∀ u : Fin 5 → ℕ,
      (if p ∣ u i₁ ∧ p ∣ u i₂ then (∏ i : Fin 5, ((u i).totient : ℝ))⁻¹ else 0) =
        ∏ i : Fin 5,
          if i = i₁ ∨ i = i₂ then (if p ∣ u i then w (u i) else 0) else w (u i) := fun u ↦ by
    rw [← Finset.prod_inv_distrib]
    change (if p ∣ u i₁ ∧ p ∣ u i₂ then ∏ i : Fin 5, w (u i) else 0) = _
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ w (u i)) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ w (u i)) hi₂_mem,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂_mem]
    have hrest : (∏ i ∈ (Finset.univ.erase i₁).erase i₂,
        if i = i₁ ∨ i = i₂ then (if p ∣ u i then w (u i) else 0) else w (u i)) =
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, w (u i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rcases Finset.mem_erase.mp hi with ⟨hi2, hi1⟩
        simp [(Finset.mem_erase.mp hi1).1, hi2]
    rw [hrest]; simp only [true_or, or_true, ↓reduceIte]
    by_cases h1 : p ∣ u i₁ <;> by_cases h2 : p ∣ u i₂ <;> simp [h1, h2]
  simp_rw [hpt]
  rw [Finset.sum_prod_piFinset S
      (fun (i : Fin 5) (a : ℕ) ↦ if i = i₁ ∨ i = i₂ then (if p ∣ a then w a else 0) else w a),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂_mem]
  simp only [true_or, or_true, ↓reduceIte, ← Finset.sum_filter]
  have hrest_sum : (∏ x ∈ (Finset.univ.erase i₁).erase i₂,
      ∑ a ∈ S, if x = i₁ ∨ x = i₂ then (if p ∣ a then w a else 0) else w a) =
      (sqfreeTotientSum W (R : ℝ)) ^ 3 := by
    have hc : ∀ x ∈ ((Finset.univ : Finset (Fin 5)).erase i₁).erase i₂,
        (∑ a ∈ S, if x = i₁ ∨ x = i₂ then (if p ∣ a then w a else 0) else w a) =
          sqfreeTotientSum W (R : ℝ) := fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hx2, hx1⟩
      simp only [(Finset.mem_erase.mp hx1).1, hx2, or_self, ↓reduceIte, w]
      rw [sqfreeTotientSum_def, Nat.floor_natCast]
    have hcard3 : (((Finset.univ : Finset (Fin 5)).erase i₁).erase i₂).card = 3 := by
      rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard3]
  rw [hrest_sum]
  have hdvd := sum_sqfreeCoprimeFinset_dvd_inv_totient_le (W := W) (R := R) hp
  have hG_nn : 0 ≤ sqfreeTotientSum W (R : ℝ) := sqfreeTotientSum_nonneg W (R : ℝ)
  have hXX := mul_le_mul hdvd hdvd (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  exact ((mul_assoc _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_right hXX (pow_nonneg hG_nn 3))).trans_eq (by ring)

private lemma sum_not_squarefree_prod_inv_totient_le {B₀ W R : ℕ} (hB₀ : 3 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    (∑ u ∈ (Fintype.piFinset (fun _ : Fin 5 ↦ sqfreeCoprimeFinset W R)).filter
        (fun u ↦ ¬ Squarefree (∏ i : Fin 5, u i)),
      (∏ i : Fin 5, ((u i).totient : ℝ))⁻¹) ≤
      (50 / ((B₀ : ℝ) - 1)) * (sqfreeTotientSum W (R : ℝ)) ^ 5 := by
  classical
  set S := sqfreeCoprimeFinset W R
  set Ω := Fintype.piFinset (fun _ : Fin 5 ↦ S)
  set PS := (S.erase 1).filter Nat.Prime
  let pairs := (Finset.univ ×ˢ (Finset.univ : Finset (Fin 5))).filter (fun q ↦ q.1 ≠ q.2)
  have hsq_prod : ∀ u ∈ Ω, (Pairwise fun i j : Fin 5 ↦ (u i).Coprime (u j)) →
      Squarefree (∏ i : Fin 5, u i) := fun u hu hpair ↦ by
    have hrec : ∀ s : Finset (Fin 5), Squarefree (∏ i ∈ s, u i) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact squarefree_one
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        exact Nat.squarefree_mul_iff.mpr
          ⟨nat_coprime_prod_right t u fun b hb ↦ hpair fun h ↦ ha (h ▸ hb),
            (mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp hu a)).2.2.1, ih⟩
    exact hrec Finset.univ
  have hsub : Ω.filter (fun u ↦ ¬ Squarefree (∏ i : Fin 5, u i)) ⊆
      pairs.biUnion (fun q ↦ PS.biUnion (fun p ↦ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2))) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huΩ, hnsq⟩
    have hnpair : ¬ Pairwise (fun i j : Fin 5 ↦ (u i).Coprime (u j)) :=
      fun hp ↦ hnsq (hsq_prod u huΩ hp)
    unfold Pairwise at hnpair; push Not at hnpair
    rcases hnpair with ⟨i₁, i₂, hne, hncop⟩
    obtain ⟨p, hp, hdvd_g⟩ :=
      Nat.exists_prime_and_dvd (by rwa [ne_eq, ← Nat.coprime_iff_gcd_eq_one])
    have hd1 : p ∣ u i₁ := hdvd_g.trans (Nat.gcd_dvd_left _ _)
    have hd2 : p ∣ u i₂ := hdvd_g.trans (Nat.gcd_dvd_right _ _)
    rcases mem_sqfreeCoprimeFinset_iff.mp (Fintype.mem_piFinset.mp huΩ i₁) with
      ⟨hu1, huR, _, hcopW⟩
    have hpS : p ∈ PS := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hp.ne_one, mem_sqfreeCoprimeFinset_iff.mpr
        ⟨hp.one_le, (Nat.le_of_dvd hu1 hd1).trans huR, hp.squarefree,
          hcopW.coprime_dvd_left hd1⟩⟩, hp⟩
    exact Finset.mem_biUnion.mpr ⟨(i₁, i₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩,
      Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨huΩ, hd1, hd2⟩⟩⟩
  have hbi_le : ∀ {α β : Type} [DecidableEq β] (A : Finset α) (T : α → Finset β)
      {f : β → ℝ} (_ : ∀ x, 0 ≤ f x),
      ∑ x ∈ A.biUnion T, f x ≤ ∑ a ∈ A, ∑ x ∈ T a, f x := by
    intro α β _ A T f hf
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion := Finset.sum_union_inter (s₁ := T a) (s₂ := A.biUnion T) (f := f)
      have hinter : 0 ≤ ∑ x ∈ T a ∩ A.biUnion T, f x := Finset.sum_nonneg fun x _ ↦ hf x
      linarith
  have hf_nn : ∀ u : Fin 5 → ℕ, 0 ≤ (∏ i : Fin 5, ((u i).totient : ℝ))⁻¹ :=
    fun _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hPS_le : ∑ p ∈ PS, ((p.totient : ℝ)⁻¹) ^ 2 ≤ 2 / ((B₀ : ℝ) - 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans
      (sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le hB₀ hW_primes)
  have hcard_pairs : (pairs.card : ℝ) ≤ 25 := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (by decide) : pairs.card ≤ 25)
  have hG5_nn : 0 ≤ (sqfreeTotientSum W (R : ℝ)) ^ 5 := pow_nonneg (sqfreeTotientSum_nonneg W _) 5
  calc ∑ u ∈ Ω.filter (fun u ↦ ¬ Squarefree (∏ i : Fin 5, u i)),
        (∏ i : Fin 5, ((u i).totient : ℝ))⁻¹
      ≤ ∑ q ∈ pairs, ∑ p ∈ PS,
          ∑ u ∈ Ω.filter (fun u ↦ p ∣ u q.1 ∧ p ∣ u q.2),
            (∏ i : Fin 5, ((u i).totient : ℝ))⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hf_nn u).trans
          ((hbi_le pairs _ hf_nn).trans (Finset.sum_le_sum fun _ _ ↦ hbi_le PS _ hf_nn))
    _ ≤ ∑ _q ∈ pairs, ∑ p ∈ PS,
          ((p.totient : ℝ)⁻¹) ^ 2 * (sqfreeTotientSum W (R : ℝ)) ^ 5 :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun p hp ↦
          sum_piFinset_pair_dvd_inv_totient_le (Finset.mem_filter.mp hp).2
            (Finset.mem_filter.mp hq).2
    _ = (pairs.card : ℝ) * (∑ p ∈ PS, ((p.totient : ℝ)⁻¹) ^ 2) *
          (sqfreeTotientSum W (R : ℝ)) ^ 5 := by
        rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 25 * (2 / ((B₀ : ℝ) - 1)) * (sqfreeTotientSum W (R : ℝ)) ^ 5 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcard_pairs hPS_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by norm_num)) hG5_nn
    _ = (50 / ((B₀ : ℝ) - 1)) * (sqfreeTotientSum W (R : ℝ)) ^ 5 := by ring

private lemma unsq_D_bounds {W R : ℕ} {K_W : ℝ} (hR_cut : 2 ≤ fiveGridCut R 1)
    (hKW : ∀ x : ℝ, 1 ≤ x →
      |sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K_W)
    (hL_large : 200000 * K_W ≤ ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / 10000) :
    let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
    let I_norm := ∑ b ∈ discreteSimplex 5 9994, (maynardFivePoly b) ^ 2
    let D_unsq := ∑ u ∈ Fintype.piFinset (fun _ : Fin 5 ↦ sqfreeCoprimeFinset W R),
      (maynardFiveUnsqTuple W R u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ)
    ((99999 / 100000 : ℝ) * (L / 10000)) ^ 5 * I_norm ≤ D_unsq ∧
      D_unsq ≤ ((100001 / 100000 : ℝ) * (L / 10000)) ^ 5 * I_norm := by
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  set Ω := Fintype.piFinset (fun _ : Fin 5 ↦ sqfreeCoprimeFinset W R)
  have hnot_lt : ¬ (R : ℝ) ^ ((1 : ℝ) / 10000) < 2 := not_grid_rpow_lt_of_cut hR_cut
  let box5 (b : Fin 5 → ℕ) : Finset (Fin 5 → ℕ) :=
    Fintype.piFinset (fun i ↦ fiveGridBin W R (b i))
  obtain ⟨hdisj_box, hbi_sub⟩ := pairwiseDisjoint_piFinset_fiveGridBin 5 W R hR_cut
  have hsupp_in : ∀ u ∈ Ω, u ∉ (discreteSimplex 5 9994).biUnion box5 →
      maynardFiveUnsqTuple W R u = 0 := fun u _ hnot ↦ by
    unfold maynardFiveUnsqTuple; rw [ite_eq_right hnot_lt]
    by_cases h2 : (∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i) ∧
        (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994
    · exfalso; apply hnot
      exact Finset.mem_biUnion.mpr ⟨fun i ↦ maynardFiveBinIdx R (u i),
        mem_discreteSimplex_iff.mpr h2.2,
        Fintype.mem_piFinset.mpr fun i ↦ (mem_fiveGridBin_iff hR_cut
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h2.2)).mpr
          ⟨(h2.1 i).1, (h2.1 i).2, rfl⟩⟩
    · exact ite_eq_right h2
  have hbin_sub5 : ∀ b ∈ discreteSimplex 5 9994, ∀ i : Fin 5,
      fiveGridBin W R (b i) ⊆ sqfreeCoprimeFinset W R := fun b hb i a ha ↦
    ((mem_fiveGridBin_iff hR_cut
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (mem_discreteSimplex_iff.mp hb))).mp ha).1
  have hsum_eq : (∑ u ∈ Ω, (maynardFiveUnsqTuple W R u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ)) =
      ∑ b ∈ discreteSimplex 5 9994, (maynardFivePoly b) ^ 2 *
        ∏ i : Fin 5, ∑ a ∈ fiveGridBin W R (b i), (a.totient : ℝ)⁻¹ := by
    rw [← Finset.sum_subset hbi_sub (fun u hu hnot ↦ by simp [hsupp_in u hu hnot]),
      Finset.sum_biUnion hdisj_box]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hpt : ∀ u ∈ box5 b,
        (maynardFiveUnsqTuple W R u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ) =
          (maynardFivePoly b) ^ 2 * ∏ i : Fin 5, ((u i).totient : ℝ)⁻¹ := fun u hu ↦ by
      have hu_i : ∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i ∧ maynardFiveBinIdx R (u i) = b i :=
        fun i ↦ (mem_fiveGridBin_iff hR_cut
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
            (mem_discreteSimplex_iff.mp hb))).mp (Fintype.mem_piFinset.mp hu i)
      have hval : maynardFiveUnsqTuple W R u = maynardFivePoly b := by
        unfold maynardFiveUnsqTuple
        have hcond : (∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i) ∧
            (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994 :=
          ⟨fun i ↦ ⟨(hu_i i).1, (hu_i i).2.1⟩, by
            simpa [funext fun i ↦ (hu_i i).2.2] using mem_discreteSimplex_iff.mp hb⟩
        rw [ite_eq_right hnot_lt, ite_eq_left hcond]
        congr 1; exact funext fun i ↦ (hu_i i).2.2
      rw [hval, div_eq_mul_inv, Finset.prod_inv_distrib]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum,
      sum_piFinset_prod (fun i ↦ fiveGridBin W R (b i)) (hbin_sub5 b hb)
        (fun a ↦ (a.totient : ℝ)⁻¹)]
  dsimp only
  rw [hsum_eq, Finset.mul_sum, Finset.mul_sum]
  have hL_nn : 0 ≤ (99999 / 100000 : ℝ) * (L / 10000) := by
    have hR2 : 2 ≤ R := two_le_of_grid_rpow hnot_lt
    have : 0 ≤ Real.log (R : ℝ) := (Real.log_pos (by exact_mod_cast hR2)).le
    dsimp [L]; positivity
  refine ⟨Finset.sum_le_sum fun b hb ↦ ?_, Finset.sum_le_sum fun b hb ↦ ?_⟩
  · rw [mul_comm _ ((maynardFivePoly b) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ((99999 / 100000 : ℝ) * (L / 10000)) ^ 5
        = ∏ _i : Fin 5, ((99999 / 100000 : ℝ) * (L / 10000)) := by simp
      _ ≤ ∏ i : Fin 5, ∑ a ∈ fiveGridBin W R (b i), (a.totient : ℝ)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hL_nn) fun i _ ↦
            (sum_fiveGridBin_inv_totient_bounds hR_cut
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
                (mem_discreteSimplex_iff.mp hb)) hKW hL_large).1
  · rw [mul_comm _ ((maynardFivePoly b) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ∏ i : Fin 5, ∑ a ∈ fiveGridBin W R (b i), (a.totient : ℝ)⁻¹
        ≤ ∏ _i : Fin 5, ((100001 / 100000 : ℝ) * (L / 10000)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun i _ ↦
            (sum_fiveGridBin_inv_totient_bounds hR_cut
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
                (mem_discreteSimplex_iff.mp hb)) hKW hL_large).2
      _ = ((100001 / 100000 : ℝ) * (L / 10000)) ^ 5 := by simp

private lemma unsq_N_lower {W R : ℕ} {K_W : ℝ} (hR_cut : 2 ≤ fiveGridCut R 1)
    (hKW : ∀ x : ℝ, 1 ≤ x →
      |sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K_W)
    (hL_large : 200000 * K_W ≤ ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / 10000) :
    let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
    let J_norm := ∑ b' ∈ discreteSimplex 4 9994,
      (maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3)) ^ 2
    ((99999 / 100000 : ℝ) * (L / 10000)) ^ 6 * J_norm ≤
      ∑ u' ∈ Fintype.piFinset (fun _ : Fin 4 ↦ sqfreeCoprimeFinset W R),
        (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
          (∑ r₀ ∈ sqfreeCoprimeFinset W R,
            maynardFiveUnsqTuple W R (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2 := by
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  set Ω₄ := Fintype.piFinset (fun _ : Fin 4 ↦ sqfreeCoprimeFinset W R)
  have hnot_lt : ¬ (R : ℝ) ^ ((1 : ℝ) / 10000) < 2 := not_grid_rpow_lt_of_cut hR_cut
  have hL_nn : 0 ≤ (99999 / 100000 : ℝ) * (L / 10000) := by
    have hR2 : 2 ≤ R := two_le_of_grid_rpow hnot_lt
    have : 0 ≤ Real.log (R : ℝ) := (Real.log_pos (by exact_mod_cast hR2)).le
    dsimp [L]; positivity
  let box4 (b' : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) :=
    Fintype.piFinset (fun i ↦ fiveGridBin W R (b' i))
  obtain ⟨hdisj_box, hbox_sub⟩ := pairwiseDisjoint_piFinset_fiveGridBin 4 W R hR_cut
  have hinner_ge : ∀ b' ∈ discreteSimplex 4 9994, ∀ u' ∈ box4 b',
      ((99999 / 100000 : ℝ) * (L / 10000)) * (maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3)) ≤
        ∑ r₀ ∈ sqfreeCoprimeFinset W R,
          maynardFiveUnsqTuple W R (Fin.snoc u' r₀) / (r₀.totient : ℝ) := by
    intro b' hb' u' hu'
    have hb'_M : (∑ i : Fin 4, b' i) ≤ 9994 := mem_discreteSimplex_iff.mp hb'
    have hu'_i : ∀ i : Fin 4,
        u' i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u' i ∧ maynardFiveBinIdx R (u' i) = b' i :=
      fun i ↦ (mem_fiveGridBin_iff hR_cut
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hb'_M)).mp
        (Fintype.mem_piFinset.mp hu' i)
    set I_last := Finset.Iic (9994 - ∑ i : Fin 4, b' i)
    have hdisj_r : (I_last : Set ℕ).PairwiseDisjoint (fiveGridBin W R) :=
      fun a₁ ha₁ a₂ ha₂ hne ↦ disjoint_fiveGridBin hR_cut
        ((Finset.mem_Iic.mp ha₁).trans (Nat.sub_le _ _))
        ((Finset.mem_Iic.mp ha₂).trans (Nat.sub_le _ _)) hne
    have hr_sub : I_last.biUnion (fiveGridBin W R) ⊆ sqfreeCoprimeFinset W R :=
      Finset.biUnion_subset.mpr fun b4 hb4 r₀ hr₀ ↦
        ((mem_fiveGridBin_iff hR_cut ((Finset.mem_Iic.mp hb4).trans (Nat.sub_le _ _))).mp hr₀).1
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hr_sub
      (f := fun r₀ ↦ maynardFiveUnsqTuple W R (Fin.snoc u' r₀) / (r₀.totient : ℝ))
      (fun r₀ _ _ ↦ div_nonneg (maynardFiveUnsqTuple_bounds W R _).1 (Nat.cast_nonneg _))
    rw [Finset.sum_biUnion hdisj_r] at hsum_ge
    have hterm_b4 : ∀ b4 ∈ I_last,
        ((99999 / 100000 : ℝ) * (L / 10000)) * maynardFivePoly (Fin.snoc b' b4) ≤
          ∑ r₀ ∈ fiveGridBin W R b4,
            maynardFiveUnsqTuple W R (Fin.snoc u' r₀) / (r₀.totient : ℝ) := fun b4 hb4 ↦ by
      have hb4_9994 : b4 ≤ 9994 := (Finset.mem_Iic.mp hb4).trans (Nat.sub_le _ _)
      have hsum_snoc : (∑ i : Fin 5, Fin.snoc (α := fun _ ↦ ℕ) b' b4 i) ≤ 9994 := by
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have := Finset.mem_Iic.mp hb4; omega
      have hr_val : ∀ r₀ ∈ fiveGridBin W R b4,
          maynardFiveUnsqTuple W R (Fin.snoc u' r₀) / (r₀.totient : ℝ) =
            maynardFivePoly (Fin.snoc b' b4) * (r₀.totient : ℝ)⁻¹ := fun r₀ hr₀ ↦ by
        have hr₀_p := (mem_fiveGridBin_iff hR_cut hb4_9994).mp hr₀
        have hall : ∀ i : Fin 5, Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i ∈ sqfreeCoprimeFinset W R ∧
            2 ≤ Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i := by
          rw [Fin.forall_fin_succ']; simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨fun i ↦ ⟨(hu'_i i).1, (hu'_i i).2.1⟩, hr₀_p.1, hr₀_p.2.1⟩
        have hidx_eq :
            (fun i : Fin 5 ↦ maynardFiveBinIdx R (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i)) =
              Fin.snoc (α := fun _ ↦ ℕ) b' b4 := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp only [Fin.snoc_last, hr₀_p.2.2]
          · simp only [Fin.snoc_castSucc, (hu'_i j).2.2]
        have hunsq : maynardFiveUnsqTuple W R (Fin.snoc u' r₀) =
            maynardFivePoly (Fin.snoc b' b4) := by
          unfold maynardFiveUnsqTuple
          have hcond : (∀ i, Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i ∈ sqfreeCoprimeFinset W R ∧
              2 ≤ Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i) ∧
              (∑ i : Fin 5, maynardFiveBinIdx R (Fin.snoc (α := fun _ ↦ ℕ) u' r₀ i)) ≤ 9994 :=
            ⟨hall, by simpa [hidx_eq] using hsum_snoc⟩
          rw [ite_eq_right hnot_lt, ite_eq_left hcond, hidx_eq]
        rw [hunsq, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hr_val, ← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (sum_fiveGridBin_inv_totient_bounds hR_cut hb4_9994 hKW hL_large).1
        (maynardFivePoly_bounds hsum_snoc).1
    rw [maynardFivePolyG4_div_eq, Finset.mul_sum]
    exact (Finset.sum_le_sum hterm_b4).trans hsum_ge
  dsimp only
  have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg hbox_sub
    (f := fun u' ↦ (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
      (∑ r₀ ∈ sqfreeCoprimeFinset W R,
        maynardFiveUnsqTuple W R (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2)
    (fun _ _ _ ↦ mul_nonneg (div_nonneg zero_le_one
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (sq_nonneg _))
  rw [Finset.sum_biUnion hdisj_box] at hsub_sum
  refine le_trans ?_ hsub_sum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b' hb' ↦ ?_
  have hG4_nn : 0 ≤ maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3) := by
    rw [maynardFivePolyG4_div_eq]
    refine Finset.sum_nonneg fun b4 hb4 ↦ ?_
    have hsum_snoc : (∑ i : Fin 5, Fin.snoc (α := fun _ ↦ ℕ) b' b4 i) ≤ 9994 := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have := mem_discreteSimplex_iff.mp hb'; have := Finset.mem_Iic.mp hb4; omega
    exact (maynardFivePoly_bounds hsum_snoc).1
  have hbox_ge : (((99999 / 100000 : ℝ) * (L / 10000)) ^ 4) *
      (((99999 / 100000 : ℝ) * (L / 10000)) *
        (maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3))) ^ 2 ≤
      ∑ u' ∈ box4 b', (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
        (∑ r₀ ∈ sqfreeCoprimeFinset W R,
          maynardFiveUnsqTuple W R (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2 := by
    have hpt_u' : ∀ u' ∈ box4 b',
        (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
          (((99999 / 100000 : ℝ) * (L / 10000)) *
            (maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3))) ^ 2 ≤
        (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
          (∑ r₀ ∈ sqfreeCoprimeFinset W R,
            maynardFiveUnsqTuple W R (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2 :=
      fun u' hu' ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hL_nn hG4_nn) (hinner_ge b' hb' u' hu') 2)
        (div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    refine le_trans ?_ (Finset.sum_le_sum hpt_u')
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hinv : ∀ u' : Fin 4 → ℕ, (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) =
        ∏ i : Fin 4, ((u' i).totient : ℝ)⁻¹ := fun _ ↦ by
      rw [one_div, ← Finset.prod_inv_distrib]
    have hbin_sub4 : ∀ i : Fin 4, fiveGridBin W R (b' i) ⊆ sqfreeCoprimeFinset W R := fun i a ha ↦
      ((mem_fiveGridBin_iff hR_cut
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (mem_discreteSimplex_iff.mp hb'))).mp ha).1
    simp_rw [hinv]
    rw [sum_piFinset_prod (fun i ↦ fiveGridBin W R (b' i)) hbin_sub4 (fun a ↦ (a.totient : ℝ)⁻¹)]
    calc ((99999 / 100000 : ℝ) * (L / 10000)) ^ 4
        = ∏ _i : Fin 4, ((99999 / 100000 : ℝ) * (L / 10000)) := by simp
      _ ≤ ∏ i : Fin 4, ∑ a ∈ fiveGridBin W R (b' i), (a.totient : ℝ)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hL_nn) fun i _ ↦
            (sum_fiveGridBin_inv_totient_bounds hR_cut
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
                (mem_discreteSimplex_iff.mp hb')) hKW hL_large).1
  calc ((99999 / 100000 : ℝ) * (L / 10000)) ^ 6 *
        (maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3)) ^ 2
      = (((99999 / 100000 : ℝ) * (L / 10000)) ^ 4) *
          (((99999 / 100000 : ℝ) * (L / 10000)) *
            (maynardFivePolyG4 b' / (250 * (9994 : ℝ) ^ 3))) ^ 2 := by ring
    _ ≤ _ := hbox_ge

/-- **Quantitative Diagonal Variational Bound for `Nat.maynardFiveGridTuple`**: there exist
constants $c_D, c_N > 0$ and $B_{\min} \ge 9$ with $\frac{20003}{10000}\, c_D \le 5\, c_N$ such
that for every $W$-tricked modulus $W \ge 2$ divisible by all primes $p \le B_0$ ($B_0 \ge
B_{\min}$) and all sufficiently large $R$, the five-tuple diagonal Selberg forms satisfy
$(c_D / 64)\, S_W(R)^5 \le D \le c_D L^5$ and $c_N L^6 \le N_{\mathrm{diag}}$. -/
theorem exists_maynardFiveGridTuple_concentration :
    ∃ c_D c_N B_min : ℝ, 0 < c_D ∧ 0 < c_N ∧ 9 ≤ B_min ∧ (20003 / 10000 : ℝ) * c_D ≤ 5 * c_N ∧
      ∀ {B₀ W : ℕ}, B_min ≤ (B₀ : ℝ) → 2 ≤ W →
        (∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) →
        ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ {R : ℕ}, R₀ ≤ R →
          let y := maynardFiveGridTuple W R
          let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
          let D := ∑ u ∈ Fintype.piFinset (fun _ : Fin 5 ↦ sqfreeCoprimeFinset W R),
            (y u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ)
          let N_diag := ∑ u' ∈ Fintype.piFinset (fun _ : Fin 4 ↦ sqfreeCoprimeFinset W R),
            (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
              (∑ r₀ ∈ sqfreeCoprimeFinset W R, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2
          (c_D / 64) * (sqfreeTotientSum W (R : ℝ)) ^ 5 ≤ D ∧
          D ≤ c_D * L ^ 5 ∧
          c_N * L ^ 6 ≤ N_diag := by
  obtain ⟨c_D, c_N, c_N_main, hcD_pos, hcN_pos, hcN_main_pos, hratio_final, hcN_eq,
    hcD_ident, hcN_ident⟩ := exists_maynard_five_constants
  let B_min : ℝ := max 9 (max (12800 / c_D + 2) (640000000 / c_N_main + 2))
  have hBmin9 : 9 ≤ B_min := le_max_left 9 _
  refine ⟨c_D, c_N, B_min, hcD_pos, hcN_pos, hBmin9, hratio_final,
    fun {B₀ W} hB₀ hW hW_primes ↦ ?_⟩
  obtain ⟨K_W, _hKW_pos, hKW⟩ := exists_abs_sqfreeTotientSum_sub_log_le (by omega : 1 ≤ W)
  have htotW_pos : 0 < (W.totient : ℝ) / (W : ℝ) :=
    _root_.div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))) (by positivity)
  let log_req : ℝ := max (10000 * Real.log 2)
    ((2000000000 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ)))
  let R₀ : ℕ := max 2 (⌈Real.exp log_req⌉₊ + 1)
  refine ⟨R₀, le_max_left 2 _, fun {R} hR ↦ ?_⟩
  have hR2 : 2 ≤ R := (le_max_left 2 _).trans hR
  have hexp_lt : Real.exp log_req < (R : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr
      ((Nat.lt_succ_self _).trans_le ((le_max_right 2 _).trans hR)))
  have hlog_ge : log_req ≤ Real.log (R : ℝ) :=
    (Real.log_exp log_req ▸ Real.log_lt_log (Real.exp_pos _) hexp_lt).le
  have hR_cut : 2 ≤ fiveGridCut R 1 := by
    have h1 : 10000 * Real.log 2 ≤ Real.log (R : ℝ) := (le_max_left _ _).trans hlog_ge
    unfold fiveGridCut
    rw [← Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos (by positivity) _),
      Real.log_rpow (by positivity)]
    linarith
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  have hL_ge_K : 2000000000 * K_W + 20 ≤ L := by
    have h2 : (2000000000 * K_W + 20) / ((W.totient : ℝ) / (W : ℝ)) ≤ Real.log (R : ℝ) :=
      (le_max_right _ _).trans hlog_ge
    dsimp [L]; rw [div_le_iff₀ htotW_pos] at h2; linarith
  have hL_large : 200000 * K_W ≤ L / 10000 := by linarith
  have hL_pos : 0 < L := by linarith
  have hSW_le_2L : sqfreeTotientSum W (R : ℝ) ≤ 2 * L := by
    have hb := (abs_le.mp (hKW (R : ℝ) (by exact_mod_cast (by omega : 1 ≤ R)))).2
    linarith
  have hSW_nn : 0 ≤ sqfreeTotientSum W (R : ℝ) := sqfreeTotientSum_nonneg W (R : ℝ)
  obtain ⟨hDu_lo, hDu_hi⟩ := unsq_D_bounds hR_cut hKW hL_large
  have hNu_lo := unsq_N_lower hR_cut hKW hL_large
  obtain ⟨hcD_L, hDu_half⟩ := hcD_ident L hL_pos.le
  have hcN_L := hcN_ident L
  set Ω₅ := Fintype.piFinset (fun _ : Fin 5 ↦ sqfreeCoprimeFinset W R)
  set Ω₄ := Fintype.piFinset (fun _ : Fin 4 ↦ sqfreeCoprimeFinset W R)
  set y := maynardFiveGridTuple W R; set y_u := maynardFiveUnsqTuple W R
  have hy_le_yu : ∀ u, 0 ≤ y u ∧ y u ≤ y_u u ∧ y_u u ≤ 1 := fun u ↦
    ⟨maynardFiveGridTuple_nonneg W R u, (maynardFiveUnsqTuple_bounds W R u).2.2,
      (maynardFiveUnsqTuple_bounds W R u).2.1⟩
  have hdiff_eq_zero : ∀ u, Squarefree (∏ i, u i) → y_u u - y u = 0 := fun u hsq ↦ by
    unfold y y_u maynardFiveGridTuple maynardFiveUnsqTuple
    by_cases h1 : (R : ℝ) ^ ((1 : ℝ) / 10000) < 2
    · rw [ite_eq_left h1, ite_eq_left h1, sub_self]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (∀ i, u i ∈ sqfreeCoprimeFinset W R ∧ 2 ≤ u i) ∧
          (∑ i : Fin 5, maynardFiveBinIdx R (u i)) ≤ 9994
      · rw [ite_eq_left h2, ite_eq_left ⟨hsq, h2⟩, sub_self]
      · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2), sub_self]
  have hB₀9 : (9 : ℝ) ≤ (B₀ : ℝ) := hBmin9.trans hB₀
  have hB₀3 : 3 ≤ B₀ := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (B₀ : ℝ))
  have hB₀_sub_pos : 0 < (B₀ : ℝ) - 1 := by linarith
  have hnsq_sum := sum_not_squarefree_prod_inv_totient_le (R := R) hB₀3 hW_primes
  have hdiff_L1 : (∑ u ∈ Ω₅, (y_u u - y u) / ∏ i : Fin 5, ((u i).totient : ℝ)) ≤
      (50 / ((B₀ : ℝ) - 1)) * (sqfreeTotientSum W (R : ℝ)) ^ 5 := by
    refine (Finset.sum_le_sum (g := fun u ↦ if ¬ Squarefree (∏ i : Fin 5, u i) then
        (∏ i : Fin 5, ((u i).totient : ℝ))⁻¹ else 0) fun u _ ↦ ?_).trans
      (by rw [← Finset.sum_filter]; exact hnsq_sum)
    by_cases hsq : Squarefree (∏ i : Fin 5, u i)
    · simp [hsq, hdiff_eq_zero u hsq]
    · simp only [hsq, not_false_eq_true, ↓reduceIte, div_eq_mul_inv]
      have hle1 : y_u u - y u ≤ 1 := by linarith [(hy_le_yu u).1, (hy_le_yu u).2.2]
      exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
  have hD_hi : (∑ u ∈ Ω₅, (y u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ)) ≤ c_D * L ^ 5 := by
    have hle_unsq : (∑ u ∈ Ω₅, (y u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ)) ≤
        ∑ u ∈ Ω₅, (y_u u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hy_le_yu u).1 (hy_le_yu u).2.1 2) (by positivity)
    exact hle_unsq.trans (hDu_hi.trans_eq hcD_L)
  have hD_lo : (c_D / 64) * (sqfreeTotientSum W (R : ℝ)) ^ 5 ≤
      ∑ u ∈ Ω₅, (y u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ) := by
    have hsq_diff : (∑ u ∈ Ω₅, ((y_u u) ^ 2 - (y u) ^ 2) / ∏ i : Fin 5, ((u i).totient : ℝ)) ≤
        (100 / ((B₀ : ℝ) - 1)) * (sqfreeTotientSum W (R : ℝ)) ^ 5 := by
      have hpt : ∀ u ∈ Ω₅, ((y_u u) ^ 2 - (y u) ^ 2) / ∏ i : Fin 5, ((u i).totient : ℝ) ≤
          2 * ((y_u u - y u) / ∏ i : Fin 5, ((u i).totient : ℝ)) := fun u _ ↦ by
        have hsum2 : y_u u + y u ≤ 2 := by linarith [(hy_le_yu u).2.1, (hy_le_yu u).2.2]
        have hdiff_nn : 0 ≤ y_u u - y u := sub_nonneg.mpr (hy_le_yu u).2.1
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      exact (Finset.sum_le_sum hpt).trans (by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hdiff_L1 zero_le_two).trans_eq (by ring))
    have hB_D : 12800 / c_D + 2 ≤ (B₀ : ℝ) :=
      ((le_max_left _ _).trans (le_max_right 9 _)).trans hB₀
    have herr_D : (100 / ((B₀ : ℝ) - 1)) * (2 * L) ^ 5 ≤ (c_D / 4) * L ^ 5 := by
      have h1 : 3200 / ((B₀ : ℝ) - 1) ≤ c_D / 4 := by
        rw [div_le_iff₀ hB₀_sub_pos]
        have := (div_le_iff₀ hcD_pos).mp (by linarith : 12800 / c_D ≤ (B₀ : ℝ) - 2)
        linarith
      calc (100 / ((B₀ : ℝ) - 1)) * (2 * L) ^ 5
          = (3200 / ((B₀ : ℝ) - 1)) * L ^ 5 := by ring
        _ ≤ (c_D / 4) * L ^ 5 := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hSW5 : (c_D / 64) * (sqfreeTotientSum W (R : ℝ)) ^ 5 ≤ (c_D / 2) * L ^ 5 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSW_nn hSW_le_2L 5) (by positivity)).trans_eq
        (by ring)
    have hsplit_D : (∑ u ∈ Ω₅, (y_u u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ)) -
        (∑ u ∈ Ω₅, (y u) ^ 2 / ∏ i : Fin 5, ((u i).totient : ℝ)) =
        ∑ u ∈ Ω₅, ((y_u u) ^ 2 - (y u) ^ 2) / ∏ i : Fin 5, ((u i).totient : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (sub_div _ _ _).symm
    have hsq_L : (100 / ((B₀ : ℝ) - 1)) * (sqfreeTotientSum W (R : ℝ)) ^ 5 ≤
        (100 / ((B₀ : ℝ) - 1)) * (2 * L) ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSW_nn hSW_le_2L 5)
        (div_nonneg (by norm_num) hB₀_sub_pos.le)
    linarith
  have hN_lo : c_N * L ^ 6 ≤
      ∑ u' ∈ Ω₄, (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
        (∑ r₀ ∈ sqfreeCoprimeFinset W R, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2 := by
    let X_fn (u' : Fin 4 → ℕ) : ℝ :=
      ∑ r₀ ∈ sqfreeCoprimeFinset W R, y_u (Fin.snoc u' r₀) / (r₀.totient : ℝ)
    let E_fn (u' : Fin 4 → ℕ) : ℝ :=
      ∑ r₀ ∈ sqfreeCoprimeFinset W R,
        (y_u (Fin.snoc u' r₀) - y (Fin.snoc u' r₀)) / (r₀.totient : ℝ)
    have hpt_N : ∀ u' ∈ Ω₄,
        (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) * (X_fn u') ^ 2 -
          2 * sqfreeTotientSum W (R : ℝ) *
            ((1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) * E_fn u') ≤
        (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) *
          (∑ r₀ ∈ sqfreeCoprimeFinset W R, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) ^ 2 :=
      fun u' _ ↦ by
        have hsub_r : (∑ r₀ ∈ sqfreeCoprimeFinset W R, y (Fin.snoc u' r₀) / (r₀.totient : ℝ)) =
            X_fn u' - E_fn u' := by
          dsimp [X_fn, E_fn]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun r₀ _ ↦ by ring
        have hX_le : X_fn u' ≤ sqfreeTotientSum W (R : ℝ) := by
          dsimp [X_fn]; rw [sqfreeTotientSum_def, Nat.floor_natCast]
          refine Finset.sum_le_sum fun r₀ _ ↦ ?_
          rw [div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_right (hy_le_yu _).2.2 (by positivity)).trans_eq (one_mul _)
        have hE_nn : 0 ≤ E_fn u' := Finset.sum_nonneg fun r₀ _ ↦
          div_nonneg (sub_nonneg.mpr (hy_le_yu _).2.1) (Nat.cast_nonneg _)
        have hsq_ge : (X_fn u') ^ 2 - 2 * sqfreeTotientSum W (R : ℝ) * E_fn u' ≤
            (X_fn u' - E_fn u') ^ 2 := by nlinarith [sq_nonneg (E_fn u')]
        rw [hsub_r]
        have hinv_nn : 0 ≤ 1 / ∏ i : Fin 4, ((u' i).totient : ℝ) :=
          div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        linarith [mul_le_mul_of_nonneg_left hsq_ge hinv_nn]
    have hsum_E : (∑ u' ∈ Ω₄, (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) * E_fn u') =
        ∑ u ∈ Ω₅, (y_u u - y u) / ∏ i : Fin 5, ((u i).totient : ℝ) := by
      dsimp [E_fn]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun p : (Fin 4 → ℕ) × ℕ ↦ Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2)
        (fun u : Fin 5 → ℕ ↦ (Fin.init u, u (Fin.last 4))) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨u', r₀⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hu', hr₀⟩
        refine Fintype.mem_piFinset.mpr ?_; rw [Fin.forall_fin_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨fun i ↦ Fintype.mem_piFinset.mp hu' i, hr₀⟩
      · intro u hu
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Fintype.mem_piFinset.mp hu i.castSucc, Fintype.mem_piFinset.mp hu (Fin.last 4)⟩
      · rintro ⟨u', r₀⟩ _; dsimp only
        rw [Fin.init_snoc (α := fun _ ↦ ℕ) r₀ u', Fin.snoc_last (α := fun _ ↦ ℕ) r₀ u']
      · intro u _; exact Fin.snoc_init_self u
      · rintro ⟨u', r₀⟩ _
        rw [Fin.prod_univ_castSucc (n := 4)]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
    have herr_N : 2 * sqfreeTotientSum W (R : ℝ) *
        (∑ u' ∈ Ω₄, (1 / ∏ i : Fin 4, ((u' i).totient : ℝ)) * E_fn u') ≤
        (c_N_main / 100000) * L ^ 6 := by
      rw [hsum_E]
      have h50_nn : 0 ≤ 50 / ((B₀ : ℝ) - 1) := div_nonneg (by norm_num) hB₀_sub_pos.le
      have h1 : 2 * sqfreeTotientSum W (R : ℝ) *
          (∑ u ∈ Ω₅, (y_u u - y u) / ∏ i : Fin 5, ((u i).totient : ℝ)) ≤
          (6400 / ((B₀ : ℝ) - 1)) * L ^ 6 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hSW_le_2L (by norm_num))
          (hdiff_L1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSW_nn hSW_le_2L 5) h50_nn))
          (Finset.sum_nonneg fun _ _ ↦
            div_nonneg (sub_nonneg.mpr (hy_le_yu _).2.1) (by positivity))
          (by positivity)).trans_eq (by ring)
      have hB_N : 640000000 / c_N_main + 2 ≤ (B₀ : ℝ) :=
        ((le_max_right _ _).trans (le_max_right 9 _)).trans hB₀
      have h2 : 6400 / ((B₀ : ℝ) - 1) ≤ c_N_main / 100000 := by
        rw [div_le_iff₀ hB₀_sub_pos]
        have := (div_le_iff₀ hcN_main_pos).mp (by linarith : 640000000 / c_N_main ≤ (B₀ : ℝ) - 2)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hsum_pt := Finset.sum_le_sum hpt_N
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
    have hcN_sub : c_N * L ^ 6 = c_N_main * L ^ 6 - (c_N_main / 100000) * L ^ 6 := by
      rw [hcN_eq]; ring
    linarith [hNu_lo, hcN_L]
  exact ⟨hD_lo, hD_hi, hN_lo⟩
end Nat
