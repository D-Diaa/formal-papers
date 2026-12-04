module

public import PaperLib.Combinatorics.Enumerative.AssociatedStirling

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Column-Ratio Inequalities and Monotonicity Bounds for Unsigned Stirling Numbers

This module establishes predecessor recurrences, unconditional diagonal and column monotonicity,
subdiagonal closed forms, quadratic column-ratio inequalities, and the sharp transposition-splitting
column-ratio inequality for unsigned Stirling numbers of the first kind `Nat.stirlingFirst`.

The sharp bound $(n - k) \genfrac{[}{]}{0pt}{}{n}{k} \le k (n - 1) \genfrac{[}{]}{0pt}{}{n}{k + 1}$
is proved combinatorially on `Equiv.Perm (Fin n)` by double-counting triples $(\sigma, x, y)$ with
`TauCeti.orbitCount σ = k`, $x \ne y$, and `σ.SameCycle x y`: Cauchy--Schwarz across the $k$ cycle
orbits bounds the count from below, while right-multiplication by `Equiv.swap x y` splits the cycle
of $x$ and $y$ (`TauCeti.orbitCount_mul_swap_of_sameCycle`) to inject into permutations with
$k + 1$ orbits.

## Main declarations

- `PaperLib.Nat.stirlingFirst_eq_pred_add`, `PaperLib.Nat.stirlingFirst_le_succ_succ`,
  `PaperLib.Nat.stirlingFirst_pred_pred_le`, `PaperLib.Nat.stirlingFirst_mono_left`,
  `PaperLib.Nat.stirlingFirst_pred_le`, `PaperLib.Nat.stirlingFirst_succ_self_eq_mul_div_two`,
  `PaperLib.Nat.stirlingFirst_succ_self_cast`: predecessor recurrence, diagonal and left-argument
  monotonicity, and subdiagonal closed forms (re-exporting `Nat.stirlingFirst_pos`,
  `Nat.stirlingFirst_pos_iff`, and `Nat.stirlingFirst_one_right_of_pos` from
  `PaperLib.Combinatorics.Enumerative.AssociatedStirling`).
- `PaperLib.Nat.stirlingFirst_le_sq_mul_stirlingFirst_succ`,
  `PaperLib.Nat.one_div_sq_mul_stirlingFirst_le`,
  `PaperLib.Nat.mul_stirlingFirst_lt_sq_mul_stirlingFirst`,
  `PaperLib.Nat.div_sq_mul_stirlingFirst_lt`: quadratic column-ratio and shifted diagonal-to-column
  bounds in `ℕ` and over ordered semifields.
- `PaperLib.Nat.sub_mul_stirlingFirst_le_mul_pred_stirlingFirst_succ`,
  `PaperLib.Nat.sub_two_mul_stirlingFirst_sub_two_le`: sharp transposition-splitting column-ratio
  inequality and its shifted recurrence consequence.

## References

- R. Arratia, A. D. Barbour, and S. Tavaré, *Logarithmic Combinatorial Structures: A Probabilistic
  Approach*, EMS Monographs in Mathematics, EMS Press, 2003 (DOI: `10.4171/000`).
- L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company, 1974
  (DOI: `10.1007/978-94-010-2196-8`).
- L. H. Harper, *Stirling Behavior is Asymptotically Normal*, The Annals of Mathematical Statistics,
  1967 (DOI: `10.1214/aoms/1177698956`).
- C. Y. Ku and K. B. Wong, *An Erdős-Ko-Rado Theorem for Permutations with Fixed Number of Cycles*,
  The Electronic Journal of Combinatorics, 2014 (DOI: `10.37236/4071`).
- E. H. Lieb, *Concavity properties and a generating function for stirling numbers*, Journal of
  Combinatorial Theory, 1968 (DOI: `10.1016/s0021-9800(68)80057-2`).
-/

public section

open scoped Finset

namespace PaperLib.Nat

open _root_.Nat

/-! ### Predecessor recurrence, monotonicity, and subdiagonal closed forms -/

/-- Predecessor form of the triangular recurrence for unsigned Stirling numbers of the first kind:
for $1 \le n$ and $1 \le k$,
$\genfrac{[}{]}{0pt}{}{n}{k} = \genfrac{[}{]}{0pt}{}{n - 1}{k - 1} +
(n - 1) \genfrac{[}{]}{0pt}{}{n - 1}{k}$. -/
theorem stirlingFirst_eq_pred_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n.stirlingFirst k =
      (n - 1).stirlingFirst (k - 1) + (n - 1) * (n - 1).stirlingFirst k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel, add_comm] using stirlingFirst_succ_succ m j

/-- Diagonal monotonicity step $\genfrac{[}{]}{0pt}{}{n}{k} \le
\genfrac{[}{]}{0pt}{}{n + 1}{k + 1}$ for all $n, k \in \mathbb{N}$. -/
theorem stirlingFirst_le_succ_succ (n k : ℕ) :
    n.stirlingFirst k ≤ (n + 1).stirlingFirst (k + 1) := by
  rw [stirlingFirst_succ_succ]
  exact Nat.le_add_left _ _

/-- Predecessor diagonal monotonicity
$\genfrac{[}{]}{0pt}{}{n - 1}{k - 1} \le \genfrac{[}{]}{0pt}{}{n}{k}$ for $1 \le n$ and
$1 \le k$. -/
theorem stirlingFirst_pred_pred_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n - 1).stirlingFirst (k - 1) ≤ n.stirlingFirst k := by
  rw [stirlingFirst_eq_pred_add hn hk]
  exact Nat.le_add_right _ _

/-- For every fixed $k \ge 1$, the column sequence $n \mapsto \genfrac{[}{]}{0pt}{}{n}{k}$ is
monotone increasing on all of $\mathbb{N}$. -/
theorem stirlingFirst_mono_left {k : ℕ} (hk : 1 ≤ k) :
    Monotone (fun n ↦ stirlingFirst n k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [stirlingFirst_succ_succ]
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)).trans (Nat.le_add_right _ _)

/-- Predecessor column monotonicity
$\genfrac{[}{]}{0pt}{}{n - 1}{k} \le \genfrac{[}{]}{0pt}{}{n}{k}$ for all $n \in \mathbb{N}$ and
$1 \le k$. -/
theorem stirlingFirst_pred_le {n k : ℕ} (hk : 1 ≤ k) :
    (n - 1).stirlingFirst k ≤ n.stirlingFirst k :=
  stirlingFirst_mono_left hk (Nat.sub_le n 1)

/-- Explicit arithmetic formula $\genfrac{[}{]}{0pt}{}{k + 1}{k} = (k + 1) k / 2$ on the first
subdiagonal for all $k \in \mathbb{N}$. -/
theorem stirlingFirst_succ_self_eq_mul_div_two (k : ℕ) :
    (k + 1).stirlingFirst k = (k + 1) * k / 2 := by
  rw [stirlingFirst_succ_self_left, Nat.choose_two_right, Nat.add_sub_cancel]

/-- Over any characteristic-zero semifield $K$, the first subdiagonal unsigned Stirling number
casts to $((k + 1) k) / 2$. -/
theorem stirlingFirst_succ_self_cast {K : Type*} [Semifield K] [CharZero K] (k : ℕ) :
    ((k + 1).stirlingFirst k : K) = ((k + 1 : K) * k) / 2 := by
  have heven : 2 ∣ (k + 1) * k := by
    rw [mul_comm]
    exact even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
  have hmul : (k + 1).stirlingFirst k * 2 = (k + 1) * k := by
    rw [stirlingFirst_succ_self_eq_mul_div_two]
    exact Nat.div_mul_cancel heven
  rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0)]
  exact_mod_cast hmul

/-! ### Quadratic column-ratio bounds -/

/-- Quadratic column-ratio bound
$\genfrac{[}{]}{0pt}{}{n}{k} \le k^2 \genfrac{[}{]}{0pt}{}{n}{k + 1}$ for all $1 \le k$ and
$k + 1 \le n$. -/
theorem stirlingFirst_le_sq_mul_stirlingFirst_succ {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    n.stirlingFirst k ≤ k ^ 2 * n.stirlingFirst (k + 1) := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hn) with rfl | hlt
    · rw [stirlingFirst_succ_self_eq_mul_div_two, stirlingFirst_self, mul_one]
      exact Nat.div_le_of_le_mul (by nlinarith)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [stirlingFirst_succ_succ, stirlingFirst_succ_succ, mul_add]
      have h1 : m * m.stirlingFirst (j + 1) ≤
          (j + 1) ^ 2 * (m * m.stirlingFirst (j + 2)) := by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left m (ih (Nat.succ_pos j) hlt)
      have h2 : m.stirlingFirst j ≤ (j + 1) ^ 2 * m.stirlingFirst (j + 1) := by
        cases j with
        | zero =>
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
          simp
        | succ r =>
          exact (ih (Nat.succ_pos r) (by omega)).trans
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
      exact Nat.add_le_add h1 h2

/-- Over any strictly ordered semifield $K$,
$\frac{1}{k^2} \genfrac{[}{]}{0pt}{}{n}{k} \le \genfrac{[}{]}{0pt}{}{n}{k + 1}$ for all $1 \le k$
and $k + 1 \le n$. -/
theorem one_div_sq_mul_stirlingFirst_le {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    (1 / (k : K) ^ 2) * (n.stirlingFirst k : K) ≤ (n.stirlingFirst (k + 1) : K) := by
  have hkpos : (0 : K) < (k : K) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  rw [one_div_mul_eq_div, div_le_iff₀' hkpos]
  exact_mod_cast stirlingFirst_le_sq_mul_stirlingFirst_succ hk hn

/-- Strict shifted diagonal-to-column bound
$n \genfrac{[}{]}{0pt}{}{n - 1}{k - 1} < k^2 \genfrac{[}{]}{0pt}{}{n}{k}$ for all $2 \le k$ and
$k + 1 \le n$. -/
theorem mul_stirlingFirst_lt_sq_mul_stirlingFirst {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    n * (n - 1).stirlingFirst (k - 1) < k ^ 2 * n.stirlingFirst k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  have hpos : 0 < m.stirlingFirst (j + 1) :=
    stirlingFirst_pos (Nat.succ_pos j) (by omega)
  have hquad : m.stirlingFirst (j + 1) ≤ (j + 1) ^ 2 * m.stirlingFirst (j + 2) :=
    stirlingFirst_le_sq_mul_stirlingFirst_succ (Nat.succ_pos j) (by omega)
  have hle : m * m.stirlingFirst (j + 1) ≤
      (j + 2) ^ 2 * (m * m.stirlingFirst (j + 2)) := by
    rw [mul_left_comm ((j + 2) ^ 2)]
    exact Nat.mul_le_mul_left m
      (hquad.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)))
  have hlt : m.stirlingFirst (j + 1) < (j + 2) ^ 2 * m.stirlingFirst (j + 1) := by
    have hk2 : 1 < (j + 2) ^ 2 := by nlinarith
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hk2 hpos
  rw [add_mul, one_mul, stirlingFirst_succ_succ, mul_add]
  exact Nat.add_lt_add_of_le_of_lt hle hlt

/-- Over any strictly ordered semifield $K$,
$\frac{n}{k^2} \genfrac{[}{]}{0pt}{}{n - 1}{k - 1} < \genfrac{[}{]}{0pt}{}{n}{k}$ for all
$2 \le k$ and $k + 1 \le n$. -/
theorem div_sq_mul_stirlingFirst_lt {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {n k : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    ((n : K) / (k : K) ^ 2) * ((n - 1).stirlingFirst (k - 1) : K) <
      (n.stirlingFirst k : K) := by
  have hkpos : (0 : K) < (k : K) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  rw [div_mul_eq_mul_div, div_lt_iff₀' hkpos]
  exact_mod_cast mul_stirlingFirst_lt_sq_mul_stirlingFirst hk hn

/-! ### Sharp transposition-splitting column-ratio inequality -/

private lemma mul_sub_orbitCount_le_mul_card_sameCycle_offDiag {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    n * (n - TauCeti.orbitCount σ) ≤
      TauCeti.orbitCount σ *
        #((Finset.univ : Finset (Fin n)).offDiag.filter fun p ↦ σ.SameCycle p.1 p.2) := by
  classical
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let _ : Fintype Q := Fintype.ofFinite Q
  set P : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n)).offDiag.filter fun p ↦ σ.SameCycle p.1 p.2
  let C : Q → Finset (Fin n) := fun q ↦
    Finset.univ.filter fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = q
  have hQcard : #(Finset.univ : Finset Q) = TauCeti.orbitCount σ := by
    rw [Finset.card_univ, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  have hsum_C : ∑ q ∈ (Finset.univ : Finset Q), #(C q) = n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset Q))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa only [Finset.card_univ, Fintype.card_fin] using h.symm
  have hP_sum : #P = ∑ q ∈ (Finset.univ : Finset Q), (#(C q) ^ 2 - #(C q)) := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin n × Fin n ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) p.1)
      (s := P) (t := (Finset.univ : Finset Q)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hfib : P.filter (fun p ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) p.1 = q) =
        (C q).offDiag := by
      ext ⟨x, y⟩
      simp only [P, C, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨hne, hsc⟩, hxq⟩ ↦ ⟨hxq, ?_, hne⟩, fun ⟨hxq, hyq, hne⟩ ↦ ⟨⟨hne, ?_⟩, hxq⟩⟩
      · exact (Quotient.sound hsc).symm.trans hxq
      · exact Quotient.exact (hxq.trans hyq.symm)
    rw [hfib, Finset.offDiag_card, sq]
  have hP_add : #P + n = ∑ q ∈ (Finset.univ : Finset Q), #(C q) ^ 2 := calc
    #P + n = (∑ q ∈ (Finset.univ : Finset Q), (#(C q) ^ 2 - #(C q))) +
        ∑ q ∈ (Finset.univ : Finset Q), #(C q) := congrArg₂ (· + ·) hP_sum hsum_C.symm
    _ = ∑ q ∈ (Finset.univ : Finset Q), (#(C q) ^ 2 - #(C q) + #(C q)) :=
        Finset.sum_add_distrib.symm
    _ = ∑ q ∈ (Finset.univ : Finset Q), #(C q) ^ 2 :=
        Finset.sum_congr rfl fun q _ ↦ Nat.sub_add_cancel (sq #(C q) ▸ Nat.le_mul_self #(C q))
  have hcs : n ^ 2 ≤ TauCeti.orbitCount σ * (#P + n) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Q)) (f := fun q ↦ #(C q))
    rwa [hsum_C, hQcard, ← hP_add] at h
  rcases le_or_gt (TauCeti.orbitCount σ) n with hle | hgt
  · have hid : n * (n - TauCeti.orbitCount σ) + TauCeti.orbitCount σ * n = n ^ 2 := by
      calc
        n * (n - TauCeti.orbitCount σ) + TauCeti.orbitCount σ * n
            = n * ((n - TauCeti.orbitCount σ) + TauCeti.orbitCount σ) := by ring
        _ = n * n := by rw [Nat.sub_add_cancel hle]
        _ = n ^ 2 := (sq n).symm
    have hcs' : n * (n - TauCeti.orbitCount σ) + TauCeti.orbitCount σ * n ≤
        TauCeti.orbitCount σ * #P + TauCeti.orbitCount σ * n := by
      rw [hid, ← mul_add]
      exact hcs
    exact Nat.le_of_add_le_add_right hcs'
  · rw [Nat.sub_eq_zero_of_le hgt.le, mul_zero]
    exact Nat.zero_le _

/-- Sharp transposition-splitting column-ratio inequality: for all $n, k \in \mathbb{N}$,
$(n - k) \genfrac{[}{]}{0pt}{}{n}{k} \le k (n - 1) \genfrac{[}{]}{0pt}{}{n}{k + 1}$. -/
theorem sub_mul_stirlingFirst_le_mul_pred_stirlingFirst_succ (n k : ℕ) :
    (n - k) * n.stirlingFirst k ≤ k * (n - 1) * n.stirlingFirst (k + 1) := by
  rcases le_or_gt n k with hnk | hkn
  · rw [Nat.sub_eq_zero_of_le hnk, zero_mul]
    exact Nat.zero_le _
  rcases eq_or_ne k 0 with rfl | _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    simp
  classical
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ TauCeti.orbitCount σ = k
  let S' : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ ↦ TauCeti.orbitCount σ = k + 1
  let P : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) := fun σ ↦
    (Finset.univ : Finset (Fin n)).offDiag.filter fun p ↦ σ.SameCycle p.1 p.2
  have hScard : #S = n.stirlingFirst k := by
    simpa only [S, Fintype.card_fin] using
      (Equiv.Perm.card_filter_orbitCount_eq (α := Fin n) k)
  have hS'card : #S' = n.stirlingFirst (k + 1) := by
    simpa only [S', Fintype.card_fin] using
      (Equiv.Perm.card_filter_orbitCount_eq (α := Fin n) (k + 1))
  have hupper : #(S.sigma P) ≤ #(S' ×ˢ (Finset.univ : Finset (Fin n)).offDiag) := by
    refine Finset.card_le_card_of_injOn (fun t ↦ (t.1 * Equiv.swap t.2.1 t.2.2, t.2))
      (fun t ht ↦ ?_) (fun t₁ _ t₂ _ hEq ↦ ?_)
    · obtain ⟨htS, htP⟩ := Finset.mem_sigma.mp ht
      have horb : TauCeti.orbitCount t.1 = k := (Finset.mem_filter.mp htS).2
      obtain ⟨hoff, hsc⟩ := Finset.mem_filter.mp htP
      have hne : t.2.1 ≠ t.2.2 := (Finset.mem_offDiag.mp hoff).2.2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hoff⟩
      rw [TauCeti.orbitCount_mul_swap_of_sameCycle hne hsc, horb]
    · rcases t₁ with ⟨σ₁, p₁⟩
      rcases t₂ with ⟨σ₂, p₂⟩
      obtain ⟨hmul, rfl⟩ := Prod.mk.inj hEq
      exact Sigma.ext (mul_right_cancel hmul) HEq.rfl
  have hcod : #(S' ×ˢ (Finset.univ : Finset (Fin n)).offDiag) =
      n * (n - 1) * n.stirlingFirst (k + 1) := by
    rw [Finset.card_product, hS'card, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      ← Nat.mul_sub_one, mul_comm]
  have hlow_sum : n * ((n - k) * n.stirlingFirst k) ≤ k * #(S.sigma P) := by
    have hpt : ∀ σ ∈ S, n * (n - k) ≤ k * #(P σ) := fun σ hσ ↦ by
      have horb : TauCeti.orbitCount σ = k := (Finset.mem_filter.mp hσ).2
      simpa only [horb] using mul_sub_orbitCount_le_mul_card_sameCycle_offDiag σ
    calc
      n * ((n - k) * n.stirlingFirst k)
          = #S * (n * (n - k)) := by rw [hScard]; ring
      _ = ∑ _σ ∈ S, n * (n - k) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ σ ∈ S, k * #(P σ) := Finset.sum_le_sum hpt
      _ = k * ∑ σ ∈ S, #(P σ) := (Finset.mul_sum S (fun σ ↦ #(P σ)) k).symm
      _ = k * #(S.sigma P) := by rw [Finset.card_sigma]
  have hcomb : n * ((n - k) * n.stirlingFirst k) ≤
      n * (k * (n - 1) * n.stirlingFirst (k + 1)) := by
    calc
      n * ((n - k) * n.stirlingFirst k) ≤ k * #(S.sigma P) := hlow_sum
      _ ≤ k * #(S' ×ˢ (Finset.univ : Finset (Fin n)).offDiag) := Nat.mul_le_mul_left k hupper
      _ = k * (n * (n - 1) * n.stirlingFirst (k + 1)) := by rw [hcod]
      _ = n * (k * (n - 1) * n.stirlingFirst (k + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < n)

/-- Shifted recurrence consequence of the transposition-splitting bound: for all $n \in \mathbb{N}$
and $3 \le k$,
$(n - 2) \genfrac{[}{]}{0pt}{}{n - 2}{k - 2} \le (k - 2) \genfrac{[}{]}{0pt}{}{n - 1}{k - 1}$. -/
theorem sub_two_mul_stirlingFirst_sub_two_le {n k : ℕ} (hk : 3 ≤ k) :
    (n - 2) * (n - 2).stirlingFirst (k - 2) ≤ (k - 2) * (n - 1).stirlingFirst (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [show j + 3 - 2 = j + 1 by omega, show j + 3 - 1 = j + 2 by omega]
  rcases lt_or_ge n 2 with hn2 | hn2
  · rw [Nat.sub_eq_zero_of_le hn2.le, zero_mul]
    exact Nat.zero_le _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  rcases lt_or_ge m (j + 1) with hmj | hmj
  · rw [stirlingFirst_eq_zero_of_lt hmj, mul_zero]
    exact Nat.zero_le _
  have hswap := sub_mul_stirlingFirst_le_mul_pred_stirlingFirst_succ m (j + 1)
  have hpred : (j + 1) * (m - 1) * m.stirlingFirst (j + 2) ≤
      (j + 1) * m * m.stirlingFirst (j + 2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (j + 1) (Nat.sub_le m 1))
  calc
    m * m.stirlingFirst (j + 1)
        = (m - (j + 1) + (j + 1)) * m.stirlingFirst (j + 1) := by rw [Nat.sub_add_cancel hmj]
    _ = (m - (j + 1)) * m.stirlingFirst (j + 1) + (j + 1) * m.stirlingFirst (j + 1) :=
        add_mul _ _ _
    _ ≤ (j + 1) * m * m.stirlingFirst (j + 2) + (j + 1) * m.stirlingFirst (j + 1) :=
        Nat.add_le_add (hswap.trans hpred) le_rfl
    _ = (j + 1) * (m * m.stirlingFirst (j + 2) + m.stirlingFirst (j + 1)) := by ring
    _ = (j + 1) * (m + 1).stirlingFirst (j + 2) := by rw [stirlingFirst_succ_succ]

/-! ### Concrete sharpness and strict-inequality witnesses -/

/-- Concrete witnesses verifying exact equality (sharpness) of both the quadratic and
transposition-splitting column-ratio bounds at $(n, k) = (2, 1)$, strict inequalities at
$(n, k) = (3, 2)$ and $(n, k) = (4, 2)$, and failure of left-argument monotonicity at $k = 0$. -/
private theorem stirlingBounds_witnesses :
    _root_.Nat.stirlingFirst 2 1 = 1 ^ 2 * _root_.Nat.stirlingFirst 2 2 ∧
      (2 - 1) * _root_.Nat.stirlingFirst 2 1 = 1 * (2 - 1) * _root_.Nat.stirlingFirst 2 2 ∧
      _root_.Nat.stirlingFirst 3 2 < 2 ^ 2 * _root_.Nat.stirlingFirst 3 3 ∧
      (3 - 2) * _root_.Nat.stirlingFirst 3 2 < 2 * (3 - 1) * _root_.Nat.stirlingFirst 3 3 ∧
      3 * (3 - 1).stirlingFirst (2 - 1) < 2 ^ 2 * _root_.Nat.stirlingFirst 3 2 ∧
      _root_.Nat.stirlingFirst 4 2 < 2 ^ 2 * _root_.Nat.stirlingFirst 4 3 ∧
      (4 - 2) * _root_.Nat.stirlingFirst 4 2 < 2 * (4 - 1) * _root_.Nat.stirlingFirst 4 3 ∧
      4 * (4 - 1).stirlingFirst (2 - 1) < 2 ^ 2 * _root_.Nat.stirlingFirst 4 2 ∧
      ¬ Monotone (fun n ↦ stirlingFirst n 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun h ↦ ?_⟩
  have hle := h (_root_.Nat.zero_le 1)
  revert hle
  decide

end PaperLib.Nat
