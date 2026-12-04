/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.SubspaceExtremal
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import PaperLib.LinearAlgebra.Projectivization.FlagKneserChromatic

import PaperLib.LinearAlgebra.Projectivization.FlagKneserAvoidance
import PaperLib.LinearAlgebra.Projectivization.FlagKneserColoring
import PaperLib.LinearAlgebra.Projectivization.FlagKneserFibers
import Mathlib.FieldTheory.Finiteness

/-!
# Chromatic Stability for Subspace Flag Kneser Graphs

Over a finite field or division ring $F$ of order $q = \mathrm{Nat.card}\,F$ and a
$(2n+1)$-dimensional $F$-vector space $V$, this module establishes asymptotic and explicit bounds
for Gaussian binomial coefficients and `PaperLib.Combinatorics.SetFamily.ihringerBBSBound`, defines
`PaperLib.Submodule.IsFlagCocliqueStabilized`, and proves that maximal-coclique stability gives
$\chi(\mathrm{subspaceFlagKneserGraph}\,F\,V\,n\,(n + 1)) = \binom{n + 2}{1}_q - q$ for
$n \ge 3$ and sufficiently large finite fields $F$.

## Main definitions

- `PaperLib.Submodule.IsFlagCocliqueStabilized`

## Main results

- `PaperLib.ProjectiveFlag.qBinom_natCast_le_one_add_mul_pow`
- `PaperLib.ProjectiveFlag.qBinom_natCast_le_mul_pow_of_ge`
- `PaperLib.ProjectiveFlag.ihringerBBSBound_le_mul_qBinomConst_sq_mul_pow`
- `PaperLib.ProjectiveFlag.ihringerBBSBound_le_three_add_mul_pow`
- `PaperLib.ProjectiveFlag.ihringerBBSBound_le_mul_pow_of_ge`
- `PaperLib.ProjectiveFlag.ihringerBBSBound_le_qBinom_of_ge`
- `PaperLib.Submodule.isFlagCocliqueStabilized_iff`
- `PaperLib.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_eq_of_stabilized`

## References

- R. C. Bose and R. C. Burton, *J. Combinatorial Theory* **1** (1966), 96–104.
- A. Blokhuis, A. E. Brouwer, and T. Szőnyi, *Des. Codes Cryptogr.* **65** (2012), 187–197,
  doi:10.1007/s10623-011-9513-1.
- C. Godsil and K. Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*, Cambridge (2016).
- F. Ihringer, *Electron. J. Combin.* **26** (2019), doi:10.37236/7907.
- J. D'haeseleer, K. Metsch, and D. Werner, *European J. Combin.* **101** (2022), 103474,
  doi:10.1016/j.ejc.2021.103474.
- J. D'haeseleer, K. Metsch, and D. Werner, *J. Combin. Des.* **31** (2023),
  doi:10.1002/jcd.21875.
-/

public section

namespace PaperLib

open PaperLib.Combinatorics.SetFamily
  (ihringerBBSBound ihringerBBSBound_three ihringerBBSBound_of_four_le)

namespace ProjectiveFlag

/-! ### 1. Asymptotic and Explicit Gaussian Binomial and Ihringer–BBS Bounds -/

private lemma qBinomConst_le_of_ge {q : ℕ} (hq : 1000 ≤ q) : qBinomConst (q : ℝ) ≤ 1003 / 1000 := by
  have hq_r : (1000 : ℝ) ≤ q := by exact_mod_cast hq
  set x : ℝ := (q : ℝ) / ((q : ℝ) - 1) ^ 2
  have hx_le : x ≤ 1 / 998 := by
    rw [show x = (q : ℝ) / ((q : ℝ) - 1) ^ 2 from rfl, div_le_iff₀ (sq_pos_of_pos (by linarith))]
    nlinarith only [hq_r]
  have h1x_pos : 0 < 1 - x := by linarith
  have hexp_inv : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  exact (qBinomConst_le_exp (by linarith)).trans (((inv_inv (Real.exp x)).symm.trans_le
    (inv_anti₀ h1x_pos hexp_inv)).trans (by rw [inv_le_comm₀ h1x_pos (by norm_num)]; linarith))

/-- For every $\varepsilon > 0$, there exists $q_0 \in \mathbb{N}$ such that for all $q \ge q_0$
and $r \le m$, $\binom{m}{r}_q \le (1 + \varepsilon) q^{r(m - r)}$. -/
theorem qBinom_natCast_le_one_add_mul_pow {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ {q m r : ℕ}, q₀ ≤ q → r ≤ m →
      ((qBinom q m r : ℕ) : ℝ) ≤ (1 + ε) * (q : ℝ) ^ (r * (m - r)) := by
  obtain ⟨Q, _, hQ⟩ := qBinom_uniform_bounds_atTop ε hε
  exact ⟨⌈Q⌉₊, fun hq hr ↦ by
    rw [qBinom_natCast]; exact (hQ _ ((Nat.le_ceil Q).trans (by exact_mod_cast hq)) _ _ hr).2⟩

/-- For $q \ge 1000$ and $r \le m$, $\binom{m}{r}_q \le \frac{1003}{1000} q^{r(m - r)}$. -/
theorem qBinom_natCast_le_mul_pow_of_ge {q m r : ℕ} (hq : 1000 ≤ q) (hr : r ≤ m) :
    ((qBinom q m r : ℕ) : ℝ) ≤ (1003 / 1000 : ℝ) * (q : ℝ) ^ (r * (m - r)) :=
  (natCast_qBinom_le_qBinomConst_mul_pow (by omega) hr).trans
    (mul_le_mul_of_nonneg_right (qBinomConst_le_of_ge hq) (by positivity))

private lemma qBinom_real_le_mul_pow_of_ge {q m r : ℕ} (hq : 1000 ≤ q) (hr : r ≤ m) :
    qBinom (q : ℝ) m r ≤ (1003 / 1000 : ℝ) * (q : ℝ) ^ (r * (m - r)) := by
  rw [← qBinom_natCast]; exact qBinom_natCast_le_mul_pow_of_ge hq hr

private lemma pow_le_qBinom_real {q m r : ℕ} (hq : 2 ≤ q) (hr : r ≤ m) :
    (q : ℝ) ^ (r * (m - r)) ≤ qBinom (q : ℝ) m r := by
  rw [← qBinom_natCast]; exact natCast_pow_mul_sub_le_qBinom hq hr

/-- For $n \ge 3$ and $q \ge 3$, the Ihringer–Blokhuis–Brouwer–Szőnyi threshold satisfies
$M(n, q) \le 3 C_q^2 q^{n^2 - n - 1}$. -/
theorem ihringerBBSBound_le_mul_qBinomConst_sq_mul_pow {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q) :
    (ihringerBBSBound n q : ℝ) ≤ 3 * qBinomConst (q : ℝ) ^ 2 * (q : ℝ) ^ (n ^ 2 - n - 1) := by
  have hq_r : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [ihringerBBSBound_three]
    have hq2 : 9 ≤ q ^ 2 := by nlinarith
    have hq3 : 27 ≤ q ^ 3 := by nlinarith
    have hq4 : 81 ≤ q ^ 4 := by nlinarith
    have hr : ((q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 : ℕ) : ℝ) ≤
        3 * (q : ℝ) ^ (3 ^ 2 - 3 - 1) := by
      exact_mod_cast (by norm_num; nlinarith :
        q ^ 5 + 2 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 ≤ 3 * q ^ (3 ^ 2 - 3 - 1))
    have hsq : (1 : ℝ) ≤ qBinomConst (q : ℝ) ^ 2 := by nlinarith [(one_lt_qBinomConst hq_r).le]
    exact hr.trans (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ q) (3 ^ 2 - 3 - 1)])
  · rw [ihringerBBSBound_of_four_le hn4 q]
    have h1 :=
      natCast_qBinom_le_qBinomConst_mul_pow (q := q) (n := n) (r := 1) (by omega) (by omega)
    have h2 := natCast_qBinom_le_qBinomConst_mul_pow
      (q := q) (n := 2 * n - 2) (r := n - 2) (by omega) (by omega)
    have hn2 : n ≤ n ^ 2 := by nlinarith
    have hexp : 1 * (n - 1) + (n - 2) * (2 * n - 2 - (n - 2)) = n ^ 2 - n - 1 := by
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega, hn4, hn2, show 1 ≤ n ^ 2 - n by
        zify [hn2]; nlinarith, show n - 2 ≤ 2 * n - 2 by omega, show 2 ≤ 2 * n by omega]; ring
    have hc_nn : 0 ≤ qBinomConst (q : ℝ) := (qBinomConst_pos hq_r).le
    simp only [Nat.cast_mul, Nat.cast_ofNat]; rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by rw [← hexp, pow_add]; ring)

/-- For every $\varepsilon > 0$, there exists $q_0 \in \mathbb{N}$ such that for all $n \ge 3$ and
$q \ge q_0$, $M(n, q) \le (3 + \varepsilon) q^{n^2 - n - 1}$. -/
theorem ihringerBBSBound_le_three_add_mul_pow {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ {n q : ℕ}, 3 ≤ n → q₀ ≤ q →
      (ihringerBBSBound n q : ℝ) ≤ (3 + ε) * (q : ℝ) ^ (n ^ 2 - n - 1) := by
  have hT : Filter.Tendsto (fun x : ℝ ↦ 3 * qBinomConst x ^ 2) Filter.atTop (nhds 3) := by
    simpa using (tendsto_qBinomConst_atTop.pow 2).const_mul 3
  obtain ⟨Q, hQ⟩ :=
    Filter.eventually_atTop.mp (hT.eventually (ge_mem_nhds (by linarith : 3 < 3 + ε)))
  exact ⟨max 3 ⌈Q⌉₊, fun hn hq ↦ (ihringerBBSBound_le_mul_qBinomConst_sq_mul_pow hn
    ((le_max_left 3 _).trans hq)).trans (mul_le_mul_of_nonneg_right (hQ _ ((Nat.le_ceil Q).trans
      (by exact_mod_cast (le_max_right 3 _).trans hq))) (by positivity))⟩

/-- For $n \ge 3$ and $q \ge 1000$, $M(n, q) \le \frac{302}{100} q^{n^2 - n - 1}$. -/
theorem ihringerBBSBound_le_mul_pow_of_ge {n q : ℕ} (hn : 3 ≤ n) (hq : 1000 ≤ q) :
    (ihringerBBSBound n q : ℝ) ≤ (302 / 100 : ℝ) * (q : ℝ) ^ (n ^ 2 - n - 1) := by
  have hc := qBinomConst_le_of_ge hq
  have hc_nn := (qBinomConst_pos (by exact_mod_cast (by omega : 1 < q) : (1 : ℝ) < q)).le
  exact (ihringerBBSBound_le_mul_qBinomConst_sq_mul_pow hn (by omega)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [hc, hc_nn]) (by positivity))

/-- For $n \ge 3$ and $q \ge 1000$, $M(n, q) \le \binom{2n - 1}{n}_q$. -/
theorem ihringerBBSBound_le_qBinom_of_ge {n q : ℕ} (hn : 3 ≤ n) (hq : 1000 ≤ q) :
    ihringerBBSBound n q ≤ qBinom q (2 * n - 1) n := by
  have h1 := ihringerBBSBound_le_mul_pow_of_ge hn hq
  have h2 := natCast_pow_mul_sub_le_qBinom (n := 2 * n - 1) (r := n) (by omega : 2 ≤ q) (by omega)
  have hq_r : (302 / 100 : ℝ) ≤ q := by linarith [show (1000 : ℝ) ≤ q by exact_mod_cast hq]
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hexp : n * (2 * n - 1 - n) = (n ^ 2 - n - 1) + 1 := by
    zify [show 1 ≤ n by omega, hn2, show 1 ≤ n ^ 2 - n by zify [hn2]; nlinarith,
      show n ≤ 2 * n - 1 by omega, show 1 ≤ 2 * n by omega]; ring
  rw [hexp, pow_succ'] at h2
  exact_mod_cast h1.trans ((mul_le_mul_of_nonneg_right hq_r (by positivity)).trans h2)

/-! ### 2. Counting, Exponent, and Gaussian Binomial Helpers -/

private abbrev Flag (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (n : ℕ) :=
  Submodule.SubspaceFlag F V n (n + 1)

private lemma natCard_sub_le {α : Type*} [Finite α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    Nat.card {x // P x} ≤ Nat.card {x // Q x} :=
  Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, h x.1 x.2⟩)
    fun _ _ e ↦ Subtype.ext (Subtype.mk.inj e)

private lemma natCard_subtype_le_of_proj {α β : Type*} {P : α → Prop}
    [Finite β] (f : {x // P x} → β) (g : β → α) (h : ∀ x, g (f x) = x.1) :
    Nat.card {x // P x} ≤ Nat.card β :=
  Nat.card_le_card_of_injective f
    fun a b e ↦ Subtype.ext ((h a).symm.trans ((congrArg g e).trans (h b)))

private lemma natCard_split {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x : α // p x} + Nat.card {x : α // ¬ p x} = Nat.card α := by
  classical rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl p)

private lemma natCard_sigma_le_mul {ι : Type*} [Finite ι] {α : ι → Type*} [∀ i, Finite (α i)]
    {B : ℕ} (hB : ∀ i, Nat.card (α i) ≤ B) : Nat.card (Σ i, α i) ≤ Nat.card ι * B := by
  cases nonempty_fintype ι; rw [Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← smul_eq_mul]; exact Finset.sum_le_card_nsmul Finset.univ _ B fun i _ ↦ hB i

private lemma natCard_le_mul_of_fiber_le {α β : Type*} [Finite α] [Finite β] (f : α → β)
    {B : ℕ} (hB : ∀ b, Nat.card {a : α // f a = b} ≤ B) : Nat.card α ≤ Nat.card β * B :=
  (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm ▸ natCard_sigma_le_mul hB

private lemma mul_le_natCard_of_fiber_ge {α β : Type*} [Finite α] [Finite β] (f : α → β)
    {B : ℕ} (hB : ∀ b, B ≤ Nat.card {a : α // f a = b}) : Nat.card β * B ≤ Nat.card α := by
  cases nonempty_fintype β; rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ ↦ hB b

private lemma exp_n2_ge {n : ℕ} (hn : 3 ≤ n) : 9 ≤ n ^ 2 ∧ 12 ≤ n ^ 2 + n ∧ 6 ≤ n ^ 2 - n :=
  have h2 : n ≤ n ^ 2 := by nlinarith
  ⟨by nlinarith, by nlinarith, by zify [h2]; nlinarith⟩

private lemma exp_2n_sub1_sub_n {n : ℕ} (hn : 3 ≤ n) : n * (2 * n - 1 - n) = n ^ 2 - n := by
  have h1 : n ≤ n ^ 2 := by nlinarith
  rw [show 2 * n - 1 - n = n - 1 by omega]; zify [show 1 ≤ n by omega, h1]; ring

private lemma qBinom_2n1_ge_pow {n q : ℕ} (hn : 3 ≤ n) (hq : 2 ≤ q) :
    (q : ℝ) ^ (n ^ 2 + n) ≤ qBinom (q : ℝ) (2 * n + 1) n := by
  simpa [show n * (2 * n + 1 - n) = n ^ 2 + n by rw [show 2 * n + 1 - n = n + 1 by omega]; ring]
    using pow_le_qBinom_real (q := q) (m := 2 * n + 1) (r := n) hq (by omega)

private lemma qBinom_n_one_le {n q : ℕ} (hn : 3 ≤ n) (hq : 1000 ≤ q) :
    qBinom (q : ℝ) n 1 ≤ (1003 / 1000 : ℝ) * (q : ℝ) ^ (n - 1) := by
  simpa [one_mul] using qBinom_real_le_mul_pow_of_ge (q := q) (m := n) (r := 1) hq (by omega)

private lemma qBinom_n1_one_ge {n q : ℕ} (hq : 2 ≤ q) : (q : ℝ) ^ n ≤ qBinom (q : ℝ) (n + 1) 1 := by
  simpa [one_mul, Nat.add_sub_cancel] using
    pow_le_qBinom_real (q := q) (m := n + 1) (r := 1) hq (by omega)

private lemma qBinom_2n_sub1_mul_pow_le {n q : ℕ} (hn : 3 ≤ n) (hq : 1000 ≤ q) :
    ((qBinom q (2 * n - 1) n : ℕ) : ℝ) * (q : ℝ) ^ n ≤ (1003 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2) := by
  have hqb := qBinom_natCast_le_mul_pow_of_ge (q := q) (m := 2 * n - 1) (r := n) hq (by omega)
  have : n ≤ n ^ 2 := by nlinarith
  rw [exp_2n_sub1_sub_n hn] at hqb
  simpa [mul_assoc, ← pow_add, show (n ^ 2 - n) + n = n ^ 2 by omega] using
    mul_le_mul_of_nonneg_right hqb (by positivity : 0 ≤ (q : ℝ) ^ n)

private lemma qBinom_n2_mul_2n_sub1_le {n q : ℕ} (hn : 3 ≤ n) (hq : 1000 ≤ q) :
    qBinom (q : ℝ) (n + 2) 1 * qBinom (q : ℝ) (2 * n - 1) n ≤
      (1007 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 + 1) := by
  have hq2a := qBinom_real_le_mul_pow_of_ge (q := q) (m := n + 2) (r := 1) hq (by omega)
  have hq2b := qBinom_real_le_mul_pow_of_ge (q := q) (m := 2 * n - 1) (r := n) hq (by omega)
  rw [one_mul, show n + 2 - 1 = n + 1 by omega] at hq2a; rw [exp_2n_sub1_sub_n hn] at hq2b
  have hle : n ≤ n ^ 2 := by nlinarith
  exact ((mul_le_mul hq2a hq2b (qBinom_nonneg (by positivity) _ _) (by positivity)).trans_eq
    (by rw [← show (n + 1) + (n ^ 2 - n) = n ^ 2 + 1 by omega, pow_add]; ring :
      _ = (1006009 / 1000000 : ℝ) * (q : ℝ) ^ (n ^ 2 + 1))).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

private lemma natCard_avoiding_subspaces_mul_ge
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (hn : 3 ≤ n) (hq : 1000 * n ≤ Nat.card F) (hV : Module.finrank F V = 2 * n + 1)
    (Pset : Set (Submodule F V)) (hPset : ∀ P ∈ Pset, Module.finrank F P = 1)
    (hcard : Nat.card Pset < qBinom (Nat.card F) (n + 2) 1) :
    (999 / 1000 : ℝ) * ((qBinom (Nat.card F) (n + 2) 1 - Nat.card Pset : ℕ) : ℝ) *
        (Nat.card F : ℝ) ^ (n ^ 2 - 1) ≤
      (Nat.card {A : Submodule F V // Module.finrank F A = n ∧ ∀ P ∈ Pset, ¬ P ≤ A} : ℝ) := by
  have hbb := natCard_avoiding_subspaces_ge (by omega : 1 ≤ n) hV Pset hPset hcard
  have hpow := pow_div_add_one_ge_of_mul_le (by omega : 1 ≤ n) hq; rw [div_pow] at hpow
  obtain ⟨_, _, _⟩ := exp_n2_ge hn
  have hp : (Nat.card F : ℝ) ^ (n - 1) * (Nat.card F : ℝ) ^ (n ^ 2 - 1) =
      (Nat.card F : ℝ) ^ (n ^ 2 + n - 2) := by
    rw [← pow_add, show n - 1 + (n ^ 2 - 1) = n ^ 2 + n - 2 by omega]
  rw [mul_assoc]; refine (mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, mul_left_comm, hp, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using hbb

/-! ### 3. Near-Blocking Reduction for Flag Covers -/

section NearBlockingReduction

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma nearBlocking_sqrt_le {n : ℕ} (hn : 3 ≤ n) {q A B qbn c k : ℝ}
    (hq_nn : 0 ≤ q) (hA : 0 ≤ A) (hc : 0 ≤ c) (hqbn : qbn ≤ (1003 / 1000) * q ^ (n - 1))
    (hqbn_nn : 0 ≤ qbn) (hB : B ≤ c * q * A) (hc_le : (1003 / 1000) ^ 2 * c ≤ k ^ 2) (hk : 0 ≤ k) :
    Real.sqrt (q * qbn ^ 2 * A * B) ≤ k * q ^ n * A := by
  have hexp : q * (q ^ (n - 1)) ^ 2 * q = (q ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_succ', ← pow_succ, show (n - 1) * 2 + 1 + 1 = n * 2 by omega, pow_mul]
  have hqbn_sq : qbn ^ 2 ≤ (1003 / 1000) ^ 2 * (q ^ (n - 1)) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ hqbn_nn hqbn 2
  have h1 : q * qbn ^ 2 * A * B ≤
      ((1003 / 1000) ^ 2 * c) * ((q * (q ^ (n - 1)) ^ 2 * q) * A ^ 2) :=
    ((mul_le_mul_of_nonneg_left hB (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqbn_sq hq_nn) hA)
      (by positivity))).trans_eq (by ring)
  rw [hexp] at h1
  exact (Real.sqrt_le_sqrt (h1.trans ((mul_le_mul_of_nonneg_right hc_le
    (by positivity)).trans_eq (by ring)))).trans_eq (Real.sqrt_sq (by positivity))

private lemma nearBlocking_small_arith {n : ℕ} (hn : 3 ≤ n)
    {q d A Bc qbn1 qbn0 qbn2n1 Cover : ℝ} (hq9 : 1000000000 ≤ q) (hA_pos : 0 < A)
    (hd_nn : 0 ≤ d) (hd_ub : d ≤ 100 * q ^ n) (hA_d : (999 / 1000) * d * q ^ (n ^ 2 - 1) ≤ A)
    (hA_q : (1998 / 1000) * q ^ (n ^ 2) ≤ A) (hCover : Cover ≤ (1 / 1000) * q ^ n * A)
    (hBc_r : Bc ≤ (1003 / 1000) * d * q ^ (n ^ 2 - 1) + (1007 / 1000) * q ^ (n ^ 2 + 1))
    (hqbn1 : q ^ n ≤ qbn1) (hqbn0 : qbn0 ≤ (1003 / 1000) * q ^ (n - 1)) (hqbn0_nn : 0 ≤ qbn0)
    (hden_ge : q ^ (n ^ 2 + n) ≤ qbn2n1) (hden_pos : 0 < qbn2n1)
    (hcompl : (999 / 1000) * qbn1 * A - qbn1 * A * Bc / qbn2n1 -
      Real.sqrt (q * qbn0 ^ 2 * A * Bc) ≤ Cover) : False := by
  have ⟨hq1, hq_nn⟩ : 1 ≤ q ∧ 0 ≤ q := ⟨by linarith, by linarith⟩
  obtain ⟨_, _, _⟩ := exp_n2_ge hn
  have hBc_lin : Bc ≤ 101 * q ^ (n ^ 2 + n - 1) := by
    have hpow := pow_le_pow_right₀ hq1 (by omega : n ^ 2 + 2 ≤ n ^ 2 + n - 1)
    rw [show n ^ 2 + 2 = (n ^ 2 + 1) + 1 by omega, pow_succ'] at hpow
    have h1 : (1003 / 1000) * d * q ^ (n ^ 2 - 1) ≤ (1003 / 10) * q ^ (n ^ 2 + n - 1) := by
      rw [show n ^ 2 + n - 1 = n + (n ^ 2 - 1) by omega, pow_add]
      nlinarith only [hd_ub, show 0 ≤ q ^ (n ^ 2 - 1) by positivity]
    have h2 : (1007 / 1000) * q ^ (n ^ 2 + 1) ≤ (1 / 10) * q ^ (n ^ 2 + n - 1) := by
      nlinarith only [hq9, hpow, show 0 ≤ q ^ (n ^ 2 + 1) by positivity]
    linarith only [hBc_r, h1, h2, show 0 ≤ q ^ (n ^ 2 + n - 1) by positivity]
  have hlin_term : qbn1 * A * Bc / qbn2n1 ≤ (1 / 1000) * qbn1 * A := by
    rw [div_le_iff₀ hden_pos]
    have hstep : Bc ≤ (1 / 1000) * qbn2n1 := hBc_lin.trans
      ((mul_le_mul_of_nonneg_right (by linarith : (101 : ℝ) ≤ (1 / 1000) * q) (by positivity)).trans
        (by rw [mul_assoc, ← pow_succ', show n ^ 2 + n - 1 + 1 = n ^ 2 + n by omega]; gcongr))
    exact (mul_le_mul_of_nonneg_left hstep
      (mul_nonneg (le_trans (by positivity) hqbn1) hA_pos.le)).trans_eq (by ring)
  have hBc_sqrt : Bc ≤ (506 / 1000) * q * A := by
    have h1 : (1003 / 1000) * d * q ^ (n ^ 2 - 1) ≤ (1 / 1000) * q * A :=
      (by linarith only [hA_d, show 0 ≤ d * q ^ (n ^ 2 - 1) by positivity] :
        (1003 / 1000) * d * q ^ (n ^ 2 - 1) ≤ 2 * A).trans (by nlinarith only [hq9, hA_pos])
    have h2 : (1007 / 1000) * q ^ (n ^ 2 + 1) ≤ (505 / 1000) * q * A := by
      rw [pow_succ']; linarith only [mul_le_mul_of_nonneg_left hA_q hq_nn,
        show 0 ≤ q * q ^ (n ^ 2) by positivity]
    linarith only [hBc_r, h1, h2]
  have hsqrt := nearBlocking_sqrt_le hn hq_nn hA_pos.le (by norm_num) hqbn0 hqbn0_nn hBc_sqrt
    (by norm_num) (k := 72 / 100) (by norm_num)
  have h998 : (998 / 1000) * q ^ n * A ≤ (998 / 1000) * qbn1 * A := by gcongr
  linarith only [hcompl, hCover, hlin_term, hsqrt, show 0 < q ^ n * A by positivity, h998]

private lemma nearBlocking_large_arith {n : ℕ} (hn : 3 ≤ n)
    {q A B qbn1 qbn0 qbn2n1 Cover : ℝ} (hq1000 : 1000 ≤ q) (hA_pos : 0 < A)
    (hCover : Cover ≤ (1 / 1000) * q ^ n * A) (hA_large : 99 * q ^ (n ^ 2 + n - 1) ≤ A)
    (hB_lb : (48 / 100) * q ^ (n ^ 2 + n) ≤ B) (hB_ub : B ≤ (1003 / 1000) * q ^ (n ^ 2 + n))
    (hqbn1 : q ^ n ≤ qbn1) (hqbn0 : qbn0 ≤ (1003 / 1000) * q ^ (n - 1)) (hqbn0_nn : 0 ≤ qbn0)
    (hden_ge : q ^ (n ^ 2 + n) ≤ qbn2n1) (hden_ub : qbn2n1 ≤ (1003 / 1000) * q ^ (n ^ 2 + n))
    (hmix : qbn1 * A * B / qbn2n1 - Real.sqrt (q * qbn0 ^ 2 * A * B) ≤ Cover) : False := by
  obtain ⟨_, _, _⟩ := exp_n2_ge hn; have hq_nn : 0 ≤ q := by linarith
  have hmain : (47 / 100) * q ^ n * A ≤ qbn1 * A * B / qbn2n1 := by
    rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) hden_ge)]
    have h1 : (47 / 100) * q ^ n * A * qbn2n1 ≤ q ^ n * A * ((48 / 100) * q ^ (n ^ 2 + n)) := by
      nlinarith only [hden_ub, show 0 ≤ q ^ n * A by positivity,
        show 0 ≤ q ^ (n ^ 2 + n) by positivity]
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hqbn1 hA_pos.le) hB_lb (by positivity)
      (mul_nonneg (le_trans (by positivity) hqbn1) hA_pos.le))
  have hB_in_A : B ≤ (1003 / 99000) * q * A :=
    hB_ub.trans ((by nth_rw 1 [show n ^ 2 + n = n ^ 2 + n - 1 + 1 by omega, pow_succ']; ring :
      (1003 / 1000) * q ^ (n ^ 2 + n) = (1003 / 99000) * q * (99 * q ^ (n ^ 2 + n - 1))).trans_le
      (by gcongr))
  have hsqrt := nearBlocking_sqrt_le hn hq_nn hA_pos.le (by norm_num) hqbn0 hqbn0_nn hB_in_A
    (by norm_num) (k := 11 / 100) (by norm_num)
  linarith only [hmix, hCover, hmain, hsqrt, show 0 < q ^ n * A by positivity]

private lemma natCard_avoiding_le_of_flag_cover {n C nH nS : ℕ} (hn : 3 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1)
    (hq : max (1000000000 * (n + 2) ^ 4) (100000 * (C + 1)) ≤ Nat.card F)
    {Pset Hset ℬ_bad : Set (Submodule F V)} (hPset : ∀ P ∈ Pset, Module.finrank F P = 1)
    (hHset : ∀ H ∈ Hset, Module.finrank F H = 2 * n) (hH_le : Nat.card Hset ≤ nH)
    (h2nH : 2 * nH < qBinom (Nat.card F) (n + 2) 1 - Nat.card F)
    (hsum : Nat.card Pset + nH + nS + Nat.card F + 1 ≤ qBinom (Nat.card F) (n + 2) 1)
    (hℬ_card : Nat.card ℬ_bad ≤
      qBinom (Nat.card F) (n + 2) 1 * qBinom (Nat.card F) (2 * n - 1) n)
    (hcover : Nat.card {f : Flag F V n //
        (∀ P ∈ Pset, ¬ P ≤ f.lower) ∧ (∀ H ∈ Hset, ¬ f.upper ≤ H) ∧ f.upper ∉ ℬ_bad} ≤
        nH * (qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n) +
          nS * (C * Nat.card F ^ (n ^ 2 + n - 2))) :
    qBinom (Nat.card F) (n + 2) 1 - 2 * Nat.card F ≤ Nat.card Pset ∧
      Nat.card Pset ≤ qBinom (Nat.card F) (n + 2) 1 - (Nat.card F + 1) ∧
      Nat.card {A : Submodule F V //
        Module.finrank F A = n ∧ ∀ P ∈ Pset, ¬ P ≤ A} ≤ 2 * Nat.card F ^ (n ^ 2) := by
  classical
  have : Finite V := Module.finite_of_finite F; set q := Nat.card F
  change 2 * nH < qBinom q (n + 2) 1 - q at h2nH
  change Nat.card Pset + nH + nS + q + 1 ≤ qBinom q (n + 2) 1 at hsum
  have hPset_hi : Nat.card Pset ≤ qBinom q (n + 2) 1 - (q + 1) := by omega
  have hq9' : 1000000000 ≤ q := by
    have := Nat.one_le_pow 4 (n + 2) (by omega); have := (le_max_left _ _).trans hq; nlinarith
  have hq1000 : 1000 ≤ q := by omega
  have hqn : 1000 * n ≤ q := (Nat.mul_le_mul (by omega) ((by omega : n ≤ n + 2).trans
    (Nat.le_self_pow (by omega) _))).trans ((le_max_left _ _).trans hq)
  obtain ⟨_, _, _⟩ := exp_n2_ge hn
  let 𝒜 : Set (Submodule F V) := {A | Module.finrank F A = n ∧ ∀ P ∈ Pset, ¬ P ≤ A}
  let ℬ₁ : Set (Submodule F V) :=
    {B | Module.finrank F B = n + 1 ∧ (∀ H ∈ Hset, ¬ B ≤ H) ∧ B ∉ ℬ_bad}
  have hA_d := natCard_avoiding_subspaces_mul_ge hn hqn hV Pset hPset
    (by change Nat.card Pset < qBinom q (n + 2) 1; omega)
  set d := qBinom q (n + 2) 1 - Nat.card Pset
  have ⟨hnH_d, hnS_d⟩ : nH ≤ d ∧ nS ≤ d := ⟨by omega, by omega⟩
  change (999 / 1000 : ℝ) * (d : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) ≤ (Nat.card 𝒜 : ℝ) at hA_d
  have hq_r : (1000000000 : ℝ) ≤ q := by exact_mod_cast hq9'
  have hcover_r : (Nat.card {f : Flag F V n // f.lower ∈ 𝒜 ∧ f.upper ∈ ℬ₁} : ℝ) ≤
      (1 / 1000 : ℝ) * (q : ℝ) ^ n * (Nat.card 𝒜 : ℝ) := by
    have hc : (Nat.card {f : Flag F V n // f.lower ∈ 𝒜 ∧ f.upper ∈ ℬ₁} : ℝ) ≤
        (nH : ℝ) * (((qBinom q (2 * n - 1) n : ℕ) : ℝ) * (q : ℝ) ^ n) +
        (nS : ℝ) * ((C : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 2)) := by
      rw [← Nat.card_congr (⟨fun f ↦ ⟨f.1, ⟨f.1.finrank_lower, f.2.1⟩, f.1.finrank_upper, f.2.2⟩,
        fun f ↦ ⟨f.1, f.2.1.2, f.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : {f : Flag F V n //
          (∀ P ∈ Pset, ¬ P ≤ f.lower) ∧ (∀ H ∈ Hset, ¬ f.upper ≤ H) ∧ f.upper ∉ ℬ_bad} ≃
          {f : Flag F V n // f.lower ∈ 𝒜 ∧ f.upper ∈ ℬ₁})]
      exact_mod_cast hcover
    have ht1 : (nH : ℝ) * (((qBinom q (2 * n - 1) n : ℕ) : ℝ) * (q : ℝ) ^ n) ≤
        (1 / 100000 : ℝ) * d * (q : ℝ) ^ (n ^ 2 + n - 1) := by
      have h1 := mul_le_mul (Nat.cast_le (α := ℝ).mpr hnH_d : (nH : ℝ) ≤ d)
        (qBinom_2n_sub1_mul_pow_le hn hq1000) (by positivity) (by positivity)
      have hq2 : (1003 / 1000 : ℝ) ≤ (1 / 100000 : ℝ) * (q : ℝ) ^ 2 := by nlinarith only [hq_r]
      have hdn : (0 : ℝ) ≤ (d : ℝ) * (q : ℝ) ^ (n ^ 2) := by positivity
      have hpow1 : (q : ℝ) ^ (n ^ 2) * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (n ^ 2 + n - 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
      exact (h1.trans (by nlinarith only [hq2, hdn])).trans
        (mul_le_mul_of_nonneg_left hpow1 (by positivity))
    have ht2 : (nS : ℝ) * ((C : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 2)) ≤
        (1 / 100000 : ℝ) * d * (q : ℝ) ^ (n ^ 2 + n - 1) :=
      (mul_le_mul (Nat.cast_le (α := ℝ).mpr hnS_d : (nS : ℝ) ≤ d) (mul_le_mul_of_nonneg_right
        (by linarith [(by exact_mod_cast (le_max_right _ _).trans hq :
          (100000 : ℝ) * (C + 1) ≤ q)] : (C : ℝ) ≤ q / 100000) (by positivity))
        (by positivity) (by positivity)).trans_eq
        (by rw [div_mul_eq_mul_div, ← pow_succ', show n ^ 2 + n - 2 + 1 = n ^ 2 + n - 1 by omega]
            ring)
    have hA' : (999 / 1000 : ℝ) * d * (q : ℝ) ^ (n ^ 2 + n - 1) ≤ (q : ℝ) ^ n * (Nat.card 𝒜 : ℝ) :=
      (by rw [show n ^ 2 + n - 1 = n + (n ^ 2 - 1) by omega, pow_add]; ring :
        (999 / 1000 : ℝ) * d * (q : ℝ) ^ (n ^ 2 + n - 1) = _).trans_le
        (mul_le_mul_of_nonneg_left hA_d (by positivity))
    linarith only [hc, ht1, ht2, hA', show 0 ≤ (d : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 1) by positivity]
  have hA_pos : 0 < (Nat.card 𝒜 : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    linarith [show (0 : ℝ) < (999 / 1000 : ℝ) * d * (q : ℝ) ^ (n ^ 2 - 1) by positivity]
  have hden_ge := qBinom_2n1_ge_pow hn (by omega : 2 ≤ q)
  have hbad1 : (Nat.card ℬ_bad : ℝ) ≤ qBinom (q : ℝ) (n + 2) 1 * qBinom (q : ℝ) (2 * n - 1) n := by
    simpa [qBinom_natCast] using Nat.cast_le (α := ℝ).mpr hℬ_card
  have hcontra : (1998 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2) ≤ (Nat.card 𝒜 : ℝ) → False := fun hA_q ↦ by
    rcases le_or_gt d (100 * q ^ n) with hd_le | hd_gt
    · have hBc_le : Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ₁} ≤
          nH * qBinom q (2 * n) (n - 1) + Nat.card ℬ_bad := by
        let toSum : {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ₁} →
            (Σ H : ↥Hset, {B : Submodule F V // B ≤ H.1 ∧ Module.finrank F B = n + 1}) ⊕
              ↥ℬ_bad := fun B ↦ if hH : ∃ H ∈ Hset, B.1 ≤ H then
            .inl ⟨⟨hH.choose, hH.choose_spec.1⟩, ⟨B.1, hH.choose_spec.2, B.2.1⟩⟩
          else .inr ⟨B.1, by_contra fun hnb ↦ B.2.2 ⟨B.2.1, fun H hHs hle ↦ hH ⟨H, hHs, hle⟩, hnb⟩⟩
        exact ((natCard_subtype_le_of_proj toSum (Sum.elim (·.2.1) (·.1)) fun B ↦ by
          dsimp only [toSum]; split_ifs <;> rfl).trans_eq Nat.card_sum).trans (Nat.add_le_add
          ((natCard_sigma_le_mul fun H ↦ by
            have hc := Submodule.natCard_le_and_finrank_eq H.1 (n + 1)
            rw [hHset H.1 H.2, ← qBinom_symm q (by omega : n + 1 ≤ 2 * n),
              show 2 * n - (n + 1) = n - 1 by omega] at hc; exact hc.le).trans
            (Nat.mul_le_mul_right _ hH_le)) le_rfl)
      have hBc_r : (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ₁} : ℝ) ≤
          (1003 / 1000 : ℝ) * d * (q : ℝ) ^ (n ^ 2 - 1) +
            (1007 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 + 1) := by
        have hq1' :=
          qBinom_real_le_mul_pow_of_ge (q := q) (m := 2 * n) (r := n - 1) hq1000 (by omega)
        have hn2 : 1 ≤ n ^ 2 := by nlinarith only [hn]
        rw [show (n - 1) * (2 * n - (n - 1)) = n ^ 2 - 1 by
          zify [show 1 ≤ n by omega, hn2, show n - 1 ≤ 2 * n by omega]; ring] at hq1'
        exact (by simpa [qBinom_natCast] using Nat.cast_le (α := ℝ).mpr hBc_le :
          (Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ B ∉ ℬ₁} : ℝ) ≤
            (nH : ℝ) * qBinom (q : ℝ) (2 * n) (n - 1) + Nat.card ℬ_bad).trans
          (add_le_add ((mul_le_mul (Nat.cast_le (α := ℝ).mpr hnH_d : (nH : ℝ) ≤ d) hq1'
            (qBinom_nonneg (by positivity) _ _) (by positivity)).trans_eq (by ring))
            (hbad1.trans (qBinom_n2_mul_2n_sub1_le hn hq1000)))
      exact nearBlocking_small_arith hn hq_r hA_pos (by positivity) (by exact_mod_cast hd_le) hA_d
        hA_q hcover_r hBc_r (qBinom_n1_one_ge (by omega : 2 ≤ q)) (qBinom_n_one_le hn hq1000)
        (qBinom_nonneg (by positivity) _ _) hden_ge (lt_of_lt_of_le (by positivity) hden_ge)
        (by refine le_trans ?_ (natCard_flag_pairs_compl_lower_bound hV (fun _ hA ↦ hA.1) (ℬ := ℬ₁))
            dsimp only [q]; rw [← sub_sub]; gcongr
            linarith only [qBinom_nonneg (by positivity : 0 ≤ (Nat.card F : ℝ)) (n + 1) 1])
    · let ℋ₀ := {B : Submodule F V // Module.finrank F B = n + 1 ∧ ∀ H ∈ Hset, ¬ B ≤ H}
      have hH_lt : Nat.card Hset < qBinom q (n + 2) 1 := by
        have := qBinom_one_right_pos (q := q) (k := n + 2) (by omega); omega
      have hH₀_lb : (999 / 2000 : ℝ) * (q : ℝ) ^ (n ^ 2 + n) ≤ Nat.card ℋ₀ := by
        have h1 : (q : ℝ) ^ (n + 1) ≤ qBinom (q : ℝ) (n + 2) 1 := by
          simpa [qBinom_natCast, show n + 1 + 1 = n + 2 by ring] using
            Nat.cast_le (α := ℝ).mpr (pow_le_qBinom_one_right q (n + 1))
        have h2 : 2 * (Nat.card Hset : ℝ) ≤ qBinom (q : ℝ) (n + 2) 1 := by
          simpa [qBinom_natCast] using
            Nat.cast_le (α := ℝ).mpr (by omega : 2 * Nat.card Hset ≤ qBinom q (n + 2) 1)
        have hdiff : (1 / 2 : ℝ) * q ^ (n + 1) ≤ ((qBinom q (n + 2) 1 - Nat.card Hset : ℕ) : ℝ) :=
          by rw [Nat.cast_sub hH_lt.le, qBinom_natCast]; linarith
        have hpow := pow_div_add_one_ge_of_mul_le (by omega : 1 ≤ n) hqn; rw [div_pow] at hpow
        have hp : (q : ℝ) ^ (n ^ 2 + n) * (q : ℝ) ^ (n - 1) =
            (q : ℝ) ^ (n + 1) * (q : ℝ) ^ (n ^ 2 + n - 2) := by
          rw [← pow_add, ← pow_add, show (n ^ 2 + n) + (n - 1) = n + 1 + (n ^ 2 + n - 2) by omega]
        refine ((by ring : (999 / 2000 : ℝ) * (q : ℝ) ^ (n ^ 2 + n) = (999 / 1000 : ℝ) *
          ((1 / 2 : ℝ) * (q : ℝ) ^ (n ^ 2 + n))).trans_le ((mul_le_mul_of_nonneg_right hpow
            (by positivity : 0 ≤ (1 / 2 : ℝ) * (q : ℝ) ^ (n ^ 2 + n))).trans_eq (by
              rw [div_mul_eq_mul_div, mul_comm _ ((1 / 2 : ℝ) * _), mul_assoc (1 / 2 : ℝ), hp])))
          |>.trans ((div_le_iff₀ (by positivity)).mpr ?_)
        rw [mul_comm (Nat.card ℋ₀ : ℝ), ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hdiff (by positivity)).trans
          (natCard_avoiding_hyperplanes_ge (by omega : 1 ≤ n) hV Hset hHset hH_lt)
      have hsplit : Nat.card ℋ₀ ≤ Nat.card ℬ₁ + Nat.card ℬ_bad := by
        rw [← natCard_split (fun B : ℋ₀ ↦ B.1 ∉ ℬ_bad), (Nat.card_congr
          ⟨fun B ↦ ⟨B.1.1, B.1.2.1, B.1.2.2, B.2⟩, fun B ↦ ⟨⟨B.1, B.2.1, B.2.2.1⟩, B.2.2.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩ : Nat.card {B : ℋ₀ // B.1 ∉ ℬ_bad} = Nat.card ℬ₁)]
        exact Nat.add_le_add_left (Nat.card_le_card_of_injective
          (fun B : {B : ℋ₀ // ¬ B.1 ∉ ℬ_bad} ↦ (⟨B.1.1, not_not.mp B.2⟩ : ↥ℬ_bad))
          fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun x : ↥ℬ_bad ↦ x.1) e))) _
      have hbad_le : (Nat.card ℬ_bad : ℝ) ≤ (1 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 + n) := by
        have hpow : q * (q : ℝ) ^ (n ^ 2 + 1) ≤ (q : ℝ) ^ (n ^ 2 + n) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith only [hq_r, hbad1.trans (qBinom_n2_mul_2n_sub1_le hn hq1000), hpow,
          show (0 : ℝ) ≤ (q : ℝ) ^ (n ^ 2 + 1) by positivity]
      have hden_ub : qBinom (q : ℝ) (2 * n + 1) n ≤ (1003 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 + n) := by
        simpa [show n * (2 * n + 1 - n) = n ^ 2 + n by
          rw [show 2 * n + 1 - n = n + 1 by omega]; ring]
          using qBinom_real_le_mul_pow_of_ge (q := q) (m := 2 * n + 1) (r := n) hq1000 (by omega)
      have hℬ₁_ub : (Nat.card ℬ₁ : ℝ) ≤ (1003 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 + n) := by
        have hle : Nat.card ℬ₁ ≤ qBinom q (2 * n + 1) n := by
          have hsym := qBinom_symm q (by omega : n + 1 ≤ 2 * n + 1)
          rw [show 2 * n + 1 - (n + 1) = n by omega] at hsym
          rw [hsym, ← hV, ← Submodule.natCard_finrank_eq (F := F) (V := V) (n + 1)]
          exact natCard_sub_le fun _ hB ↦ hB.1
        exact (by simpa [qBinom_natCast] using Nat.cast_le (α := ℝ).mpr hle :
          (Nat.card ℬ₁ : ℝ) ≤ qBinom (q : ℝ) (2 * n + 1) n).trans hden_ub
      have hA_large : 99 * (q : ℝ) ^ (n ^ 2 + n - 1) ≤ Nat.card 𝒜 := by
        have hd_r : 100 * (q : ℝ) ^ n ≤ d := by exact_mod_cast hd_gt.le
        rw [show n ^ 2 + n - 1 = n + (n ^ 2 - 1) by omega, pow_add]
        nlinarith only [hd_r, hA_d, show 0 ≤ (q : ℝ) ^ (n ^ 2 - 1) by positivity,
          show 0 ≤ (q : ℝ) ^ n * (q : ℝ) ^ (n ^ 2 - 1) by positivity]
      exact nearBlocking_large_arith hn (by linarith) hA_pos hcover_r hA_large
        (by have hsp : (Nat.card ℋ₀ : ℝ) ≤ Nat.card ℬ₁ + Nat.card ℬ_bad := by exact_mod_cast hsplit
            linarith)
        hℬ₁_ub (qBinom_n1_one_ge (by omega : 2 ≤ q)) (qBinom_n_one_le hn hq1000)
        (qBinom_nonneg (by positivity) _ _) hden_ge hden_ub
        (natCard_flag_pairs_lower_bound hV (fun _ hA ↦ hA.1) fun _ hB ↦ hB.1)
  refine ⟨by_contra fun hbad ↦ hcontra ?_, hPset_hi, by_contra fun hbad ↦ hcontra ?_⟩
  · have hd_r : 2 * (q : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * q ≤ d)
    have h1 : (1998 / 1000 : ℝ) * ((q : ℝ) * (q : ℝ) ^ (n ^ 2 - 1)) ≤ (Nat.card 𝒜 : ℝ) := by
      nlinarith only [hd_r, hA_d, show 0 ≤ (q : ℝ) ^ (n ^ 2 - 1) by positivity]
    rwa [← pow_succ', show n ^ 2 - 1 + 1 = n ^ 2 by omega] at h1
  · have hA_nat : 2 * q ^ (n ^ 2) ≤ Nat.card 𝒜 := by
      change ¬ Nat.card 𝒜 ≤ 2 * q ^ (n ^ 2) at hbad; omega
    exact (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans
      (by exact_mod_cast hA_nat : 2 * (q : ℝ) ^ (n ^ 2) ≤ _)

end NearBlockingReduction

/-! ### 4. Dense Ambient Subspace Elimination -/

section DenseAmbientElimination

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma denseAmbient_slice_arith {n : ℕ} (hn : 3 ≤ n)
    {q t m₅ FlagCard Scard A_T qbn1 qbn0 qbn2n1 : ℝ}
    (hq9 : 1000000000 ≤ q) (ht_lb : 1 ≤ t) (hm5_pos : 0 < m₅)
    (hL_lb :
      (995 / 1000) * t * q ^ (n ^ 2 + n - 1) + (997 / 1000) * m₅ * q ^ (n ^ 2 - 1) ≤ FlagCard)
    (hcs : FlagCard ^ 2 ≤ Scard * (qbn1 ^ 2 * A_T ^ 2 / qbn2n1 + q * qbn0 ^ 2 * A_T))
    (hS_r : Scard ≤ (302 / 100) * m₅ * q ^ (n ^ 2 - n - 1))
    (hA_T_r : A_T ≤ (q + t) * q ^ (n ^ 2 - 1)) (hqt_le : q + t ≤ 3 * q)
    (hqbn1 : qbn1 ≤ (1003 / 1000) * q ^ n) (hqbn0 : qbn0 ≤ (1003 / 1000) * q ^ (n - 1))
    (hden_ge : q ^ (n ^ 2 + n) ≤ qbn2n1) (hden_pos : 0 < qbn2n1)
    (hqbn1_nn : 0 ≤ qbn1) (hqbn0_nn : 0 ≤ qbn0) (hA_T_nn : 0 ≤ A_T) : False := by
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨_, _, _⟩ := exp_n2_ge hn
  have hqbn0_sq : qbn0 ^ 2 ≤ (1003 / 1000) ^ 2 * (q ^ (n - 1)) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ hqbn0_nn hqbn0 2
  have htermA :
      qbn1 ^ 2 * A_T ^ 2 / qbn2n1 ≤ (1 / 1000) * (q + t) * q ^ (2 * n - 1) * q ^ (n ^ 2 - 1) := by
    rw [div_le_iff₀ hden_pos]
    have hq2 : 3 * (1003 / 1000 : ℝ) ^ 2 ≤ (1 / 1000 : ℝ) * q ^ 2 := by nlinarith only [hq9]
    have hsq : (1003 / 1000 : ℝ) ^ 2 * (q + t) ^ 2 ≤ (1 / 1000) * (q + t) * q ^ 3 :=
      (mul_le_mul_of_nonneg_left (by rw [sq]; gcongr) (by positivity)).trans
        ((by ring : (1003 / 1000 : ℝ) ^ 2 * (3 * q * (q + t)) =
          (3 * (1003 / 1000) ^ 2) * (q * (q + t))).le.trans
          ((mul_le_mul_of_nonneg_right hq2 (by positivity)).trans_eq (by ring)))
    have hpow : (q ^ n) ^ 2 * (q ^ (n ^ 2 - 1)) ^ 2 * q ^ 3 ≤
        q ^ (2 * n - 1) * q ^ (n ^ 2 - 1) * q ^ (n ^ 2 + n) := by
      simp only [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hq1 (by omega)
    have h1 := (mul_le_mul (pow_le_pow_left₀ hqbn1_nn hqbn1 2) (pow_le_pow_left₀ hA_T_nn hA_T_r 2)
      (by positivity) (by positivity)).trans_eq (by ring :
        ((1003 / 1000) * q ^ n) ^ 2 * ((q + t) * q ^ (n ^ 2 - 1)) ^ 2 =
          ((1003 / 1000) ^ 2 * (q + t) ^ 2) * ((q ^ n) ^ 2 * (q ^ (n ^ 2 - 1)) ^ 2))
    have h2 := ((h1.trans (mul_le_mul_of_nonneg_right hsq (by positivity))).trans_eq (by ring :
        ((1 / 1000) * (q + t) * q ^ 3) * ((q ^ n) ^ 2 * (q ^ (n ^ 2 - 1)) ^ 2) =
          (1 / 1000) * (q + t) * ((q ^ n) ^ 2 * (q ^ (n ^ 2 - 1)) ^ 2 * q ^ 3))).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))
    exact ((h2.trans_eq (by ring : _ = ((1 / 1000) * (q + t) * q ^ (2 * n - 1) * q ^ (n ^ 2 - 1)) *
      q ^ (n ^ 2 + n))).trans (mul_le_mul_of_nonneg_left hden_ge (by positivity))).trans_eq
      (by ring)
  have hexpB : q * (q ^ (n - 1)) ^ 2 = q ^ (2 * n - 1) := by
    rw [← pow_mul, ← pow_succ', show (n - 1) * 2 + 1 = 2 * n - 1 by omega]
  have htermB :
      q * qbn0 ^ 2 * A_T ≤ (1003 / 1000) ^ 2 * (q + t) * q ^ (2 * n - 1) * q ^ (n ^ 2 - 1) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hqbn0_sq (by positivity)) hA_T_r (by positivity)
      (by positivity)).trans_eq (by rw [← hexpB]; ring)
  have hRHS_ub : FlagCard ^ 2 ≤ (312 / 100) * m₅ * t * q ^ (2 * n ^ 2 + n - 2) := by
    have hexp1 :
        q ^ (n ^ 2 - n - 1) * (q ^ (2 * n - 1) * q ^ (n ^ 2 - 1)) = q ^ (2 * n ^ 2 + n - 3) := by
      rw [← pow_add, ← pow_add, show (n ^ 2 - n - 1) + ((2 * n - 1) + (n ^ 2 - 1)) =
        2 * n ^ 2 + n - 3 by omega]
    have hprod1 : FlagCard ^ 2 ≤ (302 / 100 * ((1 / 1000) + (1003 / 1000) ^ 2)) *
        (m₅ * (q + t) * q ^ (2 * n ^ 2 + n - 3)) := (hcs.trans (mul_le_mul hS_r
      (add_le_add htermA htermB) (by positivity) (by positivity))).trans_eq (by rw [← hexp1]; ring)
    have h2 : FlagCard ^ 2 ≤ (302 / 100 * ((1 / 1000) + (1003 / 1000) ^ 2)) *
        ((1001 / 1000) * (m₅ * t * q ^ (2 * n ^ 2 + n - 2))) :=
      hprod1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith only [hq9, ht_lb] : q + t ≤ (1001 / 1000) * q * t)
          hm5_pos.le) (by positivity)) (by norm_num)).trans_eq (by
          rw [show 2 * n ^ 2 + n - 2 = (2 * n ^ 2 + n - 3) + 1 by omega, pow_succ]; ring))
    nlinarith only [h2, show (0 : ℝ) ≤ m₅ * t * q ^ (2 * n ^ 2 + n - 2) by positivity]
  have hpos_m : 0 < m₅ * t * q ^ (2 * n ^ 2 + n - 2) := by positivity
  set a := (995 / 1000) * t * q ^ (n ^ 2 + n - 1); set b := (997 / 1000) * m₅ * q ^ (n ^ 2 - 1)
  have h4ab : (396 / 100) * m₅ * t * q ^ (2 * n ^ 2 + n - 2) ≤ 4 * a * b := by
    rw [show 4 * a * b = (4 * (995 / 1000) * (997 / 1000)) * (m₅ * t * (q ^ (n ^ 2 + n - 1) *
      q ^ (n ^ 2 - 1))) by dsimp [a, b]; ring, ← pow_add, show (n ^ 2 + n - 1) + (n ^ 2 - 1) =
      2 * n ^ 2 + n - 2 by omega]; nlinarith only [hpos_m]
  linarith only [h4ab, sq_nonneg (a - b), show (a + b) ^ 2 - 4 * a * b = (a - b) ^ 2 by ring,
    pow_le_pow_left₀ (by positivity) hL_lb 2, hRHS_ub, hpos_m]

private lemma dense_ambient_contradiction {n C m₅ m_other : ℕ} (hn : 3 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) (hq9 : 1000000000 ≤ Nat.card F)
    (hqC : 100000 * (C + 1) ≤ Nat.card F) {Pset ℒ 𝒮 : Set (Submodule F V)}
    (hPset : ∀ P ∈ Pset, Module.finrank F P = 1)
    (hPset_hi : Nat.card Pset ≤ qBinom (Nat.card F) (n + 2) 1 - (Nat.card F + 1))
    {S₀ : Submodule F V} (hS₀ : Module.finrank F S₀ = n + 2)
    (hS₀_dense : 4 * qBinom (Nat.card F) (n + 2) 1 ≤
      5 * Nat.card {P : Submodule F V // P ∈ Pset ∧ P ≤ S₀})
    (h𝒜_le : Nat.card {A : Submodule F V //
      Module.finrank F A = n ∧ ∀ P ∈ Pset, ¬ P ≤ A} ≤ 2 * Nat.card F ^ (n ^ 2))
    (hℒ : ∀ L ∈ ℒ, Module.finrank F L = 2 ∧ L ≤ S₀)
    (h𝒮 : ∀ B ∈ 𝒮, Module.finrank F B = n + 1)
    (h𝒮_card : Nat.card 𝒮 ≤ m₅ * ihringerBBSBound n (Nat.card F))
    (hℒ_m₅ : Nat.card ℒ + m₅ + Nat.card {R : Submodule F V //
      Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ Pset} ≤ qBinom (Nat.card F) (n + 2) 1)
    (hm_other : m_other + Nat.card F + 1 ≤
      Nat.card {R : Submodule F V // Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ Pset})
    (hcover : Nat.card {f : Flag F V n //
        (∀ P ∈ Pset, ¬ P ≤ f.lower) ∧ f.lower ⊓ S₀ ∈
          {R : Submodule F V | Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ Pset} ∧
        Module.finrank F ↥(f.upper ⊓ S₀) = 2 ∧ f.upper ⊓ S₀ ∉ ℒ ∧ f.upper ∉ 𝒮} ≤
        Nat.card {p : {R : Submodule F V // Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ Pset} ×
          {M : Submodule F V // Module.finrank F M = 2 ∧ M ≤ S₀} // p.1.1 ≤ p.2.1 ∧ p.2.1 ∉ ℒ} *
          ((Nat.card F + 1) * (2 * Nat.card F ^ (n ^ 2 - n))) +
          m_other * max (qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n)
            (C * Nat.card F ^ (n ^ 2 + n - 2))) : False := by
  have : Finite V := Module.finite_of_finite F; set q := Nat.card F
  let 𝒯 : Set (Submodule F V) := {R | Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ Pset}
  set k_out := Nat.card {P : Submodule F V // P ∈ Pset ∧ ¬ P ≤ S₀}
  change Nat.card Pset ≤ qBinom q (n + 2) 1 - (q + 1) at hPset_hi
  change 4 * qBinom q (n + 2) 1 ≤
    5 * Nat.card {P : Submodule F V // P ∈ Pset ∧ P ≤ S₀} at hS₀_dense
  change Nat.card ℒ + m₅ + Nat.card 𝒯 ≤ qBinom q (n + 2) 1 at hℒ_m₅
  change m_other + q + 1 ≤ Nat.card 𝒯 at hm_other; obtain ⟨_, _, _⟩ := exp_n2_ge hn
  have hS₀_pts := natCard_subspace_points_split hS₀ Pset hPset
  change Nat.card {P : Submodule F V // P ∈ Pset ∧ P ≤ S₀} + Nat.card 𝒯 =
    qBinom q (n + 2) 1 at hS₀_pts
  have hP_split : Nat.card {P : Submodule F V // P ∈ Pset ∧ P ≤ S₀} + k_out = Nat.card Pset := by
    let e (Q : Submodule F V → Prop) :
        {P : Submodule F V // P ∈ Pset ∧ Q P} ≃ {P : ↥Pset // Q P.1} :=
      ⟨fun P ↦ ⟨⟨P.1, P.2.1⟩, P.2.2⟩, fun P ↦ ⟨P.1.1, P.1.2, P.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    simpa [k_out, Nat.card_congr (e _)] using natCard_split (fun P : ↥Pset ↦ P.1 ≤ S₀)
  have hqbin_ge : q + 1 ≤ qBinom q (n + 2) 1 := by
    rw [← qBinom_two_one q, qBinom_one_right, qBinom_one_right]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hk_le_T : k_out + q + 1 ≤ Nat.card 𝒯 := by omega
  have hq9_r : (1000000000 : ℝ) ≤ q := by exact_mod_cast hq9
  have ⟨hq1, hq1000⟩ : (1 : ℝ) ≤ q ∧ 1000 ≤ q := ⟨by linarith, by omega⟩
  have hT_crude : (Nat.card 𝒯 : ℝ) ≤ (21 / 100 : ℝ) * (q : ℝ) ^ (n + 1) := by
    have hqb := qBinom_real_le_mul_pow_of_ge (q := q) (m := n + 2) (r := 1) hq1000 (by omega)
    rw [one_mul, show n + 2 - 1 = n + 1 by omega] at hqb
    have h5T : 5 * (Nat.card 𝒯 : ℝ) ≤ qBinom (q : ℝ) (n + 2) 1 := by
      simpa [qBinom_natCast] using
        Nat.cast_le (α := ℝ).mpr (by omega : 5 * Nat.card 𝒯 ≤ qBinom q (n + 2) 1)
    linarith
  have hk_mul_crude : (k_out : ℝ) * (q : ℝ) ^ (n ^ 2 - n - 2) ≤
      (21 / 100 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) := by
    rw [show n ^ 2 - 1 = (n + 1) + (n ^ 2 - n - 2) by omega, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α := ℝ).mpr (by omega : k_out ≤ Nat.card 𝒯)).trans hT_crude) (by positivity)
  have hk_nat_le : k_out * q ^ (n ^ 2 - n - 2) ≤ q ^ (n ^ 2 - 1) := by
    exact_mod_cast (by push_cast; linarith [show (0 : ℝ) ≤ (q : ℝ) ^ (n ^ 2 - 1) by positivity] :
      ((k_out * q ^ (n ^ 2 - n - 2) : ℕ) : ℝ) ≤ ((q ^ (n ^ 2 - 1) : ℕ) : ℝ))
  have hdense_lb :=
    natCard_avoiding_points_ge_of_dense_ambient hV (by omega : 2 ≤ n) Pset hPset S₀ hS₀
  have hT_hi : Nat.card 𝒯 ≤ 3 * q := by
    have h0 : ((Nat.card 𝒯 * (q ^ (n ^ 2 - 1) - k_out * q ^ (n ^ 2 - n - 2)) : ℕ) : ℝ) ≤
        ((2 * q ^ (n ^ 2) : ℕ) : ℝ) := by exact_mod_cast hdense_lb.1.trans (hdense_lb.2.trans h𝒜_le)
    rw [Nat.cast_mul, Nat.cast_sub hk_nat_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h0
    have h79 : (Nat.card 𝒯 : ℝ) * ((79 / 100 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1)) ≤
        2 * q * (q : ℝ) ^ (n ^ 2 - 1) := by
      rw [mul_assoc, ← pow_succ', show n ^ 2 - 1 + 1 = n ^ 2 by omega]
      exact le_trans (by gcongr; linarith) h0
    have : (0 : ℝ) < (q : ℝ) ^ (n ^ 2 - 1) := by positivity
    exact_mod_cast (by nlinarith : (Nat.card 𝒯 : ℝ) ≤ 3 * q)
  have h999_diff : (999 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) ≤
      ((q ^ (n ^ 2 - 1) - k_out * q ^ (n ^ 2 - n - 2) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_nat_le]; push_cast
    have hk_r : (k_out : ℝ) ≤ (1 / 1000 : ℝ) * (q : ℝ) ^ 2 :=
      (Nat.cast_le (α := ℝ).mpr (by omega : k_out ≤ 3 * q)).trans
        (by push_cast; nlinarith only [hq9_r])
    have hpow := pow_le_pow_right₀ hq1 (by omega : n ^ 2 - n ≤ n ^ 2 - 1)
    have hsub : (k_out : ℝ) * (q : ℝ) ^ (n ^ 2 - n - 2) ≤ (1 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) :=
      (mul_le_mul_of_nonneg_right hk_r (by positivity)).trans
        (by rw [mul_assoc, ← pow_add, show 2 + (n ^ 2 - n - 2) = n ^ 2 - n by omega]; gcongr)
    linarith
  let GoodPairs := {p : ↥𝒯 × {M : Submodule F V // Module.finrank F M = 2 ∧ M ≤ S₀} //
    p.1.1 ≤ p.2.1 ∧ p.2.1 ∉ ℒ}
  let Target₂ := {f : Flag F V n // (∀ P ∈ Pset, ¬ P ≤ f.lower) ∧ f.lower ⊓ S₀ ∈ 𝒯 ∧
    Module.finrank F ↥(f.upper ⊓ S₀) = 2 ∧ f.upper ⊓ S₀ ∉ ℒ}
  let 𝒜_𝒯 : Set (Submodule F V) := {A | Module.finrank F A = n ∧ (∀ P ∈ Pset, ¬ P ≤ A) ∧ A ⊓ S₀ ∈ 𝒯}
  set t := Nat.card 𝒯 - q; have ⟨ht_pos, hT_eq⟩ : 1 ≤ t ∧ Nat.card 𝒯 = q + t := ⟨by omega, by omega⟩
  have hgp_lb : (999 / 1000 : ℝ) * (t : ℝ) * (q : ℝ) ^ n + (m₅ : ℝ) ≤ Nat.card GoodPairs := by
    have hhorner := qBinom_one_right_succ' q (n + 1)
    have hT_sq : Nat.card 𝒯 * Nat.card 𝒯 ≤ 9 * q ^ 2 := by
      simpa [show 9 * q ^ 2 = (3 * q) * (3 * q) by ring] using Nat.mul_le_mul hT_hi hT_hi
    have hlm : Nat.card ℒ + m₅ ≤ q * qBinom q (n + 1) 1 := by
      change qBinom q (n + 2) 1 = q * qBinom q (n + 1) 1 + 1 at hhorner; omega
    have hcast : (t : ℝ) * (q : ℝ) ^ n + m₅ ≤ (Nat.card GoodPairs : ℝ) + 9 * (q : ℝ) ^ 2 := by
      exact_mod_cast Nat.add_le_add_iff_left.mp <| calc
        Nat.card ℒ + (t * q ^ n + m₅) = t * q ^ n + (Nat.card ℒ + m₅) := by ring
        _ ≤ t * qBinom q (n + 1) 1 + q * qBinom q (n + 1) 1 :=
            Nat.add_le_add (Nat.mul_le_mul_left t (pow_le_qBinom_one_right q n)) hlm
        _ = Nat.card 𝒯 * qBinom q (n + 1) 1 := by rw [hT_eq]; ring
        _ ≤ Nat.card GoodPairs + Nat.card ℒ + Nat.card 𝒯 * Nat.card 𝒯 :=
            natCard_goodPointLinePairs_ge hS₀ 𝒯 (fun _ hR ↦ ⟨hR.1, hR.2.1⟩) ℒ hℒ
        _ ≤ Nat.card ℒ + (Nat.card GoodPairs + 9 * q ^ 2) := by
            rw [add_comm (Nat.card GoodPairs), add_assoc]
            exact Nat.add_le_add_left (Nat.add_le_add_left hT_sq _) _
    have h9q2 : 9 * (q : ℝ) ^ 2 ≤ (1 / 1000 : ℝ) * t * (q : ℝ) ^ n :=
      ((mul_le_mul_of_nonneg_right (by nlinarith only [hq9_r, (by exact_mod_cast ht_pos :
          (1 : ℝ) ≤ t)] : (9 : ℝ) ≤ (1 / 1000 : ℝ) * t * q) (by positivity)).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hn) (by positivity))
    linarith only [hcast, h9q2]
  let proj : Target₂ → GoodPairs := fun f ↦ ⟨(⟨f.1.lower ⊓ S₀, f.2.2.1⟩,
    ⟨f.1.upper ⊓ S₀, f.2.2.2.1, inf_le_right⟩), inf_le_inf_right S₀ f.1.lower_le_upper, f.2.2.2.2⟩
  have hT2_lb : (Nat.card GoodPairs : ℝ) * ((999 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1)) ≤
      Nat.card Target₂ := (mul_le_mul_of_nonneg_left h999_diff (by positivity)).trans (by
    exact_mod_cast mul_le_natCard_of_fiber_ge proj fun p ↦ (natCard_flag_inter_subspace_line_ge hV
      (by omega : 2 ≤ n) Pset hPset hS₀ p.2.1 p.1.2.2.2 p.1.1.2.1 p.1.2.2.1 p.1.1.2.2.2).trans_eq
      (Nat.card_congr ⟨fun f ↦ ⟨⟨f.1, f.2.1, f.2.2.1.symm ▸ p.1.1.2, f.2.2.2.symm ▸ p.1.2.2.1,
            f.2.2.2.symm ▸ p.2.2⟩,
          Subtype.ext (Prod.ext (Subtype.ext f.2.2.1) (Subtype.ext f.2.2.2))⟩,
          fun f ↦ ⟨f.1.1, f.1.2.1, congrArg (fun x : GoodPairs ↦ x.1.1.1) f.2,
            congrArg (fun x : GoodPairs ↦ x.1.2.1) f.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩))
  have hsplit_cover : (Nat.card Target₂ : ℝ) ≤
      (Nat.card {f : Flag F V n // f.lower ∈ 𝒜_𝒯 ∧ f.upper ∈ 𝒮} : ℝ) +
      ((Nat.card GoodPairs : ℝ) * (((q : ℝ) + 1) * (2 * (q : ℝ) ^ (n ^ 2 - n))) +
        (m_other : ℝ) * max (((qBinom q (2 * n - 1) n : ℕ) : ℝ) * (q : ℝ) ^ n)
          ((C : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 2))) := by
    have hin_le : Nat.card {f : Target₂ // f.1.upper ∈ 𝒮} ≤
        Nat.card {f : Flag F V n // f.lower ∈ 𝒜_𝒯 ∧ f.upper ∈ 𝒮} :=
      Nat.card_le_card_of_injective (fun f ↦ (⟨f.1.1, ⟨f.1.1.finrank_lower, f.1.2.1, f.1.2.2.1⟩,
        f.2⟩ : {f : Flag F V n // f.lower ∈ 𝒜_𝒯 ∧ f.upper ∈ 𝒮}))
        fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (·.1) e))
    have hnot : Nat.card {f : Target₂ // f.1.upper ∉ 𝒮} = Nat.card
        {f : Flag F V n // (∀ P ∈ Pset, ¬ P ≤ f.lower) ∧ f.lower ⊓ S₀ ∈ 𝒯 ∧
          Module.finrank F ↥(f.upper ⊓ S₀) = 2 ∧ f.upper ⊓ S₀ ∉ ℒ ∧ f.upper ∉ 𝒮} :=
      Nat.card_congr ⟨fun f ↦ ⟨f.1.1, f.1.2.1, f.1.2.2.1, f.1.2.2.2.1, f.1.2.2.2.2, f.2⟩,
        fun f ↦ ⟨⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1⟩, f.2.2.2.2.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact_mod_cast (natCard_split (fun f : Target₂ ↦ f.1.upper ∈ 𝒮)).symm.trans_le
      (Nat.add_le_add hin_le (hnot ▸ hcover))
  have hq_sub_le : ((q : ℝ) + 1) * (2 * (q : ℝ) ^ (n ^ 2 - n)) ≤
      (1 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) := by
    have hpow := pow_le_pow_right₀ hq1 (by omega : n ^ 2 - n + 2 ≤ n ^ 2 - 1); rw [pow_add] at hpow
    have hq2 : 2 * ((q : ℝ) + 1) ≤ (1 / 1000 : ℝ) * (q : ℝ) ^ 2 := by nlinarith only [hq9_r]
    exact (by nlinarith only [hq2, show 0 ≤ (q : ℝ) ^ (n ^ 2 - n) by positivity] :
      ((q : ℝ) + 1) * (2 * (q : ℝ) ^ (n ^ 2 - n)) ≤
        (1 / 1000 : ℝ) * ((q : ℝ) ^ (n ^ 2 - n) * (q : ℝ) ^ 2)).trans (by gcongr)
  have hmax_le : max (((qBinom q (2 * n - 1) n : ℕ) : ℝ) * (q : ℝ) ^ n)
      ((C : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 2)) ≤ (1 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 1) := by
    refine max_le ?_ ?_
    · refine ((qBinom_2n_sub1_mul_pow_le hn hq1000).trans ?_).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq1 (by omega : n ^ 2 + 1 ≤ n ^ 2 + n - 1)) (by norm_num))
      simpa [pow_succ', mul_assoc, mul_comm ((q : ℝ) ^ (n ^ 2))] using mul_le_mul_of_nonneg_right
        (by linarith : (1003 / 1000 : ℝ) ≤ (1 / 1000 : ℝ) * q)
        (by positivity : 0 ≤ (q : ℝ) ^ (n ^ 2))
    · have hC_r : (C : ℝ) ≤ (1 / 1000 : ℝ) * q := by
        linarith [(by exact_mod_cast hqC : (100000 : ℝ) * ((C : ℝ) + 1) ≤ q)]
      rw [show n ^ 2 + n - 1 = (n ^ 2 + n - 2) + 1 by omega, pow_succ]
      exact (mul_le_mul_of_nonneg_right hC_r (by positivity)).trans_eq (by ring)
  have hgp_prod : (997 / 1000 : ℝ) * (t : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 1) +
      (997 / 1000 : ℝ) * (m₅ : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) ≤
      (Nat.card GoodPairs : ℝ) * ((998 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1)) := by
    have hmul := mul_le_mul_of_nonneg_right hgp_lb
      (by positivity : 0 ≤ (998 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1))
    have hrew : ((999 / 1000 : ℝ) * t * (q : ℝ) ^ n + m₅) *
          ((998 / 1000 : ℝ) * (q : ℝ) ^ (n ^ 2 - 1)) =
        (999 / 1000 * (998 / 1000) : ℝ) * (t * (q : ℝ) ^ (n ^ 2 + n - 1)) +
          (998 / 1000 : ℝ) * (m₅ * (q : ℝ) ^ (n ^ 2 - 1)) := by
      rw [← show (q : ℝ) ^ n * (q : ℝ) ^ (n ^ 2 - 1) = (q : ℝ) ^ (n ^ 2 + n - 1) by
        rw [← pow_add, show n + (n ^ 2 - 1) = n ^ 2 + n - 1 by omega]]; ring
    linarith only [hmul, hrew, show 0 ≤ (t : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 1) by positivity,
      show 0 ≤ (m₅ : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) by positivity]
  have hm_other_ub : (m_other : ℝ) * max (((qBinom q (2 * n - 1) n : ℕ) : ℝ) * (q : ℝ) ^ n)
      ((C : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 2)) ≤ (1 / 1000 : ℝ) * t * (q : ℝ) ^ (n ^ 2 + n - 1) := by
    simpa [mul_assoc, mul_left_comm] using mul_le_mul
      (by exact_mod_cast (by omega : m_other ≤ t) : (m_other : ℝ) ≤ t)
      hmax_le (by positivity) (by positivity)
  have hLHS_lb : (995 / 1000 : ℝ) * (t : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 1) +
      (997 / 1000 : ℝ) * (m₅ : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) ≤
      (Nat.card {f : Flag F V n // f.lower ∈ 𝒜_𝒯 ∧ f.upper ∈ 𝒮} : ℝ) :=
    by linarith only [hT2_lb, hsplit_cover, hgp_prod, hm_other_ub,
      mul_le_mul_of_nonneg_left hq_sub_le (by positivity : 0 ≤ (Nat.card GoodPairs : ℝ)),
      show 0 ≤ (t : ℝ) * (q : ℝ) ^ (n ^ 2 + n - 1) by positivity]
  have hcs := natCard_flag_pairs_in_sliceSet_le hV (𝒜 := 𝒜_𝒯) (fun _ hA ↦ hA.1) h𝒮
  rcases Nat.eq_zero_or_pos m₅ with rfl | hm5_pos
  · have hS0 : Nat.card 𝒮 ≤ 0 := by simpa using h𝒮_card
    rw [Nat.le_zero.mp hS0, Nat.cast_zero, zero_mul] at hcs
    have hL_pos : 0 < (995 / 1000 : ℝ) * t * (q : ℝ) ^ (n ^ 2 + n - 1) +
        (997 / 1000 : ℝ) * ((0 : ℕ) : ℝ) * (q : ℝ) ^ (n ^ 2 - 1) := by
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact mul_pos (mul_pos (by norm_num) (by exact_mod_cast ht_pos)) (pow_pos (by linarith) _)
    linarith only [hcs, pow_le_pow_left₀ hL_pos.le hLHS_lb 2, sq_pos_of_pos hL_pos]
  · have hA_T_le : Nat.card 𝒜_𝒯 ≤ Nat.card 𝒯 * q ^ (n ^ 2 - 1) :=
      natCard_le_mul_of_fiber_le (fun A : ↥𝒜_𝒯 ↦ (⟨A.1 ⊓ S₀, A.2.2.2⟩ : ↥𝒯)) fun R ↦ by
        rw [← natCard_avoiding_subspace_inter_eq_point hV (by omega : 2 ≤ n) hS₀ R.2.2.1 R.2.1]
        exact Nat.card_le_card_of_injective (fun A ↦ (⟨A.1.1, A.1.2.1, congrArg Subtype.val A.2⟩ :
          {A : Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ = R.1})) fun _ _ e ↦
          Subtype.ext (Subtype.ext (congrArg (·.1) e))
    have hA_T_r : (Nat.card 𝒜_𝒯 : ℝ) ≤ ((q : ℝ) + t) * (q : ℝ) ^ (n ^ 2 - 1) := by
      simpa [hT_eq] using Nat.cast_le (α := ℝ).mpr hA_T_le
    have hS_r : (Nat.card 𝒮 : ℝ) ≤ (302 / 100 : ℝ) * m₅ * (q : ℝ) ^ (n ^ 2 - n - 1) :=
      ((by exact_mod_cast h𝒮_card : (Nat.card 𝒮 : ℝ) ≤ m₅ * ihringerBBSBound n q).trans
        (mul_le_mul_of_nonneg_left (ihringerBBSBound_le_mul_pow_of_ge hn hq1000)
          (by positivity))).trans_eq (by ring)
    have hqb1 : qBinom (q : ℝ) (n + 1) 1 ≤ (1003 / 1000 : ℝ) * (q : ℝ) ^ n := by
      simpa [one_mul, Nat.add_sub_cancel] using
        qBinom_real_le_mul_pow_of_ge (q := q) (m := n + 1) (r := 1) hq1000 (by omega)
    have hden_ge := qBinom_2n1_ge_pow hn (by omega : 2 ≤ q)
    exact denseAmbient_slice_arith hn hq9_r (by exact_mod_cast ht_pos)
      (by exact_mod_cast hm5_pos) hLHS_lb hcs hS_r hA_T_r
      (by have hT : (Nat.card 𝒯 : ℝ) ≤ 3 * q := by exact_mod_cast hT_hi
          rwa [hT_eq, Nat.cast_add] at hT) hqb1 (qBinom_n_one_le hn hq1000) hden_ge
      (lt_of_lt_of_le (by positivity) hden_ge) (qBinom_nonneg (by positivity) _ _)
      (qBinom_nonneg (by positivity) _ _) (by positivity)

end DenseAmbientElimination

end ProjectiveFlag

/-! ### 5. Stabilized Maximal Cocliques -/

namespace Submodule

/-- Structural stability predicate for cocliques $\mathcal{F}$ of the central $(n, n + 1)$-subspace
flag Kneser graph in a $(2n + 1)$-dimensional vector space over a division ring $F$ of cardinality
$q = \mathrm{Nat.card}\,F$. -/
@[expose] def IsFlagCocliqueStabilized {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (n C : ℕ) (ℱ : Set (_root_.Submodule.SubspaceFlag F V n (n + 1))) : Prop :=
  (∃ P : _root_.Submodule F V, Module.finrank F P = 1 ∧
      (∀ f : _root_.Submodule.SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ) ∧
      ((∃ H : _root_.Submodule F V, Module.finrank F H = 2 * n ∧ P ≤ H ∧
          ∀ f ∈ ℱ, ¬ P ≤ f.lower → P ≤ f.upper ∧ f.upper ≤ H) ∨
        (∃ L : _root_.Submodule F V, Module.finrank F L = 2 ∧ P ≤ L ∧
          ∀ f ∈ ℱ, ¬ P ≤ f.lower → L ≤ f.upper) ∨
        Nat.card {B : _root_.Submodule F V //
            Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ, ¬ P ≤ f.lower ∧ f.upper = B} ≤
          ihringerBBSBound n (Nat.card F))) ∨
    (∃ H : _root_.Submodule F V, Module.finrank F H = 2 * n ∧
        (∀ f : _root_.Submodule.SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ) ∧
        Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
            f ∈ ℱ ∧ ¬ f.upper ≤ H} ≤
          max (qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n)
            (ihringerBBSBound n (Nat.card F) * Nat.card F ^ n)) ∨
    Nat.card ℱ ≤ C * Nat.card F ^ (n ^ 2 + n - 2)

/-- Characterization of `PaperLib.Submodule.IsFlagCocliqueStabilized`. -/
theorem isFlagCocliqueStabilized_iff {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {n C : ℕ} {ℱ : Set (_root_.Submodule.SubspaceFlag F V n (n + 1))} :
    IsFlagCocliqueStabilized n C ℱ ↔
      (∃ P : _root_.Submodule F V, Module.finrank F P = 1 ∧
          (∀ f : _root_.Submodule.SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ) ∧
          ((∃ H : _root_.Submodule F V, Module.finrank F H = 2 * n ∧ P ≤ H ∧
              ∀ f ∈ ℱ, ¬ P ≤ f.lower → P ≤ f.upper ∧ f.upper ≤ H) ∨
            (∃ L : _root_.Submodule F V, Module.finrank F L = 2 ∧ P ≤ L ∧
              ∀ f ∈ ℱ, ¬ P ≤ f.lower → L ≤ f.upper) ∨
            Nat.card {B : _root_.Submodule F V // Module.finrank F B = n + 1 ∧
                ∃ f ∈ ℱ, ¬ P ≤ f.lower ∧ f.upper = B} ≤ ihringerBBSBound n (Nat.card F))) ∨
        (∃ H : _root_.Submodule F V, Module.finrank F H = 2 * n ∧
            (∀ f : _root_.Submodule.SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ) ∧
            Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) // f ∈ ℱ ∧ ¬ f.upper ≤ H} ≤
              max (qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n)
                (ihringerBBSBound n (Nat.card F) * Nat.card F ^ n)) ∨
        Nat.card ℱ ≤ C * Nat.card F ^ (n ^ 2 + n - 2) := Iff.rfl

private example {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {n C : ℕ}
    {P : _root_.Submodule F V} (hP : Module.finrank F P = 1) :
    IsFlagCocliqueStabilized n C {f | P ≤ f.lower} := by
  have : IsEmpty {B : _root_.Submodule F V // Module.finrank F B = n + 1 ∧ ∃ f ∈
    {f : _root_.Submodule.SubspaceFlag F V n (n + 1) | P ≤ f.lower}, ¬ P ≤ f.lower ∧ f.upper = B} :=
    ⟨fun ⟨_, _, _, hf, hnot, _⟩ ↦ hnot hf⟩
  exact Or.inl ⟨P, hP, fun _ hf ↦ hf, Or.inr (Or.inr <| by simp)⟩

end Submodule

/-! ### 6. Chromatic Number from Coclique Stability -/

namespace SimpleGraph

section ChromaticFromStability

section ChromaticAux

open _root_.Submodule (SubspaceFlag)
open _root_.SimpleGraph (subspaceFlagKneserGraph)
open ProjectiveFlag
  (natCard_sub_le natCard_subtype_le_of_proj natCard_sigma_le_mul natCard_le_mul_of_fiber_le)

private noncomputable def orElim {A B : Prop} {α : Type*} (h : A ∨ B) (f : A → α) (g : B → α) :
    α := by
  classical
  exact if ha : A then f ha else g (h.resolve_left ha)

private lemma natCard_exists_le {ι α : Type*} [Finite ι] {P : ι → Prop}
    {f : ι → α} {Q : Set α} (hQ : ∀ a ∈ Q, ∃ i, P i ∧ f i = a) :
    Nat.card Q ≤ Nat.card {i // P i} :=
  Nat.card_le_card_of_injective
    (fun a ↦ (⟨(hQ a.1 a.2).choose, (hQ a.1 a.2).choose_spec.1⟩ : {i // P i}))
    fun a b h ↦ Subtype.ext ((hQ a.1 a.2).choose_spec.2.symm.trans
      ((congrArg (fun x : {i // P i} ↦ f x.1) h).trans (hQ b.1 b.2).choose_spec.2))

private inductive StabKind {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (n C : ℕ) (ℱ : Set (SubspaceFlag F V n (n + 1))) where
  | pointHyp (P H : _root_.Submodule F V) (hP : Module.finrank F P = 1)
      (hH : Module.finrank F H = 2 * n) (hPH : P ≤ H)
      (hmem : ∀ f : SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ)
      (hextra : ∀ f ∈ ℱ, ¬ P ≤ f.lower → P ≤ f.upper ∧ f.upper ≤ H)
  | pointLine (P L : _root_.Submodule F V) (hP : Module.finrank F P = 1)
      (hL : Module.finrank F L = 2) (hPL : P ≤ L)
      (hmem : ∀ f : SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ)
      (hextra : ∀ f ∈ ℱ, ¬ P ≤ f.lower → L ≤ f.upper)
  | pointBBS (P : _root_.Submodule F V) (hP : Module.finrank F P = 1)
      (hmem : ∀ f : SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ)
      (hbad : Nat.card {B : _root_.Submodule F V //
          Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ, ¬ P ≤ f.lower ∧ f.upper = B} ≤
        ihringerBBSBound n (Nat.card F))
  | hyp (H : _root_.Submodule F V) (hH : Module.finrank F H = 2 * n)
      (hmem : ∀ f : SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ)
      (hextra : Nat.card {f : SubspaceFlag F V n (n + 1) // f ∈ ℱ ∧ ¬ f.upper ≤ H} ≤
        max (qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n)
          (ihringerBBSBound n (Nat.card F) * Nat.card F ^ n))
  | small (hcard : Nat.card ℱ ≤ C * Nat.card F ^ (n ^ 2 + n - 2))

section StabKindAux

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {n C : ℕ}
  {ℱ : Set (SubspaceFlag F V n (n + 1))}

private noncomputable def StabKind.ofStabilized
    (h : PaperLib.Submodule.IsFlagCocliqueStabilized n C ℱ) : StabKind n C ℱ :=
  orElim h (fun hP ↦ let P := hP.choose; let s := hP.choose_spec
    orElim s.2.2 (fun hPH ↦ .pointHyp P hPH.choose s.1 hPH.choose_spec.1 hPH.choose_spec.2.1
      s.2.1 hPH.choose_spec.2.2) fun h2 ↦
    orElim h2 (fun hPL ↦ .pointLine P hPL.choose s.1 hPL.choose_spec.1 hPL.choose_spec.2.1
      s.2.1 hPL.choose_spec.2.2) fun hbad ↦ .pointBBS P s.1 s.2.1 hbad) fun h2 ↦
  orElim h2 (fun hH ↦ .hyp hH.choose hH.choose_spec.1 hH.choose_spec.2.1 hH.choose_spec.2.2) .small

private def StabKind.isTypeP : StabKind n C ℱ → Bool
  | .pointHyp .. | .pointLine .. | .pointBBS .. => true | _ => false
private def StabKind.isTypeH : StabKind n C ℱ → Bool | .hyp .. => true | _ => false
private def StabKind.isTypeS : StabKind n C ℱ → Bool | .small .. => true | _ => false
private def StabKind.isPointLine : StabKind n C ℱ → Bool | .pointLine .. => true | _ => false
private def StabKind.isPointBBS : StabKind n C ℱ → Bool | .pointBBS .. => true | _ => false
private def StabKind.point : StabKind n C ℱ → _root_.Submodule F V
  | .pointHyp P .. | .pointLine P .. | .pointBBS P .. => P | _ => ⊥
private def StabKind.hyperplane : StabKind n C ℱ → _root_.Submodule F V | .hyp H .. => H | _ => ⊤
private def StabKind.line : StabKind n C ℱ → _root_.Submodule F V
  | .pointLine _ L .. => L | _ => ⊥

private lemma StabKind.partition_types (k : StabKind n C ℱ) :
    (k.isTypeP ∧ ¬ k.isTypeH ∧ ¬ k.isTypeS) ∨ (¬ k.isTypeP ∧ k.isTypeH ∧ ¬ k.isTypeS) ∨
      (¬ k.isTypeP ∧ ¬ k.isTypeH ∧ k.isTypeS) := by
  cases k <;> simp [StabKind.isTypeP, StabKind.isTypeH, StabKind.isTypeS]

private lemma StabKind.point_spec (k : StabKind n C ℱ) (hk : k.isTypeP) :
    Module.finrank F k.point = 1 ∧ ∀ f : SubspaceFlag F V n (n + 1), k.point ≤ f.lower → f ∈ ℱ := by
  cases k with
  | pointHyp _ _ hP _ _ hmem _ | pointLine _ _ hP _ _ hmem _
  | pointBBS _ hP hmem _ => exact ⟨hP, hmem⟩
  | _ => simp [StabKind.isTypeP] at hk

private lemma StabKind.hyperplane_spec (k : StabKind n C ℱ) (hk : k.isTypeH) :
    Module.finrank F k.hyperplane = 2 * n ∧
      ∀ f : SubspaceFlag F V n (n + 1), f.upper ≤ k.hyperplane → f ∈ ℱ := by
  cases k with | hyp _ hH hmem _ => exact ⟨hH, hmem⟩ | _ => simp [StabKind.isTypeH] at hk

private lemma StabKind.pointLine_spec (k : StabKind n C ℱ) (hk : k.isPointLine) :
    k.isTypeP ∧ ¬ k.isPointBBS ∧ Module.finrank F k.line = 2 ∧
      k.point ≤ k.line ∧ ∀ f ∈ ℱ, ¬ k.point ≤ f.lower → k.line ≤ f.upper := by
  cases k with
  | pointLine _ _ _ hL hPL _ hextra => exact ⟨rfl, Bool.false_ne_true, hL, hPL, hextra⟩
  | _ => simp [StabKind.isPointLine] at hk

private lemma StabKind.typeS_card_le (k : StabKind n C ℱ) (hkS : k.isTypeS) :
    Nat.card ℱ ≤ C * Nat.card F ^ (n ^ 2 + n - 2) := by
  cases k with | small hcard => exact hcard | _ => simp [StabKind.isTypeS] at hkS

private lemma StabKind.typeP_point_le (k : StabKind n C ℱ) (hkP : k.isTypeP)
    (hnot5 : ¬ k.isPointBBS) {S₀ M : _root_.Submodule F V} {f : SubspaceFlag F V n (n + 1)}
    (hf : f ∈ ℱ) (hnotP : ¬ k.point ≤ f.lower) (hPS₀ : k.point ≤ S₀) (hup : f.upper ⊓ S₀ = M) :
    k.point ≤ M := by
  cases k with
  | pointHyp _ _ _ _ _ _ hextra => exact hup ▸ le_inf (hextra f hf hnotP).1 hPS₀
  | pointLine _ _ _ _ hPL _ hextra => exact hup ▸ le_inf (hPL.trans (hextra f hf hnotP)) hPS₀
  | pointBBS => exact absurd rfl hnot5
  | _ => simp [StabKind.isTypeP] at hkP

end StabKindAux

private lemma point_le_upper_of_pointStar {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {P : _root_.Submodule F V}
    (hP : Module.finrank F P = 1) {ℱ : Set (SubspaceFlag F V n (n + 1))}
    (hℱ : (subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ)
    (hPmem : ∀ f : SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ)
    {f : SubspaceFlag F V n (n + 1)} (hf : f ∈ ℱ) : P ≤ f.upper := by
  by_contra hnot
  obtain ⟨A', hPA', hA', hdisj_fA'⟩ := _root_.Submodule.exists_le_and_finrank_eq_and_disjoint
    (_root_.Submodule.disjoint_of_finrank_eq_one_of_not_le hP hnot) (r := n)
    (by rw [hP]; exact hn) (by rw [f.finrank_upper, hV]; omega)
  obtain ⟨B', hA'B', hB', hdisj_fB'⟩ := _root_.Submodule.exists_le_and_finrank_eq_and_disjoint
    (hdisj_fA'.mono_left f.lower_le_upper) (r := n + 1) (by rw [hA']; exact Nat.le_succ n)
    (by rw [f.finrank_lower, hV]; omega)
  have hadj : (subspaceFlagKneserGraph F V n (n + 1)).Adj f ⟨A', B', hA', hB', hA'B'⟩ :=
    (_root_.SimpleGraph.subspaceFlagKneserGraph_adj_iff_disjoint hn).mpr ⟨hdisj_fB', hdisj_fA'.symm⟩
  exact hℱ hf (hPmem ⟨A', B', hA', hB', hA'B'⟩ hPA') hadj.ne hadj

private lemma isTypeP_of_pointStar {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n C : ℕ} (hn : 2 ≤ n) (hqC : C + 1 ≤ Nat.card F)
    (hV : Module.finrank F V = 2 * n + 1) {ℱ : Set (SubspaceFlag F V n (n + 1))}
    (hℱ : (subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ) {P : _root_.Submodule F V}
    (hP : Module.finrank F P = 1)
    (hPmem : ∀ f : SubspaceFlag F V n (n + 1), P ≤ f.lower → f ∈ ℱ)
    (k : StabKind n C ℱ) : k.isTypeP := by
  rcases k.partition_types with hP' | hH | hS
  · exact hP'.1
  · exact False.elim (ProjectiveFlag.pointStar_and_hyperplaneStar_not_isIndepSet hn hV hP
      (k.hyperplane_spec hH.2.1).1 ⟨hℱ, hPmem, (k.hyperplane_spec hH.2.1).2⟩)
  · have : Finite V := Module.finite_of_finite F
    have hsub := ProjectiveFlag.natCard_sub_le (Q := fun f ↦ f ∈ ℱ) hPmem
    have hcnt :=
      SubspaceFlag.natCard_le_lower P (r := n) (s := n + 1) (by rw [hP]; omega) (by omega)
    rw [hV, hP, show 2 * n + 1 - 1 = 2 * n by omega, Nat.add_sub_cancel] at hcnt
    have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
    have hexp : n * (2 * n - n) + (n - 1) * (n - (n - 1)) = n ^ 2 + n - 1 := by
      zify [show 1 ≤ n by omega, show n ≤ 2 * n by omega, show n - 1 ≤ n by omega,
        show 1 ≤ n ^ 2 + n by nlinarith]; ring
    have hpow : Nat.card F ^ (n ^ 2 + n - 1) ≤
        qBinom (Nat.card F) (2 * n) n * qBinom (Nat.card F) n (n - 1) := by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, ← hexp, pow_add, Nat.cast_mul]
      exact mul_le_mul (natCast_pow_mul_sub_le_qBinom hq2 (by omega))
        (natCast_pow_mul_sub_le_qBinom hq2 (by omega)) (by positivity) (by positivity)
    have hlt : C * Nat.card F ^ (n ^ 2 + n - 2) < Nat.card F ^ (n ^ 2 + n - 1) := by
      have : 2 ≤ n ^ 2 + n := by nlinarith
      rw [show n ^ 2 + n - 1 = (n ^ 2 + n - 2) + 1 by omega, pow_succ' (Nat.card F)]
      exact Nat.mul_lt_mul_of_pos_right (by omega : C < Nat.card F) (Nat.pow_pos (by omega))
    have hcard : Nat.card {f : SubspaceFlag F V n (n + 1) // f ∈ ℱ} ≤
        C * Nat.card F ^ (n ^ 2 + n - 2) := k.typeS_card_le hS.2.2
    rw [hcnt] at hsub; omega

private lemma dual_typeH_forces_typeP {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n C : ℕ} (hn : 2 ≤ n) (hqC : C + 1 ≤ Nat.card F)
    (hV : Module.finrank F V = 2 * n + 1) (hV' : Module.finrank F V = n + (n + 1))
    {ℱ : Set (SubspaceFlag F V n (n + 1))}
    (hℱ : (subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ)
    {H : _root_.Submodule F V} (hH : Module.finrank F H = 2 * n)
    (hHmem : ∀ f : SubspaceFlag F V n (n + 1), f.upper ≤ H → f ∈ ℱ)
    (kd : StabKind n C (SubspaceFlag.dual hV' '' ℱ)) : kd.isTypeP := by
  have hP' : Module.finrank F H.dualAnnihilator = 1 := by
    have := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq H; rw [hH, hV] at this; omega
  refine isTypeP_of_pointStar hn hqC (by rw [_root_.Subspace.dual_finrank_eq, hV])
    ((_root_.SimpleGraph.isIndepSet_image_dual_iff hV').mpr hℱ) hP'
    (fun g hg ↦ ⟨g.codual hV', hHmem (g.codual hV') ?_, SubspaceFlag.dual_codual hV' g⟩) kd
  rwa [SubspaceFlag.codual_upper, ← _root_.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    _root_.Subspace.dualCoannihilator_dualAnnihilator_eq]

private lemma typeP_of_dual_typeH {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n C : ℕ} (hn : 2 ≤ n) (hqC : C + 1 ≤ Nat.card F)
    (hV : Module.finrank F V = 2 * n + 1) (hV' : Module.finrank F V = n + (n + 1))
    {ℱ : Set (SubspaceFlag F V n (n + 1))}
    (hℱ : (subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ)
    {H' : _root_.Submodule F (Module.Dual F V)} (hH' : Module.finrank F H' = 2 * n)
    (hH'mem : ∀ g : SubspaceFlag F (Module.Dual F V) n (n + 1),
      g.upper ≤ H' → g ∈ SubspaceFlag.dual hV' '' ℱ)
    (k : StabKind n C ℱ) : k.isTypeP := by
  have hP : Module.finrank F H'.dualCoannihilator = 1 := by
    have := _root_.Subspace.finrank_add_finrank_dualCoannihilator_eq H'; rw [hH', hV] at this; omega
  refine isTypeP_of_pointStar hn hqC hV hℱ hP (fun f hf ↦ ?_) k
  obtain ⟨f', hf', heq⟩ : f.dual hV' ∈ SubspaceFlag.dual hV' '' ℱ := by
    refine hH'mem (f.dual hV') ?_
    rw [SubspaceFlag.dual_upper, ← _root_.Subspace.dualCoannihilator_dualAnnihilator_eq (W := H')]
    intro φ hφ; rw [_root_.Submodule.mem_dualAnnihilator] at hφ ⊢; exact fun x hx ↦ hφ x (hf hx)
  have hfeq := congrArg (SubspaceFlag.codual hV') heq
  rw [SubspaceFlag.codual_dual, SubspaceFlag.codual_dual] at hfeq; exact hfeq ▸ hf'

private lemma natCard_color_inter_avoiding_points_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n C : ℕ} (hn : 3 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {ℱ : Set (SubspaceFlag F V n (n + 1))}
    (hℱ : (subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ) (k : StabKind n C ℱ)
    (hkP : k.isTypeP) {Pset : Set (_root_.Submodule F V)} (hk_mem : k.point ∈ Pset)
    {Target : Set (SubspaceFlag F V n (n + 1))}
    (hTarget : ∀ f ∈ Target, ∀ P ∈ Pset, ¬ P ≤ f.lower) :
    Nat.card {f : SubspaceFlag F V n (n + 1) // f ∈ Target ∧ f ∈ ℱ} ≤
      max (qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n)
        (ihringerBBSBound n (Nat.card F) * Nat.card F ^ n) := by
  have : Finite V := Module.finite_of_finite F
  have hnotP : ∀ f ∈ Target, ¬ k.point ≤ f.lower := fun f hf ↦ hTarget f hf k.point hk_mem
  cases k with
  | pointHyp P H hP hH hPH _ hextra =>
    exact (natCard_sub_le fun f hf ↦ ⟨hnotP f hf.1, hextra f hf.2 (hnotP f hf.1)⟩).trans
      ((ProjectiveFlag.natCard_extra_case3_le (by omega) hP hH hPH).trans (le_max_left _ _))
  | pointLine P L hP hL hPL _ hextra =>
    have h4 := ProjectiveFlag.natCard_extra_case4_le (by omega) hV hP hL hPL
    rw [← qBinom_symm (Nat.card F) (by omega : n - 1 ≤ 2 * n - 1),
      show 2 * n - 1 - (n - 1) = n by omega] at h4
    exact (natCard_sub_le fun f hf ↦ ⟨hnotP f hf.1, hextra f hf.2 (hnotP f hf.1)⟩).trans
      (h4.trans (le_max_left _ _))
  | pointBBS P hP hmem hbad =>
    let toB : {f : SubspaceFlag F V n (n + 1) // f ∈ Target ∧ f ∈ ℱ} → {B : _root_.Submodule F V //
        Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ, ¬ P ≤ f.lower ∧ f.upper = B} :=
      fun f ↦ ⟨f.1.upper, f.1.finrank_upper, f.1, f.2.2, hnotP f.1 f.2.1, rfl⟩
    refine (natCard_le_mul_of_fiber_le toB fun B ↦ ?_).trans
      ((Nat.mul_le_mul_right _ hbad).trans (le_max_right _ _))
    have hPB : P ≤ B.1 := B.2.2.elim fun _ ⟨hf₀, _, hup⟩ ↦
      hup ▸ point_le_upper_of_pointStar (by omega) hV hP hℱ hmem hf₀
    let AllA := {A : _root_.Submodule F V // A ≤ B.1 ∧ Module.finrank F A = n}
    have hfib : Nat.card {f // toB f = B} ≤ Nat.card {A : AllA // ¬ P ≤ A.1} :=
      Nat.card_le_card_of_injective (fun f ↦ (⟨⟨f.1.1.lower, f.1.1.lower_le_upper.trans_eq
        (congrArg Subtype.val f.2), f.1.1.finrank_lower⟩, hnotP f.1.1 f.1.2.1⟩ :
        {A : AllA // ¬ P ≤ A.1})) fun a b h ↦ Subtype.ext (Subtype.ext
          (SubspaceFlag.ext (congrArg (fun x : {A : AllA // ¬ P ≤ A.1} ↦ x.1.1) h)
            ((congrArg Subtype.val a.2).trans (congrArg Subtype.val b.2).symm)))
    have htot : Nat.card AllA = qBinom (Nat.card F) (n + 1) 1 := by
      have hc := _root_.Submodule.natCard_le_and_finrank_eq B.1 n
      rw [B.2.1, ← qBinom_symm (Nat.card F) (by omega : n ≤ n + 1)] at hc
      simpa [show n + 1 - n = 1 by omega] using hc
    have hP_cnt : Nat.card {A : AllA // P ≤ A.1} = qBinom (Nat.card F) n 1 := by
      have hc := _root_.Submodule.natCard_le_and_le_and_finrank_eq hPB (n - 1)
      rw [B.2.1, hP, show n + 1 - 1 = n by omega, show 1 + (n - 1) = n by omega,
        ← qBinom_symm (Nat.card F) (by omega : n - 1 ≤ n)] at hc
      exact (Nat.card_congr (⟨fun A ↦ ⟨A.1.1, A.2, A.1.2.1, A.1.2.2⟩,
        fun A ↦ ⟨⟨A.1, A.2.2.1, A.2.2.2⟩, A.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {A : AllA // P ≤ A.1} ≃
          {A : _root_.Submodule F V // P ≤ A ∧ A ≤ B.1 ∧ Module.finrank F A = n})).trans
        (by simpa [show n - (n - 1) = 1 by omega] using hc)
    have hsp := ProjectiveFlag.natCard_split (fun A : AllA ↦ P ≤ A.1)
    have hsub := qBinom_one_right_sub (Nat.card F) n; rw [htot, hP_cnt] at hsp; omega
  | _ => simp [StabKind.isTypeP] at hkP

private lemma natCard_color_inter_avoiding_hyperplanes_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n C : ℕ}
    {ℱ : Set (SubspaceFlag F V n (n + 1))} (k : StabKind n C ℱ) (hkH : k.isTypeH)
    {Hset : Set (_root_.Submodule F V)} (hk_mem : k.hyperplane ∈ Hset)
    {Target : Set (SubspaceFlag F V n (n + 1))}
    (hTarget : ∀ f ∈ Target, ∀ H ∈ Hset, ¬ f.upper ≤ H) :
    Nat.card {f : SubspaceFlag F V n (n + 1) // f ∈ Target ∧ f ∈ ℱ} ≤
      max (qBinom (Nat.card F) (2 * n - 1) n * Nat.card F ^ n)
        (ihringerBBSBound n (Nat.card F) * Nat.card F ^ n) := by
  have : Finite V := Module.finite_of_finite F
  cases k with
  | hyp H _ _ hextra =>
    exact (natCard_sub_le fun f hf ↦ ⟨hf.2, hTarget f hf.1 H hk_mem⟩).trans hextra
  | _ => simp [StabKind.isTypeH] at hkH

private lemma natCard_badSlice_le_of_typeP {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n C : ℕ} (hn : 3 ≤ n)
    (hq : 1000 ≤ Nat.card F) (hV : Module.finrank F V = 2 * n + 1)
    {ℱ : Set (SubspaceFlag F V n (n + 1))} (k : StabKind n C ℱ) (hkP : k.isTypeP) :
    Nat.card {B : _root_.Submodule F V //
      Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ, ¬ k.point ≤ f.lower ∧ f.upper = B} ≤
      qBinom (Nat.card F) (2 * n - 1) n := by
  have : Finite V := Module.finite_of_finite F
  cases k with
  | pointHyp P H hP hH hPH _ hextra =>
    exact (natCard_sub_le fun B ⟨hB, f, hf, hn, heq⟩ ↦ ⟨hB, heq ▸ hextra f hf hn⟩).trans_eq
      (ProjectiveFlag.natCard_upper_slices_pointHyperplane_le hP hH hPH)
  | pointLine P L _ hL _ _ hextra =>
    exact (natCard_sub_le fun B ⟨hB, f, hf, hn, heq⟩ ↦ ⟨hB, heq ▸ hextra f hf hn⟩).trans_eq
      (ProjectiveFlag.natCard_upper_slices_line_le (by omega) hV hL)
  | pointBBS _ _ _ hbad => exact hbad.trans (ProjectiveFlag.ihringerBBSBound_le_qBinom_of_ge hn hq)
  | _ => simp [StabKind.isTypeP] at hkP

private lemma StabKind.typeP_pointLine_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n C : ℕ} (hn : 3 ≤ n)
    (hq : 1000 ≤ Nat.card F) (hV : Module.finrank F V = 2 * n + 1)
    {S₀ R M : _root_.Submodule F V} {Pset : Set (_root_.Submodule F V)}
    (hS₀ : Module.finrank F S₀ = n + 2) (hR : Module.finrank F R = 1)
    (hM : Module.finrank F M = 2) (hRM : R ≤ M) (hMS₀ : M ≤ S₀) (hR_nP : R ∉ Pset)
    {ℱ : Set (SubspaceFlag F V n (n + 1))} (k : StabKind n C ℱ) (hkP : k.isTypeP)
    (hk_mem : k.point ∈ Pset) (hk_S₀ : k.point ≤ S₀) (hk_M : k.point ≤ M) (hnot5 : ¬ k.isPointBBS)
    (hnotL : k.isPointLine → ¬ k.line ≤ S₀) :
    Nat.card {g : SubspaceFlag F V n (n + 1) //
        g.lower ⊓ S₀ = R ∧ g.upper ⊓ S₀ = M ∧ g ∈ ℱ ∧ ¬ k.point ≤ g.lower} ≤
      Nat.card F ^ (n ^ 2 - n) := by
  have : Finite V := Module.finite_of_finite F
  cases k with
  | pointHyp P H _ hH _ _ hextra =>
    exact (natCard_sub_le fun g hg ↦ ⟨hg.1, hg.2.1, (hextra g hg.2.2.1 hg.2.2.2).2⟩).trans
      (ProjectiveFlag.natCard_flag_inter_pointLine_hyperplane_le (by omega) hV hS₀ hH
        hR hM hRM hMS₀)
  | pointLine P L hP hL hPL _ hextra =>
    exact (natCard_sub_le fun g hg ↦ ⟨hg.1, hg.2.1, hextra g hg.2.2.1 hg.2.2.2⟩).trans
      (ProjectiveFlag.natCard_flag_inter_pointLine_case4_out_le hn hq hV hS₀ hP hk_S₀ hL hPL
        (hnotL rfl) hR hM hRM hMS₀ hk_M (fun heq ↦ hR_nP (heq ▸ hk_mem)))
  | pointBBS => exact absurd rfl hnot5
  | _ => simp [StabKind.isTypeP] at hkP

private lemma false_of_coloring_le_aux {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n C : ℕ} (hn : 3 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1)
    (hq : max (1000000000 * (n + 2) ^ 4) (100000 * (C + 1)) ≤ Nat.card F)
    (m : ℕ) (hm : m ≤ qBinom (Nat.card F) (n + 2) 1 - (Nat.card F + 1))
    (ℱ : Fin m → Set (SubspaceFlag F V n (n + 1)))
    (hcov : ∀ f : SubspaceFlag F V n (n + 1), ∃ c : Fin m, f ∈ ℱ c)
    (hind : ∀ c : Fin m, (subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet (ℱ c))
    (k : ∀ c : Fin m, StabKind n C (ℱ c))
    (hnHP : Nat.card {c : Fin m // (k c).isTypeH} ≤
      Nat.card {c : Fin m // (k c).isTypeP}) : False := by
  classical
  have : Finite V := Module.finite_of_finite F; set q := Nat.card F
  change m ≤ qBinom q (n + 2) 1 - (q + 1) at hm; have hq1000 : 1000 ≤ q := by omega
  have hq9' : 1000000000 ≤ q := by
    have := Nat.one_le_pow 4 (n + 2) (by omega); have := (le_max_left _ _).trans hq; nlinarith
  have h2q_le1 : 2 * q ≤ qBinom q (n + 1) 1 := (by nlinarith : 2 * q ≤ q ^ 2).trans
    ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n)).trans (pow_le_qBinom_one_right q n))
  have h2q_le : 2 * q ≤ qBinom q (n + 2) 1 := by rw [qBinom_one_right_succ]; omega
  have hmax_bbs : max (qBinom q (2 * n - 1) n * q ^ n) (ihringerBBSBound n q * q ^ n) =
      qBinom q (2 * n - 1) n * q ^ n := max_eq_left
    (Nat.mul_le_mul_right _ (ProjectiveFlag.ihringerBBSBound_le_qBinom_of_ge hn hq1000))
  set nP := Nat.card {c : Fin m // (k c).isTypeP}; set nH := Nat.card {c : Fin m // (k c).isTypeH}
  set nS := Nat.card {c : Fin m // (k c).isTypeS}
  have hn_sum : nP + nH + nS = m := (ProjectiveFlag.natCard_partition_three (fun c : Fin m ↦
    (k c).isTypeP) (fun c ↦ (k c).isTypeH) (fun c ↦ (k c).isTypeS) fun c ↦
    (k c).partition_types).trans (Nat.card_fin m)
  let Pset : Set (_root_.Submodule F V) := {P | ∃ c : Fin m, (k c).isTypeP ∧ (k c).point = P}
  let Hset : Set (_root_.Submodule F V) := {H | ∃ c : Fin m, (k c).isTypeH ∧ (k c).hyperplane = H}
  have hPset : ∀ P ∈ Pset, Module.finrank F P = 1 :=
    fun _ ⟨c, hc, hP⟩ ↦ hP ▸ ((k c).point_spec hc).1
  have hHset : ∀ H ∈ Hset, Module.finrank F H = 2 * n :=
    fun _ ⟨c, hc, hH⟩ ↦ hH ▸ ((k c).hyperplane_spec hc).1
  have hPset_le : Nat.card Pset ≤ nP := natCard_exists_le fun _ hP ↦ hP
  have hHset_le : Nat.card Hset ≤ nH := natCard_exists_le fun _ hH ↦ hH
  let ℬ_bad : Set (_root_.Submodule F V) := {B | Module.finrank F B = n + 1 ∧
    ∃ c : Fin m, (k c).isTypeP ∧ ∃ f ∈ ℱ c, ¬ (k c).point ≤ f.lower ∧ f.upper = B}
  have hℬ_card : Nat.card ℬ_bad ≤ qBinom q (n + 2) 1 * qBinom q (2 * n - 1) n :=
    (natCard_subtype_le_of_proj (fun B : ↥ℬ_bad ↦ (⟨⟨B.2.2.choose, B.2.2.choose_spec.1⟩,
      ⟨B.1, B.2.1, B.2.2.choose_spec.2⟩⟩ : Σ c : {c : Fin m // (k c).isTypeP}, _)) (·.2.1)
      fun _ ↦ rfl).trans ((natCard_sigma_le_mul fun c ↦ natCard_badSlice_le_of_typeP hn hq1000 hV
      (k c.1) c.2).trans (Nat.mul_le_mul_right _ (by change nP ≤ qBinom q (n + 2) 1; omega)))
  have hcover₁ : Nat.card {f : SubspaceFlag F V n (n + 1) //
      (∀ P ∈ Pset, ¬ P ≤ f.lower) ∧ (∀ H ∈ Hset, ¬ f.upper ≤ H) ∧ f.upper ∉ ℬ_bad} ≤
      nH * (qBinom q (2 * n - 1) n * q ^ n) + nS * (C * q ^ (n ^ 2 + n - 2)) := by
    let T₁ : Set (SubspaceFlag F V n (n + 1)) :=
      {f | (∀ P ∈ Pset, ¬ P ≤ f.lower) ∧ (∀ H ∈ Hset, ¬ f.upper ≤ H) ∧ f.upper ∉ ℬ_bad}
    let toHS : ↥T₁ → (Σ c : {c : Fin m // (k c).isTypeH}, {f // f ∈ T₁ ∧ f ∈ ℱ c.1}) ⊕
        (Σ c : {c : Fin m // (k c).isTypeS}, {f // f ∈ T₁ ∧ f ∈ ℱ c.1}) := fun f ↦
      let c := (hcov f.1).choose; have hf := (hcov f.1).choose_spec
      if hH : (k c).isTypeH then .inl ⟨⟨c, hH⟩, ⟨f.1, f.2, hf⟩⟩
      else .inr ⟨⟨c, (((k c).partition_types.resolve_left fun hP ↦ f.2.2.2 ⟨f.1.finrank_upper,
        c, hP.1, f.1, hf, f.2.1 _ ⟨c, hP.1, rfl⟩, rfl⟩).resolve_left
          fun hH' ↦ hH hH'.2.1).2.2⟩, ⟨f.1, f.2, hf⟩⟩
    refine ((natCard_subtype_le_of_proj toHS (Sum.elim (·.2.1) (·.2.1)) fun f ↦ by
      dsimp only [toHS]; split_ifs <;> rfl).trans_eq Nat.card_sum).trans (Nat.add_le_add
      (natCard_sigma_le_mul fun c ↦ (natCard_color_inter_avoiding_hyperplanes_le (k c.1) c.2
        (show (k c.1).hyperplane ∈ Hset from ⟨c.1, c.2, rfl⟩)
        fun _ (hf : _ ∈ T₁) H hH ↦ hf.2.1 H hH).trans_eq hmax_bbs) (natCard_sigma_le_mul fun c ↦
        (natCard_sub_le (P := fun f ↦ f ∈ T₁ ∧ f ∈ ℱ c.1) (Q := fun f ↦ f ∈ ℱ c.1)
          fun _ hf ↦ hf.2).trans ((k c.1).typeS_card_le c.2)))
  obtain ⟨hPset_lo, hPset_hi, h𝒜_le⟩ := ProjectiveFlag.natCard_avoiding_le_of_flag_cover hn hV hq
    hPset hHset hHset_le (by change 2 * nH < qBinom q (n + 2) 1 - q; omega)
    (by change Nat.card Pset + nH + nS + q + 1 ≤ qBinom q (n + 2) 1; omega) hℬ_card hcover₁
  have hm_eq : Module.finrank F V - n + 1 = n + 2 := by rw [hV]; omega
  have hqm₁ : 1000000000 * (n + 2) ^ 4 ≤ q := (le_max_left _ _).trans hq
  have hq40 : 40 * (n + 2) ≤ q :=
    (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) (n + 2))).trans hqm₁
  obtain ⟨S₀, hS₀, hS₀_dense⟩ := ProjectiveFlag.ambient_subspace_dense_points (F := F) (V := V)
    (k := n) (C := 2) (c_lo := 1) (e := n ^ 2) (a := 4) (b := 5) (hn.trans' (by decide))
    (by rw [hV]; exact Nat.lt_succ_of_le (by linarith only [hn])) le_rfl (by
      rw [hm_eq, show (n + 2) * n = n ^ 2 + 2 * n by ring]) (by decide) (by
      rw [hm_eq]; exact max_le (max_le hq40 ((Nat.mul_le_mul (by decide)
        ((Nat.sub_le n 2).trans (Nat.le_add_right n 2))).trans hq40)) (max_le (hq9'.trans'
        (by decide)) (((Nat.mul_le_mul_right _ (by decide : 524288 * 5 ^ 4 * 1 ^ 2 * 2 ≤
          1000000000)).trans_eq' (by ring)).trans hqm₁))) Pset hPset (by
      rw [hV, show 2 * n + 1 - n = n + 1 by omega, one_mul]; exact (Nat.le_sub_of_add_le
        ((qBinom_one_right_succ q (n + 1)).symm ▸ Nat.add_le_add_left h2q_le1 _)).trans hPset_lo)
    (by rw [hm_eq]; exact hPset_hi.trans_lt (Nat.sub_lt (lt_of_lt_of_le
      (Nat.mul_pos (by decide) (by omega)) h2q_le) (Nat.succ_pos q))) h𝒜_le
  rw [hm_eq] at hS₀ hS₀_dense
  have hPT_sum := ProjectiveFlag.natCard_subspace_points_split hS₀ Pset hPset
  let 𝒯 : Set (_root_.Submodule F V) := {R | Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ Pset}
  let P_in := {P : _root_.Submodule F V // P ∈ Pset ∧ P ≤ S₀}
  change Nat.card P_in + Nat.card 𝒯 = qBinom q (n + 2) 1 at hPT_sum
  let rep : P_in → Fin m := fun P ↦ P.2.1.choose
  have hrep_inj : Function.Injective rep := fun P₁ P₂ h ↦ Subtype.ext
    (P₁.2.1.choose_spec.2.symm.trans ((congrArg (k · |>.point) h).trans P₂.2.1.choose_spec.2))
  cases nonempty_fintype P_in; let C_in : Finset (Fin m) := Finset.univ.image rep
  have hCin_card : C_in.card = Nat.card P_in := by rw [Finset.card_image_of_injective _ hrep_inj,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hCin_mem : ∀ {c}, c ∈ C_in → (k c).isTypeP ∧ (k c).point ∈ Pset ∧ (k c).point ≤ S₀ :=
    fun hc ↦ by rcases Finset.mem_image.mp hc with ⟨P, -, rfl⟩; exact
      ⟨P.2.1.choose_spec.1, P.2.1.choose_spec.2 ▸ P.2.1, P.2.1.choose_spec.2 ▸ P.2.2⟩
  let C_out : Finset (Fin m) := Finset.univ \ C_in
  have hCin_out_sum : C_in.card + C_out.card = m := by rw [← Finset.card_union_of_disjoint
    disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
  let C_in_5 := C_in.filter (k · |>.isPointBBS); let C_in_4 := C_in.filter (k · |>.isPointLine)
  let ℒ : Set (_root_.Submodule F V) := {L | ∃ c ∈ C_in_4, (k c).line = L ∧ L ≤ S₀}
  have hℒ : ∀ L ∈ ℒ, Module.finrank F L = 2 ∧ L ≤ S₀ := fun _ ⟨c, hc, hL, hLS₀⟩ ↦
    ⟨hL ▸ ((k c).pointLine_spec (Finset.mem_filter.mp hc).2).2.2.1, hLS₀⟩
  have hℒ_le : Nat.card ℒ ≤ C_in_4.card := (natCard_exists_le (P := fun c : Fin m ↦ c ∈ C_in_4)
    (f := fun c ↦ (k c).line) (Q := ℒ) fun _ ⟨c, hc, heq, _⟩ ↦ ⟨c, hc, heq⟩).trans_eq
    (by simp [Nat.card_eq_fintype_card])
  have hℒ_m₅ : Nat.card ℒ + C_in_5.card + Nat.card 𝒯 ≤ qBinom q (n + 2) 1 := by
    have hsub : C_in_4.card + C_in_5.card ≤ C_in.card := (Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun c hc4 hc5 ↦ ((k c).pointLine_spec
        (Finset.mem_filter.mp hc4).2).2.1 (Finset.mem_filter.mp hc5).2)) ▸ Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    exact (Nat.add_le_add_right (Nat.add_le_add_right hℒ_le C_in_5.card) (Nat.card 𝒯)).trans
      ((Nat.add_le_add_right (hsub.trans_eq hCin_card) (Nat.card 𝒯)).trans_eq hPT_sum)
  let 𝒮 : Set (_root_.Submodule F V) := {B | ∃ c ∈ C_in_5,
    Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ c, ¬ (k c).point ≤ f.lower ∧ f.upper = B}
  have h𝒮_card : Nat.card 𝒮 ≤ C_in_5.card * ihringerBBSBound n q := by
    let Fib := fun c : {c : Fin m // c ∈ C_in_5} ↦ {B : _root_.Submodule F V //
      Module.finrank F B = n + 1 ∧ ∃ f ∈ ℱ c.1, ¬ (k c.1).point ≤ f.lower ∧ f.upper = B}
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using (natCard_subtype_le_of_proj
      (fun B : ↥𝒮 ↦ (⟨⟨B.2.choose, B.2.choose_spec.1⟩, ⟨B.1, B.2.choose_spec.2⟩⟩ : Σ c, Fib c))
      (·.2.1) fun _ ↦ rfl).trans (natCard_sigma_le_mul fun c ↦ by
        dsimp only [Fib]; cases hkc : k c.1 with
        | pointBBS _ _ _ hbad => simpa [StabKind.point, hkc] using hbad
        | _ => have := (Finset.mem_filter.mp c.2).2; simp [StabKind.isPointBBS, hkc] at this)
  let Target₂ := {f : SubspaceFlag F V n (n + 1) // (∀ P ∈ Pset, ¬ P ≤ f.lower) ∧ f.lower ⊓ S₀ ∈ 𝒯 ∧
    Module.finrank F ↥(f.upper ⊓ S₀) = 2 ∧ f.upper ⊓ S₀ ∉ ℒ ∧ f.upper ∉ 𝒮}
  let GoodPairs := {p : ↥𝒯 × {M : _root_.Submodule F V // Module.finrank F M = 2 ∧ M ≤ S₀} //
    p.1.1 ≤ p.2.1 ∧ p.2.1 ∉ ℒ}
  let isGp : Target₂ → Prop := fun f ↦ (∃ H ∈ Hset, f.1.upper ≤ H) ∨ (∃ c ∈ C_in, f.1 ∈ ℱ c)
  let proj : {f : Target₂ // isGp f} → GoodPairs := fun f ↦
    ⟨(⟨f.1.1.lower ⊓ S₀, f.1.2.2.1⟩, ⟨f.1.1.upper ⊓ S₀, f.1.2.2.2.1, inf_le_right⟩),
      inf_le_inf_right S₀ f.1.1.lower_le_upper, f.1.2.2.2.2.1⟩
  have hgp_ub : Nat.card {f : Target₂ // isGp f} ≤
      Nat.card GoodPairs * ((q + 1) * (2 * q ^ (n ^ 2 - n))) := by
    refine natCard_le_mul_of_fiber_le proj fun p ↦ ?_
    set R := p.1.1.1; set M := p.1.2.1
    let HFib := Σ H : ↥Hset, {g : SubspaceFlag F V n (n + 1) //
      g.lower ⊓ S₀ = R ∧ g.upper ⊓ S₀ = M ∧ g.upper ≤ H.1}
    let CinIdx := {c : Fin m // c ∈ C_in ∧ (k c).point ≤ M ∧ ¬ (k c).isPointBBS ∧
      ((k c).isPointLine → ¬ (k c).line ≤ S₀)}
    let CinFib := Σ c : CinIdx, {g : SubspaceFlag F V n (n + 1) //
      g.lower ⊓ S₀ = R ∧ g.upper ⊓ S₀ = M ∧ g ∈ ℱ c.1 ∧ ¬ (k c.1).point ≤ g.lower}
    let toHC : {f : {f : Target₂ // isGp f} // proj f = p} → HFib ⊕ CinFib := fun f ↦
      have hlow : f.1.1.1.lower ⊓ S₀ = R := congrArg (fun x : GoodPairs ↦ x.1.1.1) f.2
      have hup : f.1.1.1.upper ⊓ S₀ = M := congrArg (fun x : GoodPairs ↦ x.1.2.1) f.2
      if hH : ∃ H ∈ Hset, f.1.1.1.upper ≤ H then
        .inl ⟨⟨hH.choose, hH.choose_spec.1⟩, ⟨f.1.1.1, hlow, hup, hH.choose_spec.2⟩⟩
      else
        have hcin := f.1.2.resolve_left hH; let c := hcin.choose
        have hc := hCin_mem hcin.choose_spec.1
        have hnotP : ¬ (k c).point ≤ f.1.1.1.lower := f.1.1.2.1 _ hc.2.1
        have hnot5 : ¬ (k c).isPointBBS := fun h5 ↦ f.1.1.2.2.2.2.2 ⟨c, Finset.mem_filter.mpr
          ⟨hcin.choose_spec.1, h5⟩, f.1.1.1.finrank_upper, f.1.1.1, hcin.choose_spec.2, hnotP, rfl⟩
        have hnotL : (k c).isPointLine → ¬ (k c).line ≤ S₀ := fun h4 hLS₀ ↦ by
          have hsp := (k c).pointLine_spec h4
          have hML : (k c).line = M := _root_.Submodule.eq_of_le_of_finrank_eq (hup ▸ le_inf
            (hsp.2.2.2.2 f.1.1.1 hcin.choose_spec.2 hnotP) hLS₀) (hsp.2.2.1.trans p.1.2.2.1.symm)
          exact f.1.1.2.2.2.2.1 (hup.symm ▸ hML ▸ ⟨c, Finset.mem_filter.mpr
            ⟨hcin.choose_spec.1, h4⟩, rfl, hLS₀⟩)
        .inr ⟨⟨c, hcin.choose_spec.1, (k c).typeP_point_le hc.1 hnot5 hcin.choose_spec.2
          hnotP hc.2.2 hup, hnot5, hnotL⟩, ⟨f.1.1.1, hlow, hup, hcin.choose_spec.2, hnotP⟩⟩
    have hval : ∀ x, Sum.elim (·.2.1) (·.2.1) (toHC x) = x.1.1.1 :=
      fun x ↦ by dsimp only [toHC]; split_ifs <;> rfl
    have hle : Nat.card {f : {f : Target₂ // isGp f} // proj f = p} ≤ Nat.card HFib +
        Nat.card CinFib := (Nat.card_le_card_of_injective toHC fun a b h ↦ Subtype.ext (Subtype.ext
      (Subtype.ext ((hval a).symm.trans ((congrArg (Sum.elim (·.2.1) (·.2.1)) h).trans
      (hval b)))))).trans_eq Nat.card_sum
    have hCinIdx_card : Nat.card CinIdx ≤ q + 1 := by
      have hM_pts := _root_.Submodule.natCard_le_and_finrank_eq M 1
      rw [p.1.2.2.1, qBinom_two_one] at hM_pts
      exact (Nat.card_le_card_of_injective (fun c : CinIdx ↦ (⟨(k c.1).point, c.2.2.1,
        ((k c.1).point_spec (hCin_mem c.2.1).1).1⟩ : {P : _root_.Submodule F V // P ≤ M ∧
        Module.finrank F P = 1})) fun a b h ↦ Subtype.ext (by
          rcases Finset.mem_image.mp a.2.1 with ⟨P₁, -, hP₁⟩
          rcases Finset.mem_image.mp b.2.1 with ⟨P₂, -, hP₂⟩
          have h' : (k a.1).point = (k b.1).point := congrArg Subtype.val h
          rw [← hP₁, ← hP₂] at h' ⊢; exact congrArg rep (Subtype.ext
            (P₁.2.1.choose_spec.2.symm.trans (h'.trans P₂.2.1.choose_spec.2))))).trans_eq hM_pts
    have hnH_le : nH ≤ q - 1 := by change qBinom q (n + 2) 1 - 2 * q ≤ _ at hPset_lo; omega
    refine hle.trans ((Nat.add_le_add ((natCard_sigma_le_mul fun H : ↥Hset ↦
      ProjectiveFlag.natCard_flag_inter_pointLine_hyperplane_le (by omega) hV hS₀ (hHset H.1 H.2)
        p.1.1.2.1 p.1.2.2.1 p.2.1 p.1.2.2.2).trans (Nat.mul_le_mul_right _ hHset_le))
      ((natCard_sigma_le_mul fun c : CinIdx ↦ have hc := hCin_mem c.2.1; (k c.1).typeP_pointLine_le
        hn hq1000 hV hS₀ p.1.1.2.1 p.1.2.2.1 p.2.1 p.1.2.2.2 p.1.1.2.2.2 hc.1 hc.2.1 hc.2.2 c.2.2.1
        c.2.2.2.1 c.2.2.2.2).trans (Nat.mul_le_mul_right _ hCinIdx_card))).trans (by
      rw [← add_mul, show (q + 1) * (2 * q ^ (n ^ 2 - n)) = (2 * (q + 1)) * q ^ (n ^ 2 - n) by
        ring]; exact Nat.mul_le_mul_right _ (by omega)))
  have hout_ub : Nat.card {f : Target₂ // ¬ isGp f} ≤
      C_out.card * max (qBinom q (2 * n - 1) n * q ^ n) (C * q ^ (n ^ 2 + n - 2)) := by
    let TargetOut : Set (SubspaceFlag F V n (n + 1)) :=
      {g | (∀ P ∈ Pset, ¬ P ≤ g.lower) ∧ (∀ H ∈ Hset, ¬ g.upper ≤ H)}
    refine (Nat.card_le_card_of_injective (fun f : {f : Target₂ // ¬ isGp f} ↦ (⟨⟨(hcov
      f.1.1).choose, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc ↦ f.2 (.inr ⟨_, hc, (hcov
      f.1.1).choose_spec⟩)⟩⟩, ⟨f.1.1, ⟨f.1.2.1, fun H hH hup ↦ f.2 (.inl ⟨H, hH, hup⟩)⟩, (hcov
      f.1.1).choose_spec⟩⟩ : Σ c : ↥C_out, {g : SubspaceFlag F V n (n + 1) // g ∈ TargetOut ∧
      g ∈ ℱ c.1})) fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (·.2.1) e))).trans
      ((natCard_sigma_le_mul fun c : ↥C_out ↦ ?_).trans_eq
        (congrArg (· * _) (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])))
    rcases (k c.1).partition_types with hP | hH | hS
    · exact ((natCard_color_inter_avoiding_points_le hn hV (hind c.1) (k c.1) hP.1
        (show (k c.1).point ∈ Pset from ⟨c.1, hP.1, rfl⟩)
        fun _ (hg : _ ∈ TargetOut) P hP ↦ hg.1 P hP).trans_eq hmax_bbs).trans (le_max_left _ _)
    · exact ((natCard_color_inter_avoiding_hyperplanes_le (k c.1) hH.2.1
        (show (k c.1).hyperplane ∈ Hset from ⟨c.1, hH.2.1, rfl⟩)
        fun _ (hg : _ ∈ TargetOut) H hH ↦ hg.2 H hH).trans_eq hmax_bbs).trans (le_max_left _ _)
    · exact ((natCard_sub_le (P := fun g ↦ g ∈ TargetOut ∧ g ∈ ℱ c.1) (Q := fun g ↦ g ∈ ℱ c.1)
        fun _ hg ↦ hg.2).trans ((k c.1).typeS_card_le hS.2.2)).trans (le_max_right _ _)
  exact ProjectiveFlag.dense_ambient_contradiction hn hV hq9' ((le_max_right _ _).trans hq) hPset
    hPset_hi hS₀ hS₀_dense h𝒜_le hℒ (fun _ (hB : _ ∈ 𝒮) ↦ hB.choose_spec.2.1) h𝒮_card hℒ_m₅
    (by omega : C_out.card + q + 1 ≤ Nat.card 𝒯)
    ((ProjectiveFlag.natCard_split isGp).symm.trans_le (Nat.add_le_add hgp_ub hout_ub))

private def flagKneserHomOfLinearEquiv {F V₁ V₂ : Type*} [DivisionRing F] [AddCommGroup V₁]
    [Module F V₁] [AddCommGroup V₂] [Module F V₂] {r s : ℕ} (e : V₁ ≃ₗ[F] V₂) :
    subspaceFlagKneserGraph F V₁ r s →g subspaceFlagKneserGraph F V₂ r s where
  toFun f := ⟨f.lower.map (e : V₁ →ₗ[F] V₂), f.upper.map (e : V₁ →ₗ[F] V₂),
    (e.finrank_map_eq _).trans f.finrank_lower, (e.finrank_map_eq _).trans f.finrank_upper,
    _root_.Submodule.map_mono f.lower_le_upper⟩
  map_rel' {f g} hfg := by
    have hdisj : ∀ A B : _root_.Submodule F V₁, Disjoint A B →
        Disjoint (A.map (e : V₁ →ₗ[F] V₂)) (B.map (e : V₁ →ₗ[F] V₂)) := fun A B hAB ↦ by
      rw [disjoint_iff, _root_.Submodule.eq_bot_iff]; rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      simp [(_root_.Submodule.mem_bot F).mp (hAB.le_bot ⟨ha, e.injective hab.symm ▸ hb⟩)]
    exact ⟨fun heq ↦ hfg.1 (SubspaceFlag.ext (_root_.Submodule.map_injective_of_injective
      e.injective (congr_arg SubspaceFlag.lower heq)) (_root_.Submodule.map_injective_of_injective
      e.injective (congr_arg SubspaceFlag.upper heq))), hdisj _ _ hfg.2.1, hdisj _ _ hfg.2.2⟩

end ChromaticAux
open _root_.Submodule (SubspaceFlag)
open _root_.SimpleGraph (subspaceFlagKneserGraph)

/-- Exact chromatic number of the central subspace flag Kneser graph from coclique stability:
for $n \ge 3$, $q_0 \ge 4$, and $C \in \mathbb{N}$, if every maximal independent set of
`SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)` over all finite fields $F$ of order
$q \ge q_0$ and all $(2n + 1)$-dimensional $F$-vector spaces $V$ (in the same universe as $F$)
satisfies `PaperLib.Submodule.IsFlagCocliqueStabilized n C`, then there exists $q_1 \in \mathbb{N}$
such that for all finite fields $F$ of order $q \ge q_1$ and all $(2n + 1)$-dimensional $F$-vector
spaces $V$ in any universe,
$\chi(\mathrm{subspaceFlagKneserGraph}\,F\,V\,n\,(n + 1)) = \binom{n + 2}{1}_q - q$. -/
theorem chromaticNumber_subspaceFlagKneserGraph_eq_of_stabilized.{u, v}
    {n q₀ C : ℕ} (hn : 3 ≤ n) (hq₀ : 4 ≤ q₀)
    (hstab : ∀ {F : Type u} {V : Type u} [Field F] [Finite F] [AddCommGroup V]
        [Module F V] [FiniteDimensional F V],
      q₀ ≤ Nat.card F → Module.finrank F V = 2 * n + 1 →
      ∀ ℱ : Set (_root_.Submodule.SubspaceFlag F V n (n + 1)),
        Maximal (_root_.SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).IsIndepSet ℱ →
        PaperLib.Submodule.IsFlagCocliqueStabilized n C ℱ) :
    ∃ q₁ : ℕ, ∀ {F : Type u} {V : Type v} [Field F] [Finite F] [AddCommGroup V]
        [Module F V] [FiniteDimensional F V],
      q₁ ≤ Nat.card F → Module.finrank F V = 2 * n + 1 →
      (_root_.SimpleGraph.subspaceFlagKneserGraph F V n (n + 1)).chromaticNumber =
        ((qBinom (Nat.card F) (n + 2) 1 - Nat.card F : ℕ) : ℕ∞) := by
  let _ := hq₀
  refine ⟨max q₀ (max (1000000000 * (n + 2) ^ 4) (100000 * (C + 1))),
    fun {F V} _ _ _ _ _ hq hV ↦ ?_⟩
  let W : Type u := Fin (2 * n + 1) → F
  have hW : Module.finrank F W = 2 * n + 1 := Module.finrank_fin_fun F
  let e : V ≃ₗ[F] W := LinearEquiv.ofFinrankEq V W (hV.trans hW.symm)
  refine (le_antisymm
    (_root_.SimpleGraph.chromaticNumber_mono_of_hom (flagKneserHomOfLinearEquiv e))
    (_root_.SimpleGraph.chromaticNumber_mono_of_hom (flagKneserHomOfLinearEquiv e.symm))).trans ?_
  have hq_stab : max (1000000000 * (n + 2) ^ 4) (100000 * (C + 1)) ≤ Nat.card F :=
    (le_max_right _ _).trans hq
  have hqC : C + 1 ≤ Nat.card F := by have := (le_max_right _ _).trans hq_stab; omega
  have hq_lt_qBinom : Nat.card F < qBinom (Nat.card F) (n + 2) 1 := by
    have hqb : Nat.card F ^ (n + 1) ≤ qBinom (Nat.card F) (n + 2) 1 := pow_le_qBinom_one_right _ _
    have hpow := Nat.pow_lt_pow_right (by omega : 1 < Nat.card F) (by omega : 1 < n + 1)
    rw [pow_one] at hpow; omega
  refine le_antisymm (_root_.SimpleGraph.chromaticNumber_subspaceFlagKneserGraph_le hW) ?_
  rw [_root_.SimpleGraph.le_chromaticNumber_iff_colorable]; intro m ⟨col⟩; by_contra! hm_lt
  let ext := fun c : Fin m ↦ Finite.exists_le_maximal
    (show (subspaceFlagKneserGraph F W n (n + 1)).IsIndepSet {f | col f = c} from
      fun _ hx _ hy _ hxy ↦ col.valid hxy (hx.trans hy.symm))
  let ℱ : Fin m → Set (SubspaceFlag F W n (n + 1)) := fun c ↦ (ext c).choose
  have hcov : ∀ f, ∃ c : Fin m, f ∈ ℱ c := fun f ↦ ⟨col f, (ext (col f)).choose_spec.1 rfl⟩
  have hmax : ∀ c : Fin m, Maximal (subspaceFlagKneserGraph F W n (n + 1)).IsIndepSet (ℱ c) :=
    fun c ↦ (ext c).choose_spec.2
  let k : ∀ c : Fin m, StabKind n C (ℱ c) :=
    fun c ↦ StabKind.ofStabilized (hstab ((le_max_left _ _).trans hq) hW (ℱ c) (hmax c))
  by_cases hnHP : Nat.card {c : Fin m // (k c).isTypeH} ≤ Nat.card {c : Fin m // (k c).isTypeP}
  · exact false_of_coloring_le_aux hn hW hq_stab m (by omega) ℱ hcov (fun c ↦ (hmax c).1) k hnHP
  · have hW' : Module.finrank F W = n + (n + 1) := by omega
    have hW_dual : Module.finrank F (Module.Dual F W) = 2 * n + 1 := by
      rw [_root_.Subspace.dual_finrank_eq, hW]
    let ℱ' : Fin m → Set (SubspaceFlag F (Module.Dual F W) n (n + 1)) :=
      fun c ↦ SubspaceFlag.dual hW' '' ℱ c
    have hcov' : ∀ g, ∃ c : Fin m, g ∈ ℱ' c := fun g ↦
      let ⟨c, hc⟩ := hcov (g.codual hW'); ⟨c, g.codual hW', hc, SubspaceFlag.dual_codual hW' g⟩
    have hmax' : ∀ c : Fin m, Maximal
        (subspaceFlagKneserGraph F (Module.Dual F W) n (n + 1)).IsIndepSet (ℱ' c) :=
      fun c ↦ (_root_.SimpleGraph.maximal_isIndepSet_image_dual_iff hW').mpr (hmax c)
    let k' : ∀ c : Fin m, StabKind n C (ℱ' c) :=
      fun c ↦ StabKind.ofStabilized (hstab ((le_max_left _ _).trans hq) hW_dual (ℱ' c) (hmax' c))
    have hnH'_le_nP : Nat.card {c : Fin m // (k' c).isTypeH} ≤
        Nat.card {c : Fin m // (k c).isTypeP} := ProjectiveFlag.natCard_sub_le fun c hc ↦
      typeP_of_dual_typeH (by omega) hqC hW hW' (hmax c).1 ((k' c).hyperplane_spec hc).1
        ((k' c).hyperplane_spec hc).2 (k c)
    have hnH_le_nP' : Nat.card {c : Fin m // (k c).isTypeH} ≤
        Nat.card {c : Fin m // (k' c).isTypeP} := ProjectiveFlag.natCard_sub_le fun c hc ↦
      dual_typeH_forces_typeP (by omega) hqC hW hW' (hmax c).1 ((k c).hyperplane_spec hc).1
        ((k c).hyperplane_spec hc).2 (k' c)
    exact false_of_coloring_le_aux hn hW_dual hq_stab m (by omega) ℱ' hcov' (fun c ↦ (hmax' c).1)
      k' (by omega)

end ChromaticFromStability
end SimpleGraph
end PaperLib
end
