module

public import PaperLib.Combinatorics.Additive.IntFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.ModularLinearEquation
import Mathlib.NumberTheory.Bertrand

/-!
# Translation-Invariant Linear Equations in Dense Sets of Integers

This module formalizes Bloom's density theorem for translation-invariant linear equations in
integers (`Finset.bloom_translation_invariant_equation`) unconditionally from standard Lean axioms
via Freiman-isomorphic embedding into a Bertrand prime cyclic group `ZMod p` and polylogarithmic
regular Bohr-set counting (`ZMod.exp_neg_polylog_mul_pow_le_linEqSolCount`), together with
translated-interval corollaries and hypothesis-sharpness witnesses:

1. **Elementary lower bounds (`Finset`)**:
   `Finset.card_le_linEqSolCount_of_sum_eq_zero` (diagonal lower bound $|A| \le N_a(A)$),
   `Finset.exists_linEq_mem_of_nonempty` (diagonal solution existence in any nonempty finite set),
   and `Finset.floor_pow_le_linEqSolCount_Icc_one` (full-interval polynomial scaling
   $\lfloor N / M \rfloor^{s - 1} \le N_a([1, N])$).
2. **Hypothesis-sharpness refutations (`Finset`)**:
   `Finset.not_bloom_bound_at_zero_density` (necessity of $0 < \delta$ on $A = \emptyset$),
   `Finset.linEqSolCount_all_ones_Icc_one` and `Finset.not_bloom_bound_all_ones` (necessity of
   translation invariance $\sum_i a_i = 0$ witnessed by $a = (1, 1, 1, 1, 1)$).
3. **Bloom's theorem and corollaries (`Finset`)**:
   `Finset.bloom_translation_invariant_equation`,
   `Finset.bloom_translation_invariant_equation_Ioc`, and
   `Finset.exists_nondiagonal_linEq_mem_of_density`.

## Main declarations

* `Finset.card_le_linEqSolCount_of_sum_eq_zero`: diagonal lower bound for any zero-sum equation.
* `Finset.exists_linEq_mem_of_nonempty`: diagonal solution in nonempty sets.
* `Finset.floor_pow_le_linEqSolCount_Icc_one`: explicit full-interval solution lower bound.
* `Finset.not_bloom_bound_at_zero_density`, `Finset.linEqSolCount_all_ones_Icc_one`,
  `Finset.not_bloom_bound_all_ones`: hypothesis-sharpness refutations for $\delta = 0$ and
  non-translation-invariant equations.
* `Finset.bloom_translation_invariant_equation`: Bloom's (2012) translation-invariant equation
  theorem proved unconditionally from standard Lean axioms.
* `Finset.bloom_translation_invariant_equation_Ioc`,
  `Finset.exists_nondiagonal_linEq_mem_of_density`: consequences for shifted intervals
  `Finset.Ioc b (b + N)` and non-diagonal solution existence.
-/

@[expose] public section

namespace Finset

section StandardLeanAxiomsBoundsAndSharpness

/-- **Diagonal lower bound**: whenever the integer coefficients satisfy $\sum_{i=1}^s a_i = 0$
(with $0 < s$), every finite set $A \subset \mathbb{Z}$ satisfies
$|A| \le N_a(A)$. -/
theorem card_le_linEqSolCount_of_sum_eq_zero {s : ℕ} (hs : 0 < s) (a : Fin s → ℤ)
    (ha_sum : ∑ i, a i = 0) (A : Finset ℤ) :
    #A ≤ linEqSolCount a A := by
  rw [linEqSolCount_def]
  refine Finset.card_le_card_of_injOn (fun y _ ↦ y) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun _ ↦ hy, ?_⟩
    have hsum : ∑ i, a i * y = (∑ i, a i) * y := (Finset.sum_mul Finset.univ a y).symm
    rw [hsum, ha_sum, zero_mul]
  · exact congrFun h ⟨0, hs⟩

/-- **Unconditional diagonal solution existence**: for any integer tuple $a$ with
$\sum_{i=1}^s a_i = 0$, every nonempty finite set $A \subset \mathbb{Z}$ contains a (diagonal)
solution $x \in A^s$ to $\sum_{i=1}^s a_i x_i = 0$. -/
theorem exists_linEq_mem_of_nonempty {s : ℕ} (a : Fin s → ℤ)
    (ha_sum : ∑ i, a i = 0) {A : Finset ℤ} (hA : A.Nonempty) :
    ∃ x : Fin s → ℤ, (∀ i, x i ∈ A) ∧ ∑ i, a i * x i = 0 := by
  obtain ⟨y, hy⟩ := hA
  refine ⟨fun _ ↦ y, fun _ ↦ hy, ?_⟩
  rw [← Finset.sum_mul, ha_sum, zero_mul]

/-- **Unconditional full-interval scaling**: for $s \ge 5$, nonzero coefficients $a_i$ summing to
$0$, letting $M = 4 |a_0| (1 + \sum_i |a_i|)$, every $N \ge M$ satisfies
$0 < \lfloor N / M \rfloor^{s - 1} \le N_a(\{1, \dots, N\})$. -/
theorem floor_pow_le_linEqSolCount_Icc_one {s : ℕ} (hs : 5 ≤ s) (a : Fin s → ℤ)
    (ha_ne : ∀ i, a i ≠ 0) (ha_sum : ∑ i, a i = 0) {N : ℕ}
    (hN : 4 * (a ⟨0, by omega⟩).natAbs * (1 + ∑ i, (a i).natAbs) ≤ N) :
    0 < (N / (4 * (a ⟨0, by omega⟩).natAbs * (1 + ∑ i, (a i).natAbs))) ^ (s - 1) ∧
      (N / (4 * (a ⟨0, by omega⟩).natAbs * (1 + ∑ i, (a i).natAbs))) ^ (s - 1) ≤
        linEqSolCount a (Finset.Icc 1 (N : ℤ)) := by
  cases s with
  | zero => omega
  | succ k =>
    have hk4 : 4 ≤ k := by omega
    simp only [Nat.succ_sub_one]
    let M : ℕ := 4 * (a 0).natAbs * (1 + ∑ i, (a i).natAbs)
    have ha0_pos : 1 ≤ (a 0).natAbs := Int.natAbs_pos.mpr (ha_ne 0)
    have hsum_pos : 1 ≤ ∑ i : Fin (k + 1), (a i).natAbs := by
      calc 1 ≤ (a 0).natAbs := ha0_pos
        _ ≤ ∑ i : Fin (k + 1), (a i).natAbs :=
            Finset.single_le_sum (f := fun i : Fin (k + 1) ↦ (a i).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
    have hM_ge : 8 ≤ M := by
      dsimp [M]
      nlinarith
    have hN_ge : M ≤ N := hN
    have hM_pos : 0 < M := by omega
    let K : ℕ := N / M
    have hK_pos : 0 < K := Nat.div_pos hN_ge hM_pos
    have hpow_pos : 0 < K ^ k := pow_pos hK_pos k
    refine ⟨hpow_pos, ?_⟩
    let dom : Finset (Fin k → ℕ) := Fintype.piFinset fun _ ↦ Finset.Icc 1 K
    have hdom_card : #dom = K ^ k := by
      dsimp [dom]
      rw [Fintype.card_piFinset]
      simp [Finset.prod_const, Nat.card_Icc]
    let z : ℤ := (N : ℤ) / 2
    let phi (y : Fin k → ℕ) : Fin (k + 1) → ℤ :=
      Fin.cases (z - ∑ j : Fin k, a j.succ * (y j : ℤ)) (fun j ↦ z + a 0 * (y j : ℤ))
    have hphi_inj : Set.InjOn phi (dom : Set (Fin k → ℕ)) := by
      intro y₁ _ y₂ _ h
      ext j
      have hj := congrFun h j.succ
      change z + a 0 * (y₁ j : ℤ) = z + a 0 * (y₂ j : ℤ) at hj
      have ha0_mul : a 0 * (y₁ j : ℤ) = a 0 * (y₂ j : ℤ) := by linarith
      have hy_int : (y₁ j : ℤ) = (y₂ j : ℤ) := mul_left_cancel₀ (ha_ne 0) ha0_mul
      exact Int.ofNat.inj hy_int
    have hKM_le : K * M ≤ N := Nat.div_mul_le_self N M
    have hN_ge8 : 8 ≤ N := hM_ge.trans hN_ge
    have hz_bounds : 2 * z ≤ (N : ℤ) ∧ (N : ℤ) ≤ 2 * z + 1 := by
      dsimp [z]
      omega
    have hphi_maps : Set.MapsTo phi (dom : Set (Fin k → ℕ))
        ((Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.Icc 1 (N : ℤ)).filter
          fun x ↦ ∑ i, a i * x i = 0) := by
      intro y hy
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, dom] at hy
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · change 1 ≤ z - ∑ j : Fin k, a j.succ * (y j : ℤ) ∧
            z - ∑ j : Fin k, a j.succ * (y j : ℤ) ≤ (N : ℤ)
          have htail_abs : |∑ j : Fin k, a j.succ * (y j : ℤ)| ≤
              ((∑ j : Fin k, (a j.succ).natAbs * K : ℕ) : ℤ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            push_cast
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, Int.abs_natCast]
            exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hy j).2) (abs_nonneg _)
          have hsum_succ_le : ∑ j : Fin k, (a j.succ).natAbs ≤
              ∑ i : Fin (k + 1), (a i).natAbs := by
            rw [Fin.sum_univ_succ]
            omega
          have h4tail : 4 * (∑ j : Fin k, (a j.succ).natAbs * K) ≤ N := by
            have hmul : 4 * (∑ j : Fin k, (a j.succ).natAbs * K) =
                K * (4 * ∑ j : Fin k, (a j.succ).natAbs) := by
              rw [← Finset.sum_mul]; ring
            have hleM : 4 * ∑ j : Fin k, (a j.succ).natAbs ≤ M := by
              dsimp [M]
              calc 4 * ∑ j : Fin k, (a j.succ).natAbs
                  ≤ 4 * (1 * (1 + ∑ i : Fin (k + 1), (a i).natAbs)) := by omega
                _ ≤ 4 * (a 0).natAbs * (1 + ∑ i : Fin (k + 1), (a i).natAbs) := by
                    nlinarith [ha0_pos]
            calc 4 * (∑ j : Fin k, (a j.succ).natAbs * K)
                = K * (4 * ∑ j : Fin k, (a j.succ).natAbs) := hmul
              _ ≤ K * M := Nat.mul_le_mul_left K hleM
              _ ≤ N := hKM_le
          have htail_bd : |∑ j : Fin k, a j.succ * (y j : ℤ)| ≤ (N : ℤ) / 4 := by
            have h4 : 4 * |∑ j : Fin k, a j.succ * (y j : ℤ)| ≤ (N : ℤ) :=
              (mul_le_mul_of_nonneg_left htail_abs (by norm_num)).trans (Int.ofNat_le.mpr h4tail)
            omega
          have habs_bounds := abs_le.mp htail_bd
          omega
        · change 1 ≤ z + a 0 * (y j : ℤ) ∧ z + a 0 * (y j : ℤ) ≤ (N : ℤ)
          have ha0_abs : |a 0 * (y j : ℤ)| ≤ (((a 0).natAbs * K : ℕ) : ℤ) := by
            rw [abs_mul, Int.abs_natCast]
            refine (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hy j).2) (abs_nonneg _)).trans_eq
              ?_
            rw [Int.abs_eq_natAbs]
            norm_cast
          have h4a0 : 4 * ((a 0).natAbs * K) ≤ N := by
            have hleM : 4 * (a 0).natAbs ≤ M := by
              dsimp [M]
              nlinarith [hsum_pos]
            calc 4 * ((a 0).natAbs * K) = K * (4 * (a 0).natAbs) := by ring
              _ ≤ K * M := Nat.mul_le_mul_left K hleM
              _ ≤ N := hKM_le
          have ha0_bd : |a 0 * (y j : ℤ)| ≤ (N : ℤ) / 4 := by
            have h4 : 4 * |a 0 * (y j : ℤ)| ≤ (N : ℤ) :=
              (mul_le_mul_of_nonneg_left ha0_abs (by norm_num)).trans (Int.ofNat_le.mpr h4a0)
            omega
          have habs_bounds := abs_le.mp ha0_bd
          omega
      · rw [Fin.sum_univ_succ]
        change a 0 * (z - ∑ j : Fin k, a j.succ * (y j : ℤ)) +
            ∑ j : Fin k, a j.succ * (z + a 0 * (y j : ℤ)) = 0
        have hlin : a 0 * (z - ∑ j : Fin k, a j.succ * (y j : ℤ)) +
            ∑ j : Fin k, a j.succ * (z + a 0 * (y j : ℤ)) =
            (a 0 + ∑ j : Fin k, a j.succ) * z := by
          simp_rw [mul_sub, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
          have hswap : ∑ j : Fin k, a 0 * (a j.succ * (y j : ℤ)) =
              ∑ j : Fin k, a j.succ * (a 0 * (y j : ℤ)) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hswap]
          ring
        rw [hlin, ← Fin.sum_univ_succ, ha_sum, zero_mul]
    change K ^ k ≤ linEqSolCount a (Finset.Icc 1 (N : ℤ))
    rw [← hdom_card, linEqSolCount_def]
    exact Finset.card_le_card_of_injOn phi hphi_maps hphi_inj

/-- **Necessity of $0 < \delta$**: when $\delta = 0$, taking $N = 1$ and $A = \emptyset \subseteq
\{1\}$ satisfies $\delta N \le |A|$ while Bloom's bound fails for every $C > 0$ (even in totalized
arithmetic where $0^{-p} = 0$). -/
theorem not_bloom_bound_at_zero_density {s : ℕ} (hs : 0 < s) (a : Fin s → ℤ)
    (ε C : ℝ) :
    ∃ (N : ℕ) (δ : ℝ) (A : Finset ℤ),
      A ⊆ Finset.Icc 1 (N : ℤ) ∧
      0 ≤ δ ∧
      δ * (N : ℝ) ≤ #A ∧
      (linEqSolCount a A : ℝ) <
        Real.exp (-C * δ ^ (-(1 / ((s : ℝ) - 2) + ε))) * (N : ℝ) ^ (s - 1) := by
  refine ⟨1, 0, ∅, Finset.empty_subset _, le_rfl, by simp, ?_⟩
  by_cases hp : -(1 / ((s : ℝ) - 2) + ε) = 0
  · rw [linEqSolCount_empty hs, Nat.cast_zero, hp, Real.rpow_zero, mul_one, Nat.cast_one,
      one_pow, mul_one]
    exact Real.exp_pos _
  · rw [linEqSolCount_empty hs, Nat.cast_zero, Real.zero_rpow hp, mul_zero, Real.exp_zero,
      one_mul, Nat.cast_one, one_pow]
    exact zero_lt_one

/-- For the non-translation-invariant tuple $a = (1, \dots, 1)$ ($0 < s$), the set
$\{1, \dots, N\}$ contains zero solutions to $\sum_{i=1}^s x_i = 0$ for every $N \in \mathbb{N}$. -/
theorem linEqSolCount_all_ones_Icc_one {s : ℕ} (hs : 0 < s) (N : ℕ) :
    linEqSolCount (fun _ : Fin s ↦ (1 : ℤ)) (Finset.Icc 1 (N : ℤ)) = 0 := by
  rw [linEqSolCount_def, Finset.filter_eq_empty_iff.mpr]
  · simp
  · intro x hx
    have hx_mem := Fintype.mem_piFinset.mp hx
    have hge : (s : ℤ) ≤ ∑ i : Fin s, 1 * x i := by
      calc (s : ℤ) = ∑ _i : Fin s, (1 : ℤ) := by simp
        _ ≤ ∑ i : Fin s, 1 * x i :=
            Finset.sum_le_sum fun i _ ↦ by simpa using (Finset.mem_Icc.mp (hx_mem i)).1
    have hs_pos : (0 : ℤ) < s := Int.natCast_pos.mpr hs
    omega

/-- **Necessity of translation invariance $\sum_i a_i = 0$**: for $s = 5$ and
$a = (1, 1, 1, 1, 1)$ (nonzero entries, sum $5 \neq 0$), taking $N = 1$, $\delta = 1$, and
$A = \{1\}$ gives $|A| \ge \delta N$ while $N_a(A) = 0 < \exp(-C \cdot 1^{-p}) N^{s-1}$ for
every $C, \varepsilon$. -/
theorem not_bloom_bound_all_ones (ε C : ℝ) :
    let a : Fin 5 → ℤ := fun _ ↦ 1
    ∃ (N : ℕ) (δ : ℝ) (A : Finset ℤ),
      A ⊆ Finset.Icc 1 (N : ℤ) ∧
      0 < δ ∧
      δ * (N : ℝ) ≤ #A ∧
      (linEqSolCount a A : ℝ) <
        Real.exp (-C * δ ^ (-(1 / ((5 : ℝ) - 2) + ε))) * (N : ℝ) ^ (5 - 1) := by
  refine ⟨1, 1, Finset.Icc 1 1, Subset.rfl, one_pos, by simp, ?_⟩
  have h0 : linEqSolCount (fun _ : Fin 5 ↦ (1 : ℤ)) (Finset.Icc 1 (1 : ℤ)) = 0 := by
    simpa using linEqSolCount_all_ones_Icc_one (by decide : 0 < 5) 1
  rw [h0]
  norm_num
  exact Real.exp_pos (-C)

end StandardLeanAxiomsBoundsAndSharpness

section BloomTheorem

private lemma intCast_zmod_injOn_Icc {N p : ℕ} (hNp : N < p) :
    Set.InjOn (Int.cast : ℤ → ZMod p) (Finset.Icc 1 (N : ℤ) : Set ℤ) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
  have hdvd : (p : ℤ) ∣ y - x := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp hxy
  by_contra hne
  have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hpos : 0 < (y - x).natAbs := Int.natAbs_pos.mpr hsub_ne
  have hdvd_nat : p ∣ (y - x).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  have hge_p : p ≤ (y - x).natAbs := Nat.le_of_dvd hpos hdvd_nat
  have hlt_N : (y - x).natAbs < N := by omega
  omega

private lemma linEqSolCount_eq_zmod_of_subset_Icc {s N p : ℕ} (a : Fin s → ℤ)
    {A : Finset ℤ} (hA : A ⊆ Finset.Icc 1 (N : ℤ))
    (hNp : N < p) (hp_gt : (∑ i, (a i).natAbs) * N < p) :
    Finset.linEqSolCount a A =
      ZMod.linEqSolCount (fun i ↦ (a i : ZMod p)) (A.image (Int.cast : ℤ → ZMod p)) := by
  classical
  rw [Finset.linEqSolCount_def, ZMod.linEqSolCount_def]
  have hinj_A : Set.InjOn (Int.cast : ℤ → ZMod p) (A : Set ℤ) :=
    (intCast_zmod_injOn_Icc hNp).mono (Finset.coe_subset.mpr hA)
  refine Finset.card_bij (fun x _ i ↦ (x i : ZMod p)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun i ↦ Finset.mem_image_of_mem _ (hx.1 i), ?_⟩
    have hcast : ∑ i : Fin s, (a i : ZMod p) * (x i : ZMod p) =
        ((∑ i : Fin s, a i * x i : ℤ) : ZMod p) := by
      push_cast; rfl
    rw [hcast, hx.2, Int.cast_zero]
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx₁ hx₂
    ext i
    exact hinj_A (hx₁.1 i) (hx₂.1 i) (congr_fun heq i)
  · intro y hy
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
    have hex : ∀ i : Fin s, ∃ z ∈ A, (z : ZMod p) = y i :=
      fun i ↦ Finset.mem_image.mp (hy.1 i)
    choose x hx_mem hx_cast using hex
    refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx_mem, ?_⟩, funext hx_cast⟩
    have hmod : ((∑ i : Fin s, a i * x i : ℤ) : ZMod p) = 0 := by
      calc ((∑ i : Fin s, a i * x i : ℤ) : ZMod p)
          = ∑ i : Fin s, (a i : ZMod p) * (x i : ZMod p) := by push_cast; rfl
        _ = ∑ i : Fin s, (a i : ZMod p) * y i := by simp_rw [hx_cast]
        _ = 0 := hy.2
    have hdvd : (p : ℤ) ∣ ∑ i : Fin s, a i * x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
    have habs_le : |∑ i : Fin s, a i * x i| ≤ (((∑ i, (a i).natAbs) * N : ℕ) : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxi := Finset.mem_Icc.mp (hA (hx_mem i))
      have hx_abs : |x i| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, hxi.2⟩
      rw [abs_mul, Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left hx_abs (Nat.cast_nonneg _)
    rw [Int.abs_eq_natAbs] at habs_le
    have hnat_le : (∑ i : Fin s, a i * x i).natAbs ≤ (∑ i, (a i).natAbs) * N :=
      Int.ofNat_le.mp habs_le
    by_contra hsum_ne
    have hpos : 0 < (∑ i : Fin s, a i * x i).natAbs := Int.natAbs_pos.mpr hsum_ne
    have hdvd_nat : p ∣ (∑ i : Fin s, a i * x i).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hdvd
    have hge_p : p ≤ (∑ i : Fin s, a i * x i).natAbs := Nat.le_of_dvd hpos hdvd_nat
    omega

private lemma polylog_fifteenth_le_rpow {M : ℕ} (hM : 1 ≤ M) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Real.log (4 / (δ / (2 * (M : ℝ))))) ^ 15 ≤
      (15 / β) ^ 15 * (8 * (M : ℝ)) ^ β * δ ^ (-β) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hquot_eq : 4 / (δ / (2 * (M : ℝ))) = 8 * (M : ℝ) / δ := by
    field_simp [hδ.ne', hM_pos.ne']
    ring
  rw [hquot_eq]
  have hx_ge1 : 1 ≤ 8 * (M : ℝ) / δ := (one_le_div hδ).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (8 * (M : ℝ) / δ) := Real.log_nonneg hx_ge1
  have hlog_bd : Real.log (8 * (M : ℝ) / δ) ≤ (15 / β) * (8 * (M : ℝ) / δ) ^ (β / 15) := by
    have h := Real.log_le_rpow_div (by positivity : 0 ≤ 8 * (M : ℝ) / δ)
      (by positivity : 0 < β / 15)
    calc Real.log (8 * (M : ℝ) / δ)
        ≤ (8 * (M : ℝ) / δ) ^ (β / 15) / (β / 15) := h
      _ = (15 / β) * (8 * (M : ℝ) / δ) ^ (β / 15) := by ring
  have hpow15 : ((8 * (M : ℝ) / δ) ^ (β / 15)) ^ (15 : ℕ) =
      (8 * (M : ℝ)) ^ β * δ ^ (-β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp_eq : β / 15 * ((15 : ℕ) : ℝ) = β := by push_cast; ring
    rw [hexp_eq, div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
  calc (Real.log (8 * (M : ℝ) / δ)) ^ 15
      ≤ ((15 / β) * (8 * (M : ℝ) / δ) ^ (β / 15)) ^ 15 :=
        pow_le_pow_left₀ hlog_nn hlog_bd 15
    _ = (15 / β) ^ 15 * ((8 * (M : ℝ) / δ) ^ (β / 15)) ^ 15 := mul_pow _ _ 15
    _ = (15 / β) ^ 15 * (8 * (M : ℝ)) ^ β * δ ^ (-β) := by rw [hpow15]; ring

/-- **Bloom's Translation-Invariant Equation Theorem** (Bloom 2012): given $s \ge 5$, nonzero
integer coefficients $a_1, \dots, a_s \in \mathbb{Z} \setminus \{0\}$ satisfying
$\sum_{i=1}^s a_i = 0$, and $\varepsilon > 0$, there exists $C > 0$ depending only on $s$, $a$,
and $\varepsilon$ such that for all $N \in \mathbb{N}$, $\delta > 0$, and
$A \subseteq \{1, \dots, N\}$ with $|A| \ge \delta N$,
\[
  \exp\!\Bigl(-C\,\delta^{-\frac{1}{s-2}-\varepsilon}\Bigr) N^{s-1} \le N_a(A).
\] -/
theorem bloom_translation_invariant_equation {s : ℕ} (hs : 5 ≤ s) (a : Fin s → ℤ)
    (ha_ne : ∀ i, a i ≠ 0) (ha_sum : ∑ i, a i = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (δ : ℝ), 0 < δ → ∀ A ⊆ Finset.Icc 1 (N : ℤ),
        δ * (N : ℝ) ≤ #A →
          Real.exp (-C * δ ^ (-(1 / ((s : ℝ) - 2) + ε))) * (N : ℝ) ^ (s - 1) ≤
            (linEqSolCount a A : ℝ) := by
  classical
  let M : ℕ := ∑ i : Fin s, (a i).natAbs
  have hM_ge1 : 1 ≤ M := by
    calc 1 ≤ (a ⟨0, by omega⟩).natAbs := Int.natAbs_pos.mpr (ha_ne ⟨0, by omega⟩)
      _ ≤ M := Finset.single_le_sum (f := fun i : Fin s ↦ (a i).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hs_real : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  let B_coeff : ℝ := (s : ℝ) + ((∏ i : Fin s, a i).natAbs : ℝ)
  have hBc_pos : 0 < B_coeff := by
    have : (0 : ℝ) ≤ ((∏ i : Fin s, a i).natAbs : ℝ) := Nat.cast_nonneg _
    dsimp only [B_coeff]; linarith
  let K₀ : ℝ := 10 ^ 43 * B_coeff ^ 5
  have hK₀_pos : 0 < K₀ := by positivity
  let β : ℝ := 1 / ((s : ℝ) - 2) + ε
  have hβ_pos : 0 < β := add_pos (div_pos zero_lt_one (by linarith)) hε
  let C : ℝ := K₀ * (15 / β) ^ 15 * (8 * (M : ℝ)) ^ β
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  refine ⟨C, by positivity, fun N δ hδ A hA hden ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rw [Nat.cast_zero, zero_pow (by omega : s - 1 ≠ 0), mul_zero]
    exact Nat.cast_nonneg _
  · have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hA_le_N : #A ≤ N := by
      have h1 := Finset.card_le_card hA
      rwa [Int.card_Icc, show (N : ℤ) + 1 - 1 = (N : ℤ) by ring, Int.toNat_natCast] at h1
    have hδ_le1 : δ ≤ 1 := by
      have hmul : δ * (N : ℝ) ≤ 1 * (N : ℝ) := by
        rw [one_mul]; exact hden.trans (Nat.cast_le.mpr hA_le_N)
      exact le_of_mul_le_mul_right hmul hN_posR
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (M * N) (Nat.mul_ne_zero (by omega) hN_pos.ne')
    let _ : Fact p.Prime := ⟨hp_prime⟩
    have hNp : N < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left N hM_ge1) hp_gt
    have ha_p : ∀ i : Fin s, (a i : ZMod p) ≠ 0 := fun i h0 ↦ by
      have hdvd : (p : ℤ) ∣ a i := (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp h0
      have hdvd_nat : p ∣ (a i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdvd
      have hai_pos : 0 < (a i).natAbs := Int.natAbs_pos.mpr (ha_ne i)
      have hp_le_ai : p ≤ (a i).natAbs := Nat.le_of_dvd hai_pos hdvd_nat
      have hai_le_M : (a i).natAbs ≤ M :=
        Finset.single_le_sum (f := fun j : Fin s ↦ (a j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hM_le_MN : M ≤ M * N := Nat.le_mul_of_pos_right M hN_pos
      omega
    set A₀ : Finset (ZMod p) := A.image (Int.cast : ℤ → ZMod p)
    have hA₀_card : A₀.card = #A :=
      Finset.card_image_of_injOn ((intCast_zmod_injOn_Icc hNp).mono (Finset.coe_subset.mpr hA))
    let α₀ : ℝ := δ / (2 * (M : ℝ))
    have hα₀_pos : 0 < α₀ := by positivity
    have hA₀_dens : α₀ * (p : ℝ) ≤ (A₀.card : ℝ) := by
      have hp_le_real : (p : ℝ) ≤ 2 * (M : ℝ) * (N : ℝ) := by
        have hcast : (p : ℝ) ≤ ((2 * (M * N) : ℕ) : ℝ) := Nat.cast_le.mpr hp_le
        push_cast at hcast
        linarith
      calc α₀ * (p : ℝ)
          ≤ (δ / (2 * (M : ℝ))) * (2 * (M : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hp_le_real hα₀_pos.le
        _ = δ * (N : ℝ) := by field_simp [hM_pos_real.ne']
        _ ≤ (#A : ℝ) := hden
        _ = (A₀.card : ℝ) := by rw [hA₀_card]
    have hsol_zmod :=
      ZMod.exp_neg_polylog_mul_pow_le_linEqSolCount hs a ha_p ha_sum hα₀_pos hA₀_dens
    have hsol_eq : Finset.linEqSolCount a A =
        ZMod.linEqSolCount (fun i ↦ (a i : ZMod p)) A₀ :=
      linEqSolCount_eq_zmod_of_subset_Icc a hA hNp hp_gt
    have hexp_le :
        Real.exp (-C * δ ^ (-β)) ≤
          Real.exp (-10 ^ 43 * B_coeff ^ 5 * (Real.log (4 / α₀)) ^ 15) := by
      refine Real.exp_le_exp.mpr ?_
      have hlog15 := polylog_fifteenth_le_rpow hM_ge1 hβ_pos hδ hδ_le1
      have hmul := mul_le_mul_of_nonneg_left hlog15 hK₀_pos.le
      have hK_eq : K₀ * ((15 / β) ^ 15 * (8 * (M : ℝ)) ^ β * δ ^ (-β)) = C * δ ^ (-β) := by
        dsimp only [C]; ring
      have hLHS_eq : -10 ^ 43 * B_coeff ^ 5 * (Real.log (4 / α₀)) ^ 15 =
          -(K₀ * (Real.log (4 / (δ / (2 * (M : ℝ))))) ^ 15) := by
        dsimp only [K₀, α₀]; ring
      linarith
    have hpow_le : (N : ℝ) ^ (s - 1) ≤ (p : ℝ) ^ (s - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hNp.le) (s - 1)
    rw [hsol_eq]
    calc Real.exp (-C * δ ^ (-β)) * (N : ℝ) ^ (s - 1)
        ≤ Real.exp (-10 ^ 43 * B_coeff ^ 5 * (Real.log (4 / α₀)) ^ 15) * (p : ℝ) ^ (s - 1) :=
          mul_le_mul hexp_le hpow_le (by positivity) (Real.exp_pos _).le
      _ ≤ (ZMod.linEqSolCount (fun i ↦ (a i : ZMod p)) A₀ : ℝ) := hsol_zmod

/-- Translated-interval form of Bloom's theorem: for any base integer $b \in \mathbb{Z}$, length
$N \in \mathbb{N}$, and $A \subseteq (b, b + N] \cap \mathbb{Z}$ with $|A| \ge \delta N$
($\delta > 0$), $N_a(A) \ge \exp(-C \delta^{-1/(s-2)-\varepsilon}) N^{s-1}$. -/
theorem bloom_translation_invariant_equation_Ioc {s : ℕ} (hs : 5 ≤ s) (a : Fin s → ℤ)
    (ha_ne : ∀ i, a i ≠ 0) (ha_sum : ∑ i, a i = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℤ) (N : ℕ) (δ : ℝ), 0 < δ → ∀ A ⊆ Finset.Ioc b (b + N),
        δ * (N : ℝ) ≤ #A →
          Real.exp (-C * δ ^ (-(1 / ((s : ℝ) - 2) + ε))) * (N : ℝ) ^ (s - 1) ≤
            (linEqSolCount a A : ℝ) := by
  obtain ⟨C, hC, hbloom⟩ := bloom_translation_invariant_equation hs a ha_ne ha_sum hε
  refine ⟨C, hC, fun b N δ hδ A hA hden ↦ ?_⟩
  let A' : Finset ℤ := A.image ((-b) + ·)
  have hA'_sub : A' ⊆ Finset.Icc 1 (N : ℤ) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxb := Finset.mem_Ioc.mp (hA hx)
    rw [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  have hA'_card : #A' = #A := Finset.card_image_of_injective A (add_right_injective (-b))
  have hA_eq : A = A'.image (b + ·) := by
    ext x
    simp only [A', Finset.mem_image]
    constructor
    · intro hx; exact ⟨(-b) + x, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
      rw [show b + ((-b) + y) = y by ring] at hyx
      exact hyx ▸ hy
  have hsol : linEqSolCount a A = linEqSolCount a A' := by
    conv_lhs => rw [hA_eq]
    exact linEqSolCount_image_add_left ha_sum b A'
  rw [hsol]
  exact hbloom N δ hδ A' hA'_sub (by rwa [hA'_card])

/-- Existence of a non-diagonal solution $x \in A^s$ to $\sum_{i=1}^s a_i x_i = 0$ for dense
subsets $A \subseteq (b, b + N] \cap \mathbb{Z}$ once $N$ is sufficiently large in terms of the
density $\delta$. -/
theorem exists_nondiagonal_linEq_mem_of_density {s : ℕ} (hs : 5 ≤ s) (a : Fin s → ℤ)
    (ha_ne : ∀ i, a i ≠ 0) (ha_sum : ∑ i, a i = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℤ) (N : ℕ) (δ : ℝ), 0 < δ → ∀ A ⊆ Finset.Ioc b (b + N),
        δ * (N : ℝ) ≤ #A →
        Real.exp (C * δ ^ (-(1 / ((s : ℝ) - 2) + ε))) < (N : ℝ) ^ (s - 2) →
          ∃ x : Fin s → ℤ, (∀ i, x i ∈ A) ∧ ∑ i, a i * x i = 0 ∧ ∃ i j, x i ≠ x j := by
  obtain ⟨C, hC, hbloom⟩ := bloom_translation_invariant_equation_Ioc hs a ha_ne ha_sum hε
  refine ⟨C, hC, fun b N δ hδ A hA hden hN_large ↦ ?_⟩
  have hsol_ge := hbloom b N δ hδ A hA hden
  have hN_pos : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_gt
    · have hpow : (0 : ℝ) ^ (s - 2) = 0 := zero_pow (by omega)
      have hexp : 0 < Real.exp (C * δ ^ (-(1 / ((s : ℝ) - 2) + ε))) := Real.exp_pos _
      rw [Nat.cast_zero, hpow] at hN_large
      linarith
    · exact Nat.cast_pos.mpr hN_gt
  have hlt_real : (N : ℝ) < (linEqSolCount a A : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hN_large hN_pos
    have hpow_eq : (N : ℝ) * (N : ℝ) ^ (s - 2) = (N : ℝ) ^ (s - 1) := by
      calc (N : ℝ) * (N : ℝ) ^ (s - 2) = (N : ℝ) ^ ((s - 2) + 1) := (pow_succ' _ _).symm
        _ = (N : ℝ) ^ (s - 1) := by congr 1; omega
    rw [hpow_eq] at hmul
    have hexp_pos : 0 < Real.exp (C * δ ^ (-(1 / ((s : ℝ) - 2) + ε))) := Real.exp_pos _
    have hdiv : (N : ℝ) < Real.exp (-C * δ ^ (-(1 / ((s : ℝ) - 2) + ε))) * (N : ℝ) ^ (s - 1) := by
      rw [neg_mul, Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ hexp_pos]
      exact hmul
    exact hdiv.trans_le hsol_ge
  have hcard_le : #A ≤ N := by
    have h1 := Finset.card_le_card hA
    rwa [Int.card_Ioc, show b + (N : ℤ) - b = (N : ℤ) by ring, Int.toNat_natCast] at h1
  have hA_lt : #A < linEqSolCount a A := by
    exact_mod_cast (Nat.cast_le.mpr hcard_le).trans_lt hlt_real
  let sols := (Fintype.piFinset fun _ : Fin s ↦ A).filter fun x ↦ ∑ i, a i * x i = 0
  let diag : Finset (Fin s → ℤ) := A.image fun y _ ↦ y
  have hdiag_card : #diag ≤ #A := Finset.card_image_le
  have hnot_sub : ¬ sols ⊆ diag := by
    intro hsub
    have hle := (Finset.card_le_card hsub).trans hdiag_card
    change linEqSolCount a A ≤ #A at hle
    omega
  obtain ⟨x, hx_sol, hx_not_diag⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx_sol
  refine ⟨x, hx_sol.1, hx_sol.2, ?_⟩
  by_contra! hall_eq
  apply hx_not_diag
  rw [Finset.mem_image]
  let i₀ : Fin s := ⟨0, by omega⟩
  refine ⟨x i₀, hx_sol.1 i₀, ?_⟩
  ext i
  exact hall_eq i₀ i

end BloomTheorem

end Finset
