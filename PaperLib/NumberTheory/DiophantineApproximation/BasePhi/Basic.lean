module

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Base-$\varphi$ Numeration, Golden Mean Flips, and Bergman Words

Real powers of the golden ratio $\varphi = (1 + \sqrt{5}) / 2$ satisfy $\varphi^{n + 2} =
\varphi^{n + 1} + \varphi^n$ ($n \in \mathbb{Z}$). Finite subsets $S \subseteq \mathbb{Z}$ evaluate
in **base $\varphi$** via $\mathrm{eval}(S) = \sum_{i \in S} \varphi^i$, and the **Bergman
condition** ($\forall i \in S,\; i + 1 \notin S$) makes finite representations unique over
$\mathbb{R}$. **Reverse golden mean flips** ($\{i, i - 1\} \mapsto \{i + 1\}$ for $i + 1 \notin S$)
strictly decrease cardinality while preserving evaluation and raising extreme indices, yielding
confluent normalization and George Bergman's theorem (1957) on $\mathbb{N}$, together with
radix-free **Bergman words**, positive zero-gap block decompositions, and an injective embedding
into `FreeGroup Bool`.

## Main declarations

* `PaperLib.Real.goldenRatio_zpow_add_two`, `PaperLib.Real.goldenRatio_zpow_sub`,
  `PaperLib.Real.two_mul_goldenRatio_zpow`, `PaperLib.Real.goldenRatio_zpow_eq_intFib`,
  `PaperLib.Real.goldenRatio_pow_eq_fib`, `PaperLib.Real.goldenRatio_pow_add_goldenConj_pow`,
  `PaperLib.Real.goldenRatio_even_pow_add_zpow_neg`,
  `PaperLib.Real.goldenRatio_odd_pow_sub_zpow_neg`: integer-power recurrences and Fibonacci–Lucas
  formulas.
* `PaperLib.BasePhi.eval`, `PaperLib.BasePhi.finsetEquivDigits`, `PaperLib.BasePhi.IsBergman`,
  `PaperLib.BasePhi.eval_lt_zpow_of_isBergman`, `PaperLib.BasePhi.eq_of_isBergman_of_eval_eq`:
  evaluation, binary digit bijection, Bergman non-adjacency, tail bound, and real uniqueness.
* `PaperLib.BasePhi.CanFlip`, `PaperLib.BasePhi.flipAt`, `PaperLib.BasePhi.FlipStep`,
  `PaperLib.BasePhi.CanRevFlip`, `PaperLib.BasePhi.revFlipAt`, `PaperLib.BasePhi.RevFlipStep`,
  `PaperLib.BasePhi.exists_isBergman_reflTransGen_revFlipStep`,
  `PaperLib.BasePhi.reflTransGen_revFlipStep_of_isBergman_of_eval_eq`,
  `PaperLib.BasePhi.reflTransGen_flipStep_of_isBergman_of_eval_eq`: flips, duality, invariants, and
  confluence to Bergman normal form.
* `PaperLib.BasePhi.exists_isBergman_eval_add_zpow`, `PaperLib.Nat.existsUnique_bergmanRep`,
  `PaperLib.Nat.bergmanRep`, `PaperLib.Nat.bergmanLeft`, `PaperLib.Nat.bergmanRight`: Bergman
  representations on $\mathbb{N}$, small values
  `PaperLib.Nat.bergmanRep_zero`..`PaperLib.Nat.bergmanRep_six`, and extreme-index sign bounds.
* `PaperLib.BasePhi.toWord`, `PaperLib.BasePhi.ofWordAt`, `PaperLib.Nat.bergmanWord`,
  `PaperLib.BasePhi.wordBlocks`, `PaperLib.BasePhi.wordGaps`,
  `PaperLib.BasePhi.EndsWithZeroBlock`, `PaperLib.BasePhi.toFreeGroup`: radix-free binary words,
  round-trip reconstruction, block-gap decompositions, terminal zero-block uniqueness, and
  injective free-group word evaluation.
-/

public section

namespace PaperLib.Real

open _root_.Real

/-! ### Integer powers of the golden ratio and Fibonacci–Lucas identities -/

/-- Two-step recurrence $\varphi^{n + 2} = \varphi^{n + 1} + \varphi^n$ ($n \in \mathbb{Z}$). -/
theorem goldenRatio_zpow_add_two (n : ℤ) :
    goldenRatio ^ (n + 2) = goldenRatio ^ (n + 1) + goldenRatio ^ n := by
  have hne : goldenRatio ≠ 0 := goldenRatio_ne_zero
  calc
    goldenRatio ^ (n + 2) = goldenRatio ^ n * goldenRatio ^ (2 : ℤ) := zpow_add₀ hne n 2
    _ = goldenRatio ^ n * (goldenRatio + 1) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, goldenRatio_sq]
    _ = goldenRatio ^ n * goldenRatio ^ (1 : ℤ) + goldenRatio ^ n := by rw [zpow_one]; ring
    _ = goldenRatio ^ (n + 1) + goldenRatio ^ n := by rw [← zpow_add₀ hne n 1]

/-- Difference identity $\varphi^{n + 1} - \varphi^n = \varphi^{n - 1}$ ($n \in \mathbb{Z}$). -/
theorem goldenRatio_zpow_sub (n : ℤ) :
    goldenRatio ^ (n + 1) - goldenRatio ^ n = goldenRatio ^ (n - 1) := by
  have h := goldenRatio_zpow_add_two (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h; linarith

/-- Carry identity $2 \varphi^k = \varphi^{k + 1} + \varphi^{k - 2}$ ($k \in \mathbb{Z}$). -/
theorem two_mul_goldenRatio_zpow (k : ℤ) :
    2 * goldenRatio ^ k = goldenRatio ^ (k + 1) + goldenRatio ^ (k - 2) := by
  have h1 := goldenRatio_zpow_add_two (k - 1)
  have h2 := goldenRatio_zpow_add_two (k - 2)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h1
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h2; linarith

/-- Expansion $\varphi^n = F_n \varphi + F_{n - 1}$ ($n \in \mathbb{Z}$) over $\mathbb{Z}$. -/
theorem goldenRatio_zpow_eq_intFib (n : ℤ) :
    goldenRatio ^ n = (Int.fib n : ℝ) * goldenRatio + (Int.fib (n - 1) : ℝ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    set m : ℤ := (k : ℤ)
    change goldenRatio ^ m = (Int.fib m : ℝ) * goldenRatio + (Int.fib (m - 1) : ℝ) at ih
    have hfib : (Int.fib (m + 1) : ℝ) = Int.fib (m - 1) + Int.fib m := by
      have h := Int.fib_add_two (m - 1)
      rw [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at h; exact_mod_cast h
    calc
      goldenRatio ^ (m + 1) =
          (Int.fib m : ℝ) * goldenRatio ^ 2 + (Int.fib (m - 1) : ℝ) * goldenRatio := by
        rw [zpow_add_one₀ goldenRatio_ne_zero m, ih]; ring
      _ = (Int.fib (m + 1) : ℝ) * goldenRatio + (Int.fib (m + 1 - 1) : ℝ) := by
        rw [goldenRatio_sq, hfib, add_sub_cancel_right]; ring
  | pred k ih =>
    set m : ℤ := -(k : ℤ)
    change goldenRatio ^ m = (Int.fib m : ℝ) * goldenRatio + (Int.fib (m - 1) : ℝ) at ih
    have hfib : (Int.fib m : ℝ) = Int.fib (m - 2) + Int.fib (m - 1) := by
      have h := Int.fib_add_two (m - 2)
      rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at h; exact_mod_cast h
    apply mul_right_cancel₀ goldenRatio_ne_zero
    calc
      goldenRatio ^ (m - 1) * goldenRatio =
          ((Int.fib (m - 2) : ℝ) + Int.fib (m - 1)) * goldenRatio + Int.fib (m - 1) := by
        rw [← zpow_add_one₀ goldenRatio_ne_zero (m - 1), sub_add_cancel, ih, hfib]
      _ = (Int.fib (m - 1) : ℝ) * (goldenRatio + 1) + (Int.fib (m - 2) : ℝ) * goldenRatio := by ring
      _ = ((Int.fib (m - 1) : ℝ) * goldenRatio + Int.fib (m - 1 - 1)) * goldenRatio := by
        rw [← goldenRatio_sq, show m - 1 - 1 = m - 2 by omega]; ring

/-- For $1 \le n$, $\varphi^n = F_n \varphi + F_{n - 1}$ in terms of natural Fibonacci numbers. -/
theorem goldenRatio_pow_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    goldenRatio ^ n = (Nat.fib n : ℝ) * goldenRatio + (Nat.fib (n - 1) : ℝ) := by
  have h := goldenRatio_zpow_eq_intFib n
  rwa [zpow_natCast, Int.fib_natCast, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    Int.fib_natCast] at h

/-- Binet's trace formula $\varphi^n + \psi^n = L_n$ for the companion Lucas sequence. -/
theorem goldenRatio_pow_add_goldenConj_pow (n : ℕ) :
    goldenRatio ^ n + goldenConj ^ n = (Nat.lucas n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [Nat.lucas_zero]
  | one => simp [Nat.lucas_one]
  | more k ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ← ih0, ← ih1]
    calc
      goldenRatio ^ (k + 2) + goldenConj ^ (k + 2)
        = goldenRatio ^ k * goldenRatio ^ 2 + goldenConj ^ k * goldenConj ^ 2 := by ring
      _ = goldenRatio ^ k * (goldenRatio + 1) + goldenConj ^ k * (goldenConj + 1) := by
        rw [goldenRatio_sq, goldenConj_sq]
      _ = goldenRatio ^ k + goldenConj ^ k + (goldenRatio ^ (k + 1) + goldenConj ^ (k + 1)) := by
        ring

/-- Symmetric even Lucas identity $\varphi^{2 n} + \varphi^{-2 n} = L_{2 n}$. -/
theorem goldenRatio_even_pow_add_zpow_neg (n : ℕ) :
    goldenRatio ^ (2 * n) + goldenRatio ^ (-(2 * (n : ℤ))) = (Nat.lucas (2 * n) : ℝ) := by
  have hpsi : goldenConj = -goldenRatio⁻¹ := by linarith [inv_goldenRatio]
  have heven : goldenConj ^ (2 * n) = goldenRatio ^ (-(2 * (n : ℤ))) := by
    rw [hpsi, pow_mul, neg_sq, ← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg, Nat.cast_mul,
      Nat.cast_ofNat]
  rw [← heven]; exact goldenRatio_pow_add_goldenConj_pow (2 * n)

/-- Antisymmetric odd Lucas identity $\varphi^{2 n + 1} - \varphi^{-(2 n + 1)} = L_{2 n + 1}$. -/
theorem goldenRatio_odd_pow_sub_zpow_neg (n : ℕ) :
    goldenRatio ^ (2 * n + 1) - goldenRatio ^ (-(2 * (n : ℤ) + 1)) =
      (Nat.lucas (2 * n + 1) : ℝ) := by
  have hpsi : goldenConj = -goldenRatio⁻¹ := by linarith [inv_goldenRatio]
  have hodd : goldenConj ^ (2 * n + 1) = -goldenRatio ^ (-(2 * (n : ℤ) + 1)) := by
    rw [hpsi, Odd.neg_pow ⟨n, rfl⟩, inv_pow, ← zpow_natCast, ← zpow_neg]; push_cast; rfl
  linarith [goldenRatio_pow_add_goldenConj_pow (2 * n + 1)]

end PaperLib.Real

namespace PaperLib.BasePhi

/-! ### Support sets, base-$\varphi$ evaluation, digit equivalence, and Bergman condition -/

/-- Base-$\varphi$ real evaluation $\sum_{i \in S} \varphi^i$ of a finite support set $S$. -/
noncomputable def eval (S : Finset ℤ) : ℝ := ∑ i ∈ S, Real.goldenRatio ^ i

/-- Explicit sum formula for `PaperLib.BasePhi.eval`. -/
theorem eval_def (S : Finset ℤ) : eval S = ∑ i ∈ S, Real.goldenRatio ^ i := by rfl

/-- Evaluation of the empty support set is $0$. -/
@[simp, grind =] theorem eval_empty : eval ∅ = 0 := Finset.sum_empty

/-- Evaluation of a singleton support set $\{i\}$ is $\varphi^i$. -/
@[simp, grind =] theorem eval_singleton (i : ℤ) : eval {i} = Real.goldenRatio ^ i :=
  Finset.sum_singleton _ _

/-- Inserting a fresh exponent $i \notin S$ adds $\varphi^i$ to `PaperLib.BasePhi.eval S`. -/
theorem eval_insert {S : Finset ℤ} {i : ℤ} (hi : i ∉ S) :
    eval (insert i S) = Real.goldenRatio ^ i + eval S := Finset.sum_insert hi

/-- Base-$\varphi$ evaluation is additive across disjoint finite support sets. -/
theorem eval_union {S₁ S₂ : Finset ℤ} (h : Disjoint S₁ S₂) :
    eval (S₁ ∪ S₂) = eval S₁ + eval S₂ := Finset.sum_union h

/-- Every finite support set has nonnegative base-$\varphi$ evaluation. -/
theorem eval_nonneg (S : Finset ℤ) : 0 ≤ eval S :=
  Finset.sum_nonneg fun i _ ↦ le_of_lt (zpow_pos Real.goldenRatio_pos i)

/-- Every nonempty finite support set has strictly positive base-$\varphi$ evaluation. -/
theorem eval_pos_of_nonempty {S : Finset ℤ} (hS : S.Nonempty) : 0 < eval S :=
  Finset.sum_pos (fun i _ ↦ zpow_pos Real.goldenRatio_pos i) hS

/-- The base-$\varphi$ evaluation of $S$ vanishes if and only if $S = \emptyset$. -/
@[simp, grind =] theorem eval_eq_zero_iff {S : Finset ℤ} : eval S = 0 ↔ S = ∅ :=
  ⟨fun h ↦ by
    by_contra hne
    exact (ne_of_gt (eval_pos_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne))) h,
    fun h ↦ h ▸ eval_empty⟩

/-- Canonical bijection between finite integer support sets `Finset ℤ` and finitely supported
binary digit sequences `{ d : ℤ →₀ ℕ // ∀ i, d i ≤ 1 }`. -/
noncomputable def finsetEquivDigits : Finset ℤ ≃ { d : ℤ →₀ ℕ // ∀ i, d i ≤ 1 } where
  toFun S :=
    ⟨Finsupp.onFinset S (fun i ↦ if i ∈ S then 1 else 0)
        (fun i hi ↦ by by_cases h : i ∈ S <;> simp_all),
      fun i ↦ by simp only [Finsupp.onFinset_apply]; split_ifs <;> omega⟩
  invFun d := d.1.support
  left_inv S := by ext i; simp [Finsupp.mem_support_iff]
  right_inv := fun ⟨d, hd⟩ ↦ by
    ext i; simp only [Finsupp.onFinset_apply, Finsupp.mem_support_iff]
    have := hd i; split_ifs <;> omega

/-- Indicator-value formula for `PaperLib.BasePhi.finsetEquivDigits`. -/
@[simp] theorem finsetEquivDigits_apply (S : Finset ℤ) (i : ℤ) :
    (finsetEquivDigits S).1 i = if i ∈ S then 1 else 0 := by rfl

/-- The support of `PaperLib.BasePhi.finsetEquivDigits S` recovers $S$. -/
@[simp] theorem support_finsetEquivDigits (S : Finset ℤ) :
    (finsetEquivDigits S).1.support = S := finsetEquivDigits.symm_apply_apply S

/-- The inverse of `PaperLib.BasePhi.finsetEquivDigits` takes the support of the digit sequence. -/
@[simp] theorem finsetEquivDigits_symm_apply (d : { d : ℤ →₀ ℕ // ∀ i, d i ≤ 1 }) :
    finsetEquivDigits.symm d = d.1.support := by rfl

/-- Evaluating a finitely supported $\{0, 1\}$ digit sequence against powers of $\varphi$ agrees
with `PaperLib.BasePhi.eval` on its support set `finsetEquivDigits.symm d`. -/
theorem sum_digits_eq_eval_symm (d : { d : ℤ →₀ ℕ // ∀ i, d i ≤ 1 }) :
    ∑ i ∈ d.1.support, (d.1 i : ℝ) * Real.goldenRatio ^ i = eval (finsetEquivDigits.symm d) := by
  rw [finsetEquivDigits_symm_apply, eval_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : d.1 i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hle : d.1 i ≤ 1 := d.2 i
  have h1 : d.1 i = 1 := by omega
  simp [h1]

/-- **Bergman condition**: $S \subseteq \mathbb{Z}$ contains no two consecutive integers. -/
@[expose] def IsBergman (S : Finset ℤ) : Prop := ∀ i ∈ S, i + 1 ∉ S

/-- Decidability of `PaperLib.BasePhi.IsBergman` on finite integer sets. -/
instance instDecidableIsBergman (S : Finset ℤ) : Decidable (IsBergman S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, i + 1 ∉ S))

/-- Unfolding characterization of `PaperLib.BasePhi.IsBergman`. -/
theorem isBergman_def (S : Finset ℤ) : IsBergman S = ∀ i ∈ S, i + 1 ∉ S := rfl

/-- Equivalence characterization of `PaperLib.BasePhi.IsBergman`. -/
@[grind =] theorem isBergman_iff {S : Finset ℤ} : IsBergman S ↔ ∀ i ∈ S, i + 1 ∉ S := Iff.rfl

/-- The empty set satisfies `PaperLib.BasePhi.IsBergman`. -/
theorem isBergman_empty : IsBergman ∅ := by simp [isBergman_iff]

/-- Every singleton $\{i\}$ satisfies `PaperLib.BasePhi.IsBergman`. -/
theorem isBergman_singleton (i : ℤ) : IsBergman {i} := by simp [isBergman_iff]

/-- Any subset of a Bergman support set is a Bergman support set. -/
theorem IsBergman.subset {S T : Finset ℤ} (hT : IsBergman T) (hST : S ⊆ T) : IsBergman S :=
  fun i hi hi1 ↦ hT i (hST hi) (hST hi1)

/-- Erasing an element preserves `PaperLib.BasePhi.IsBergman`. -/
theorem IsBergman.erase {S : Finset ℤ} (hS : IsBergman S) (i : ℤ) : IsBergman (S.erase i) :=
  hS.subset (Finset.erase_subset i S)

/-- **Bergman tail bound**: if $S$ satisfies `IsBergman` and every element of $S$ is at most
$m - 1$, then $\mathrm{eval}(S) < \varphi^m$. -/
theorem eval_lt_zpow_of_isBergman {S : Finset ℤ} {m : ℤ} (hB : IsBergman S)
    (hm : ∀ i ∈ S, i ≤ m - 1) : eval S < Real.goldenRatio ^ m := by
  suffices ∀ n : ℕ, ∀ {T : Finset ℤ} {k : ℤ}, T.card = n → IsBergman T →
      (∀ i ∈ T, i ≤ k - 1) → eval T < Real.goldenRatio ^ k from this S.card rfl hB hm
  intro n; induction n with
  | zero =>
    intro T k hcard _ _
    rw [Finset.card_eq_zero.mp hcard, eval_empty]; exact zpow_pos Real.goldenRatio_pos k
  | succ n ih =>
    intro T k hcard hBT hkT
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    set M := T.max' hne
    have hM : M ∈ T := Finset.max'_mem T hne
    have hMk : M ≤ k - 1 := hkT M hM
    have hM1 : M - 1 ∉ T := fun hmem ↦ by
      have := hBT (M - 1) hmem; rw [sub_add_cancel] at this; exact this hM
    have hcard' : (T.erase M).card = n := by rw [Finset.card_erase_of_mem hM, hcard]; rfl
    have hlt' : eval (T.erase M) < Real.goldenRatio ^ (M - 1) :=
      ih hcard' (hBT.erase M) fun i hi ↦ by
        have hiT := Finset.mem_of_mem_erase hi
        have hi_ne_M := Finset.ne_of_mem_erase hi
        have hi_le_M := Finset.le_max' T i hiT
        have hi_ne_M1 : i ≠ M - 1 := fun heq ↦ hM1 (heq ▸ hiT)
        omega
    have hevalT : eval T = Real.goldenRatio ^ M + eval (T.erase M) := by
      conv_lhs => rw [← Finset.insert_erase hM]
      exact eval_insert (Finset.notMem_erase M T)
    have hrec := PaperLib.Real.goldenRatio_zpow_add_two (M - 1)
    rw [show M - 1 + 2 = M + 1 by omega, show M - 1 + 1 = M by omega] at hrec
    have hmono : Real.goldenRatio ^ (M + 1) ≤ Real.goldenRatio ^ k :=
      zpow_le_zpow_right₀ (le_of_lt Real.one_lt_goldenRatio) (by omega)
    linarith

private theorem le_eval_of_mem {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) :
    Real.goldenRatio ^ i ≤ eval S := by
  conv_rhs => rw [← Finset.insert_erase hi]
  rw [eval_insert (Finset.notMem_erase i S)]; linarith [eval_nonneg (S.erase i)]

/-- **Uniqueness of Bergman representations over $\mathbb{R}$**: two finite Bergman support sets
with equal base-$\varphi$ evaluations coincide. -/
theorem eq_of_isBergman_of_eval_eq {S₁ S₂ : Finset ℤ} (h₁ : IsBergman S₁) (h₂ : IsBergman S₂)
    (heval : eval S₁ = eval S₂) : S₁ = S₂ := by
  by_contra hne
  set T₁ := S₁ \ S₂
  set T₂ := S₂ \ S₁
  have hevalT : eval T₁ = eval T₂ := by
    have e₁ : eval T₁ + eval (S₁ ∩ S₂) = eval S₁ := by
      rw [← eval_union (Finset.disjoint_sdiff_inter S₁ S₂), Finset.sdiff_union_inter]
    have e₂ : eval T₂ + eval (S₁ ∩ S₂) = eval S₂ := by
      rw [Finset.inter_comm, ← eval_union (Finset.disjoint_sdiff_inter S₂ S₁),
        Finset.sdiff_union_inter]
    linarith
  have hneU : (T₁ ∪ T₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne <| by
    ext x; have hx : x ∉ T₁ ∪ T₂ := by simp [hemp]
    simp only [T₁, T₂, Finset.mem_union, Finset.mem_sdiff] at hx; tauto
  set M := (T₁ ∪ T₂).max' hneU
  rcases Finset.mem_union.mp (Finset.max'_mem (T₁ ∪ T₂) hneU) with hM₁ | hM₂
  · have hM_not₂ : M ∉ T₂ := by simp only [T₁, T₂, Finset.mem_sdiff] at hM₁ ⊢; tauto
    have hlt : eval T₂ < Real.goldenRatio ^ M :=
      eval_lt_zpow_of_isBergman (h₂.subset Finset.sdiff_subset) fun j hj ↦ by
        have := Finset.le_max' (T₁ ∪ T₂) j (Finset.mem_union_right T₁ hj)
        have : j ≠ M := fun heq ↦ hM_not₂ (heq ▸ hj); omega
    linarith [le_eval_of_mem hM₁]
  · have hM_not₁ : M ∉ T₁ := by simp only [T₁, T₂, Finset.mem_sdiff] at hM₂ ⊢; tauto
    have hlt : eval T₁ < Real.goldenRatio ^ M :=
      eval_lt_zpow_of_isBergman (h₁.subset Finset.sdiff_subset) fun j hj ↦ by
        have := Finset.le_max' (T₁ ∪ T₂) j (Finset.mem_union_left T₂ hj)
        have : j ≠ M := fun heq ↦ hM_not₁ (heq ▸ hj); omega
    linarith [le_eval_of_mem hM₂]

/-! ### Golden mean flips and reverse golden mean flips -/

/-- Admissibility for expanding $\varphi^{i + 1} \mapsto \varphi^i + \varphi^{i - 1}$ at $i$. -/
@[expose] def CanFlip (S : Finset ℤ) (i : ℤ) : Prop := i + 1 ∈ S ∧ i ∉ S ∧ i - 1 ∉ S

/-- Decidability of `PaperLib.BasePhi.CanFlip`. -/
instance instDecidableCanFlip (S : Finset ℤ) (i : ℤ) : Decidable (CanFlip S i) :=
  inferInstanceAs (Decidable (i + 1 ∈ S ∧ i ∉ S ∧ i - 1 ∉ S))

/-- Unfolding characterization of `PaperLib.BasePhi.CanFlip`. -/
theorem canFlip_def (S : Finset ℤ) (i : ℤ) : CanFlip S i = (i + 1 ∈ S ∧ i ∉ S ∧ i - 1 ∉ S) := rfl

/-- Equivalence characterization of `PaperLib.BasePhi.CanFlip`. -/
@[grind =] theorem canFlip_iff {S : Finset ℤ} {i : ℤ} :
    CanFlip S i ↔ i + 1 ∈ S ∧ i ∉ S ∧ i - 1 ∉ S := Iff.rfl

/-- Result of a golden mean flip at index $i$: replace $i + 1$ by $i$ and $i - 1$. -/
@[expose] def flipAt (S : Finset ℤ) (i : ℤ) : Finset ℤ :=
  insert i (insert (i - 1) (S.erase (i + 1)))

/-- Unfolding formula for `PaperLib.BasePhi.flipAt`. -/
theorem flipAt_def (S : Finset ℤ) (i : ℤ) :
    flipAt S i = insert i (insert (i - 1) (S.erase (i + 1))) := rfl

/-- One-step golden mean flip relation on finite integer support sets. -/
def FlipStep (S T : Finset ℤ) : Prop := ∃ i : ℤ, CanFlip S i ∧ T = flipAt S i

/-- Unfolding characterization of `PaperLib.BasePhi.FlipStep`. -/
theorem flipStep_def (S T : Finset ℤ) :
    FlipStep S T = ∃ i : ℤ, CanFlip S i ∧ T = flipAt S i := by rfl

/-- Equivalence characterization of `PaperLib.BasePhi.FlipStep`. -/
@[grind =] theorem flipStep_iff {S T : Finset ℤ} :
    FlipStep S T ↔ ∃ i : ℤ, CanFlip S i ∧ T = flipAt S i := Iff.rfl

/-- Admissibility for contracting $\varphi^i + \varphi^{i - 1} \mapsto \varphi^{i + 1}$ at $i$. -/
@[expose] def CanRevFlip (S : Finset ℤ) (i : ℤ) : Prop := i + 1 ∉ S ∧ i ∈ S ∧ i - 1 ∈ S

/-- Decidability of `PaperLib.BasePhi.CanRevFlip`. -/
instance instDecidableCanRevFlip (S : Finset ℤ) (i : ℤ) : Decidable (CanRevFlip S i) :=
  inferInstanceAs (Decidable (i + 1 ∉ S ∧ i ∈ S ∧ i - 1 ∈ S))

/-- Unfolding characterization of `PaperLib.BasePhi.CanRevFlip`. -/
theorem canRevFlip_def (S : Finset ℤ) (i : ℤ) :
    CanRevFlip S i = (i + 1 ∉ S ∧ i ∈ S ∧ i - 1 ∈ S) := rfl

/-- Equivalence characterization of `PaperLib.BasePhi.CanRevFlip`. -/
@[grind =] theorem canRevFlip_iff {S : Finset ℤ} {i : ℤ} :
    CanRevFlip S i ↔ i + 1 ∉ S ∧ i ∈ S ∧ i - 1 ∈ S := Iff.rfl

/-- Result of a reverse golden mean flip at index $i$: replace $i$ and $i - 1$ by $i + 1$. -/
@[expose] def revFlipAt (S : Finset ℤ) (i : ℤ) : Finset ℤ :=
  insert (i + 1) ((S.erase i).erase (i - 1))

/-- Unfolding formula for `PaperLib.BasePhi.revFlipAt`. -/
theorem revFlipAt_def (S : Finset ℤ) (i : ℤ) :
    revFlipAt S i = insert (i + 1) ((S.erase i).erase (i - 1)) := rfl

/-- One-step reverse golden mean flip relation on finite integer support sets. -/
def RevFlipStep (S T : Finset ℤ) : Prop := ∃ i : ℤ, CanRevFlip S i ∧ T = revFlipAt S i

/-- Unfolding characterization of `PaperLib.BasePhi.RevFlipStep`. -/
theorem revFlipStep_def (S T : Finset ℤ) :
    RevFlipStep S T = ∃ i : ℤ, CanRevFlip S i ∧ T = revFlipAt S i := by rfl

/-- Equivalence characterization of `PaperLib.BasePhi.RevFlipStep`. -/
@[grind =] theorem revFlipStep_iff {S T : Finset ℤ} :
    RevFlipStep S T ↔ ∃ i : ℤ, CanRevFlip S i ∧ T = revFlipAt S i := Iff.rfl

private theorem canFlip_flipAt_duality {S : Finset ℤ} {i : ℤ} (h : CanFlip S i) :
    CanRevFlip (flipAt S i) i ∧ revFlipAt (flipAt S i) i = S := by
  rcases h with ⟨hi1, hi, him1⟩
  refine ⟨by simp only [CanRevFlip, flipAt, Finset.mem_insert, Finset.mem_erase]; grind, ?_⟩
  ext x; simp only [revFlipAt, flipAt, Finset.mem_insert, Finset.mem_erase]; grind

private theorem canRevFlip_revFlipAt_duality {S : Finset ℤ} {i : ℤ} (h : CanRevFlip S i) :
    CanFlip (revFlipAt S i) i ∧ flipAt (revFlipAt S i) i = S := by
  rcases h with ⟨hi1, hi, him1⟩
  refine ⟨by simp only [CanFlip, revFlipAt, Finset.mem_insert, Finset.mem_erase]; grind, ?_⟩
  ext x; simp only [flipAt, revFlipAt, Finset.mem_insert, Finset.mem_erase]; grind

/-- A golden mean flip from $S$ to $T$ is equivalent to a reverse flip from $T$ to $S$. -/
theorem flipStep_iff_revFlipStep {S T : Finset ℤ} : FlipStep S T ↔ RevFlipStep T S :=
  ⟨fun ⟨i, hS, hT⟩ ↦ hT ▸ ⟨i, (canFlip_flipAt_duality hS).1, (canFlip_flipAt_duality hS).2.symm⟩,
    fun ⟨i, hT, hS⟩ ↦
      hS ▸ ⟨i, (canRevFlip_revFlipAt_duality hT).1, (canRevFlip_revFlipAt_duality hT).2.symm⟩⟩

/-- Multi-step golden mean flips from $S$ to $T$ are equivalent to multi-step reverse flips from
$T$ to $S$. -/
theorem reflTransGen_flipStep_iff_revFlipStep {S T : Finset ℤ} :
    Relation.ReflTransGen FlipStep S T ↔ Relation.ReflTransGen RevFlipStep T S := by
  have hswap : FlipStep = Function.swap RevFlipStep := by ext A B; exact flipStep_iff_revFlipStep
  rw [hswap, Relation.reflTransGen_swap]

/-- Every reverse golden mean flip preserves `PaperLib.BasePhi.eval`. -/
theorem RevFlipStep.eval_eq {S T : Finset ℤ} (h : RevFlipStep S T) : eval S = eval T := by
  rcases h with ⟨i, ⟨hi1, hi, him1⟩, rfl⟩
  have him1_er : i - 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega, him1⟩
  have hi1_R : i + 1 ∉ (S.erase i).erase (i - 1) := fun hmem ↦
    hi1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
  have he1 : eval S = Real.goldenRatio ^ i + eval (S.erase i) := by
    conv_lhs => rw [← Finset.insert_erase hi]
    exact eval_insert (Finset.notMem_erase i S)
  have he2 : eval (S.erase i) =
      Real.goldenRatio ^ (i - 1) + eval ((S.erase i).erase (i - 1)) := by
    conv_lhs => rw [← Finset.insert_erase him1_er]
    exact eval_insert (Finset.notMem_erase (i - 1) (S.erase i))
  have heT : eval (revFlipAt S i) =
      Real.goldenRatio ^ (i + 1) + eval ((S.erase i).erase (i - 1)) := eval_insert hi1_R
  have hrec := PaperLib.Real.goldenRatio_zpow_add_two (i - 1)
  rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega] at hrec; linarith

/-- Every golden mean flip preserves `PaperLib.BasePhi.eval`. -/
theorem FlipStep.eval_eq {S T : Finset ℤ} (h : FlipStep S T) : eval S = eval T :=
  (RevFlipStep.eval_eq (flipStep_iff_revFlipStep.mp h)).symm

/-- Multi-step golden mean flips preserve `PaperLib.BasePhi.eval`. -/
theorem reflTransGen_flipStep_eval_eq {S T : Finset ℤ}
    (h : Relation.ReflTransGen FlipStep S T) : eval S = eval T := by
  induction h with | refl => rfl | tail _ hstep ih => exact ih.trans hstep.eval_eq

/-- Multi-step reverse golden mean flips preserve `PaperLib.BasePhi.eval`. -/
theorem reflTransGen_revFlipStep_eval_eq {S T : Finset ℤ}
    (h : Relation.ReflTransGen RevFlipStep S T) : eval S = eval T := by
  induction h with | refl => rfl | tail _ hstep ih => exact ih.trans hstep.eval_eq

/-- Every reverse golden mean flip decreases cardinality by $1$: `T.card + 1 = S.card`. -/
theorem RevFlipStep.card_eq {S T : Finset ℤ} (h : RevFlipStep S T) : T.card + 1 = S.card := by
  rcases h with ⟨i, ⟨hi1, hi, him1⟩, rfl⟩
  have him1_er : i - 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega, him1⟩
  have hi1_R : i + 1 ∉ (S.erase i).erase (i - 1) := fun hmem ↦
    hi1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem))
  have hcT := Finset.card_insert_of_notMem hi1_R
  have hc1 := Finset.card_erase_add_one him1_er
  have hc2 := Finset.card_erase_add_one hi
  change (insert (i + 1) ((S.erase i).erase (i - 1))).card + 1 = S.card; omega

/-- Any uniform lower bound $b \le j$ on elements of $S$ is preserved by a reverse flip to $T$. -/
theorem RevFlipStep.forall_le_of_forall_le {S T : Finset ℤ} {b : ℤ} (h : RevFlipStep S T)
    (hb : ∀ j ∈ S, b ≤ j) : ∀ j ∈ T, b ≤ j := by
  rcases h with ⟨i, ⟨_, hi, _⟩, rfl⟩; intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hjer
  · have := hb i hi; omega
  · exact hb j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hjer))

/-- The target set $T$ of a reverse golden mean flip is nonempty. -/
theorem RevFlipStep.nonempty {S T : Finset ℤ} (h : RevFlipStep S T) : T.Nonempty := by
  rcases h with ⟨i, _, rfl⟩; exact ⟨i + 1, Finset.mem_insert_self (i + 1) _⟩

/-- The source set $S$ of a reverse golden mean flip is nonempty. -/
theorem RevFlipStep.left_nonempty {S T : Finset ℤ} (h : RevFlipStep S T) : S.Nonempty := by
  rcases h with ⟨i, ⟨_, hi, _⟩, _⟩; exact ⟨i, hi⟩

/-- Reverse golden mean flips weakly increase `Finset.min'`. -/
theorem RevFlipStep.min'_le {S T : Finset ℤ} (h : RevFlipStep S T) (hS : S.Nonempty)
    (hT : T.Nonempty) : S.min' hS ≤ T.min' hT :=
  h.forall_le_of_forall_le (fun j hj ↦ Finset.min'_le S j hj) (T.min' hT) (Finset.min'_mem T hT)

/-- Reverse golden mean flips weakly increase `Finset.max'`. -/
theorem RevFlipStep.max'_le {S T : Finset ℤ} (h : RevFlipStep S T) (hS : S.Nonempty)
    (hT : T.Nonempty) : S.max' hS ≤ T.max' hT := by
  rcases h with ⟨i, _, rfl⟩
  refine Finset.max'_le S hS _ fun j hj ↦ ?_
  have hi1_le := Finset.le_max' (revFlipAt S i) (i + 1) (Finset.mem_insert_self _ _)
  by_cases hji : j = i
  · omega
  · by_cases hjim1 : j = i - 1
    · omega
    · exact Finset.le_max' (revFlipAt S i) j
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjim1, Finset.mem_erase.mpr ⟨hji, hj⟩⟩))

/-- Multi-step reverse golden mean flips weakly increase `Finset.min'`. -/
theorem reflTransGen_revFlipStep_min'_le {S T : Finset ℤ}
    (h : Relation.ReflTransGen RevFlipStep S T) (hS : S.Nonempty) (hT : T.Nonempty) :
    S.min' hS ≤ T.min' hT := by
  induction h with
  | refl => exact le_rfl
  | tail _ hUT ih => exact (ih hUT.left_nonempty).trans (hUT.min'_le hUT.left_nonempty hT)

/-- Multi-step reverse golden mean flips weakly increase `Finset.max'`. -/
theorem reflTransGen_revFlipStep_max'_le {S T : Finset ℤ}
    (h : Relation.ReflTransGen RevFlipStep S T) (hS : S.Nonempty) (hT : T.Nonempty) :
    S.max' hS ≤ T.max' hT := by
  induction h with
  | refl => exact le_rfl
  | tail _ hUT ih => exact (ih hUT.left_nonempty).trans (hUT.max'_le hUT.left_nonempty hT)

/-- Any finite support set failing `IsBergman` admits a reverse golden mean flip. -/
theorem exists_revFlipStep_of_not_isBergman {S : Finset ℤ} (h : ¬IsBergman S) :
    ∃ T, RevFlipStep S T := by
  rw [isBergman_iff] at h; push Not at h; obtain ⟨j₀, hj₀, hj₀1⟩ := h
  set C := S.filter fun j ↦ j + 1 ∈ S
  have hCne : C.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hj₀1⟩⟩
  set m := C.max' hCne
  obtain ⟨hmS, hm1S⟩ := Finset.mem_filter.mp (Finset.max'_mem C hCne)
  have hm2_not : (m + 1) + 1 ∉ S := fun hm2 ↦ by
    have := Finset.le_max' C (m + 1) (Finset.mem_filter.mpr ⟨hm1S, hm2⟩); omega
  exact ⟨revFlipAt S (m + 1), ⟨m + 1, ⟨hm2_not, hm1S, by simpa using hmS⟩, rfl⟩⟩

/-- **Termination of reverse golden mean flips**: every finite support set $S$ reduces in finitely
many `RevFlipStep` steps to a Bergman support set $B$. -/
theorem exists_isBergman_reflTransGen_revFlipStep (S : Finset ℤ) :
    ∃ B : Finset ℤ, IsBergman B ∧ Relation.ReflTransGen RevFlipStep S B := by
  suffices ∀ n : ℕ, ∀ T : Finset ℤ, T.card ≤ n →
      ∃ B : Finset ℤ, IsBergman B ∧ Relation.ReflTransGen RevFlipStep T B from
    this S.card S le_rfl
  intro n; induction n with
  | zero =>
    intro T hcard
    exact ⟨∅, isBergman_empty, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard) ▸ .refl⟩
  | succ n ih =>
    intro T hcard
    by_cases hBT : IsBergman T
    · exact ⟨T, hBT, .refl⟩
    · obtain ⟨U, hTU⟩ := exists_revFlipStep_of_not_isBergman hBT
      have hc := hTU.card_eq
      obtain ⟨B, hB, hUB⟩ := ih U (by omega)
      exact ⟨B, hB, .head hTU hUB⟩

/-- **Confluence to Bergman normal form**: if $B$ is Bergman with $\mathrm{eval}(S) =
\mathrm{eval}(B)$, then $S$ reduces to $B$ via `RevFlipStep`. -/
theorem reflTransGen_revFlipStep_of_isBergman_of_eval_eq {S B : Finset ℤ} (hB : IsBergman B)
    (heval : eval S = eval B) : Relation.ReflTransGen RevFlipStep S B := by
  obtain ⟨B', hB', hstep⟩ := exists_isBergman_reflTransGen_revFlipStep S
  exact eq_of_isBergman_of_eval_eq hB' hB
    ((reflTransGen_revFlipStep_eval_eq hstep).symm.trans heval) ▸ hstep

/-- Dual expansion form of confluence: if $B$ is Bergman with $\mathrm{eval}(S) =
\mathrm{eval}(B)$, then $B$ expands to $S$ via `FlipStep`. -/
theorem reflTransGen_flipStep_of_isBergman_of_eval_eq {S B : Finset ℤ} (hB : IsBergman B)
    (heval : eval S = eval B) : Relation.ReflTransGen FlipStep B S :=
  reflTransGen_flipStep_iff_revFlipStep.mpr
    (reflTransGen_revFlipStep_of_isBergman_of_eval_eq hB heval)

/-! ### George Bergman's Theorem (1957) on $\mathbb{N}$ -/

private theorem reflTransGen_revFlipStep_forall_le {S T : Finset ℤ} {b : ℤ}
    (h : Relation.ReflTransGen RevFlipStep S T) (hb : ∀ j ∈ S, b ≤ j) : ∀ j ∈ T, b ≤ j := by
  induction h with | refl => exact hb | tail _ hstep ih => exact hstep.forall_le_of_forall_le ih

private theorem exists_isBergman_eval_add_zpow_aux (m : ℤ) :
    ∀ (n : ℕ) {B : Finset ℤ} {k : ℤ},
      IsBergman B → (∀ j ∈ B, m ≤ j) → k < m + n →
      ∃ B' : Finset ℤ, IsBergman B' ∧ eval B' = eval B + Real.goldenRatio ^ k := by
  intro n; induction n with
  | zero =>
    intro B k _ hm hk
    have hkB : k ∉ B := fun hmem ↦ by have := hm k hmem; omega
    obtain ⟨B', hB', hstep⟩ := exists_isBergman_reflTransGen_revFlipStep (insert k B)
    exact ⟨B', hB', by rw [← reflTransGen_revFlipStep_eval_eq hstep, eval_insert hkB, add_comm]⟩
  | succ n ih =>
    intro B k hB hm hk
    by_cases hkB : k ∈ B
    · have hk1_not_er : k + 1 ∉ B.erase k := fun hmem ↦
        hB k hkB (Finset.mem_of_mem_erase hmem)
      set B₁ := insert (k + 1) (B.erase k)
      have heval_B : eval B = Real.goldenRatio ^ k + eval (B.erase k) := by
        conv_lhs => rw [← Finset.insert_erase hkB]
        exact eval_insert (Finset.notMem_erase k B)
      have hcarry : eval B₁ + Real.goldenRatio ^ (k - 2) = eval B + Real.goldenRatio ^ k := by
        have := eval_insert hk1_not_er; linarith [PaperLib.Real.two_mul_goldenRatio_zpow k]
      have hm₁ : ∀ j ∈ B₁, m ≤ j := fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hjer
        · have := hm k hkB; omega
        · exact hm j (Finset.mem_of_mem_erase hjer)
      obtain ⟨B₂, hB₂, hstep⟩ := exists_isBergman_reflTransGen_revFlipStep B₁
      obtain ⟨B', hB', heval'⟩ :=
        ih hB₂ (reflTransGen_revFlipStep_forall_le hstep hm₁) (k := k - 2) (by omega)
      exact ⟨B', hB', by rw [heval', ← reflTransGen_revFlipStep_eval_eq hstep, hcarry]⟩
    · obtain ⟨B', hB', hstep⟩ := exists_isBergman_reflTransGen_revFlipStep (insert k B)
      exact ⟨B', hB', by rw [← reflTransGen_revFlipStep_eval_eq hstep, eval_insert hkB, add_comm]⟩

/-- Adding $\varphi^k$ to the evaluation of a finite Bergman support set yields another finite
Bergman support set. -/
theorem exists_isBergman_eval_add_zpow (B : Finset ℤ) (hB : IsBergman B) (k : ℤ) :
    ∃ B' : Finset ℤ, IsBergman B' ∧ eval B' = eval B + Real.goldenRatio ^ k := by
  by_cases hne : B.Nonempty
  · exact exists_isBergman_eval_add_zpow_aux (B.min' hne) (max 0 (k - B.min' hne + 1)).toNat hB
      (fun j hj ↦ Finset.min'_le B j hj) (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, eval_empty, zero_add]
    exact ⟨{k}, isBergman_singleton k, eval_singleton k⟩

end PaperLib.BasePhi

namespace PaperLib.Nat

open _root_.Nat

/-- **Bergman's Theorem (1957)**: every natural number $N \in \mathbb{N}$ admits a unique finite
Bergman representation $N = \sum_{i \in B} \varphi^i$. -/
theorem existsUnique_bergmanRep (N : ℕ) :
    ∃! B : Finset ℤ, PaperLib.BasePhi.IsBergman B ∧ PaperLib.BasePhi.eval B = (N : ℝ) := by
  have hex : ∃ B : Finset ℤ, PaperLib.BasePhi.IsBergman B ∧ PaperLib.BasePhi.eval B = (N : ℝ) := by
    induction N with
    | zero => exact ⟨∅, PaperLib.BasePhi.isBergman_empty, by simp⟩
    | succ k ih =>
      obtain ⟨B, hB, heval⟩ := ih
      obtain ⟨B', hB', heval'⟩ := PaperLib.BasePhi.exists_isBergman_eval_add_zpow B hB 0
      exact ⟨B', hB', by rw [heval', heval, zpow_zero, Nat.cast_add, Nat.cast_one]⟩
  obtain ⟨B, hB, heval⟩ := hex
  exact ⟨B, ⟨hB, heval⟩, fun B' ⟨hB', heval'⟩ ↦
    PaperLib.BasePhi.eq_of_isBergman_of_eval_eq hB' hB (heval'.trans heval.symm)⟩

/-- Canonical finite Bergman support set $B_N \subseteq \mathbb{Z}$ representing $N$ in base
$\varphi$. -/
noncomputable def bergmanRep (N : ℕ) : Finset ℤ := (existsUnique_bergmanRep N).choose

/-- Explicit definition of `PaperLib.Nat.bergmanRep`. -/
theorem bergmanRep_def (N : ℕ) : bergmanRep N = (existsUnique_bergmanRep N).choose := by rfl

/-- `PaperLib.Nat.bergmanRep N` satisfies `PaperLib.BasePhi.IsBergman`. -/
theorem isBergman_bergmanRep (N : ℕ) : PaperLib.BasePhi.IsBergman (bergmanRep N) :=
  (existsUnique_bergmanRep N).choose_spec.1.1

/-- `PaperLib.Nat.bergmanRep N` evaluates to `(N : ℝ)` in base $\varphi$. -/
@[simp] theorem eval_bergmanRep (N : ℕ) : PaperLib.BasePhi.eval (bergmanRep N) = (N : ℝ) :=
  (existsUnique_bergmanRep N).choose_spec.1.2

/-- Characterization of `PaperLib.Nat.bergmanRep N` via `PaperLib.BasePhi.IsBergman` and
`PaperLib.BasePhi.eval`. -/
theorem bergmanRep_eq_iff {N : ℕ} {S : Finset ℤ} :
    bergmanRep N = S ↔ PaperLib.BasePhi.IsBergman S ∧ PaperLib.BasePhi.eval S = (N : ℝ) :=
  ⟨fun h ↦ h ▸ ⟨isBergman_bergmanRep N, eval_bergmanRep N⟩, fun ⟨hB, heval⟩ ↦
    PaperLib.BasePhi.eq_of_isBergman_of_eval_eq (isBergman_bergmanRep N) hB
      ((eval_bergmanRep N).trans heval.symm)⟩

/-- Base case `PaperLib.Nat.bergmanRep 0 = ∅`. -/
@[simp] theorem bergmanRep_zero : bergmanRep 0 = ∅ :=
  bergmanRep_eq_iff.mpr ⟨PaperLib.BasePhi.isBergman_empty, by simp⟩

/-- Base case `PaperLib.Nat.bergmanRep 1 = {0}`. -/
@[simp] theorem bergmanRep_one : bergmanRep 1 = {0} :=
  bergmanRep_eq_iff.mpr ⟨PaperLib.BasePhi.isBergman_singleton 0, by simp⟩

private theorem eval_eq_intFib_sum (S : Finset ℤ) :
    PaperLib.BasePhi.eval S = (∑ i ∈ S, Int.fib i : ℤ) * Real.goldenRatio +
      (∑ i ∈ S, Int.fib (i - 1) : ℤ) := by
  calc
    PaperLib.BasePhi.eval S =
        ∑ i ∈ S, ((Int.fib i : ℝ) * Real.goldenRatio + (Int.fib (i - 1) : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ PaperLib.Real.goldenRatio_zpow_eq_intFib i
    _ = (∑ i ∈ S, Int.fib i : ℤ) * Real.goldenRatio + (∑ i ∈ S, Int.fib (i - 1) : ℤ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]; push_cast; rfl

/-- Concrete Bergman representation $2 = \varphi^1 + \varphi^{-2}$ (`10.01` in base $\varphi$). -/
theorem bergmanRep_two : bergmanRep 2 = {1, -2} :=
  bergmanRep_eq_iff.mpr ⟨by decide, by
    rw [eval_eq_intFib_sum]; have h1 : ∑ i ∈ ({1, -2} : Finset ℤ), Int.fib i = 0 := by decide
    have h2 : ∑ i ∈ ({1, -2} : Finset ℤ), Int.fib (i - 1) = 2 := by decide
    rw [h1, h2]; norm_num⟩

/-- Concrete Bergman representation $3 = \varphi^2 + \varphi^{-2}$ (`100.01` in base $\varphi$). -/
theorem bergmanRep_three : bergmanRep 3 = {2, -2} :=
  bergmanRep_eq_iff.mpr ⟨by decide, by
    rw [eval_eq_intFib_sum]; have h1 : ∑ i ∈ ({2, -2} : Finset ℤ), Int.fib i = 0 := by decide
    have h2 : ∑ i ∈ ({2, -2} : Finset ℤ), Int.fib (i - 1) = 3 := by decide
    rw [h1, h2]; norm_num⟩

/-- Concrete Bergman representation $4 = \varphi^2 + \varphi^0 + \varphi^{-2}$ (`101.01`). -/
theorem bergmanRep_four : bergmanRep 4 = {2, 0, -2} :=
  bergmanRep_eq_iff.mpr ⟨by decide, by
    rw [eval_eq_intFib_sum]; have h1 : ∑ i ∈ ({2, 0, -2} : Finset ℤ), Int.fib i = 0 := by decide
    have h2 : ∑ i ∈ ({2, 0, -2} : Finset ℤ), Int.fib (i - 1) = 4 := by decide
    rw [h1, h2]; norm_num⟩

/-- Concrete Bergman representation $5 = \varphi^3 + \varphi^{-1} + \varphi^{-4}$ (`1000.1001`). -/
theorem bergmanRep_five : bergmanRep 5 = {3, -1, -4} :=
  bergmanRep_eq_iff.mpr ⟨by decide, by
    rw [eval_eq_intFib_sum]; have h1 : ∑ i ∈ ({3, -1, -4} : Finset ℤ), Int.fib i = 0 := by decide
    have h2 : ∑ i ∈ ({3, -1, -4} : Finset ℤ), Int.fib (i - 1) = 5 := by decide
    rw [h1, h2]; norm_num⟩

/-- Concrete Bergman representation $6 = \varphi^3 + \varphi^1 + \varphi^{-4}$ (`1010.0001`). -/
theorem bergmanRep_six : bergmanRep 6 = {3, 1, -4} :=
  bergmanRep_eq_iff.mpr ⟨by decide, by
    rw [eval_eq_intFib_sum]; have h1 : ∑ i ∈ ({3, 1, -4} : Finset ℤ), Int.fib i = 0 := by decide
    have h2 : ∑ i ∈ ({3, 1, -4} : Finset ℤ), Int.fib (i - 1) = 6 := by decide
    rw [h1, h2]; norm_num⟩

/-- `PaperLib.Nat.bergmanRep N` is nonempty if and only if $1 \le N$. -/
@[simp] theorem bergmanRep_nonempty_iff {N : ℕ} : (bergmanRep N).Nonempty ↔ 1 ≤ N := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, ← PaperLib.BasePhi.eval_eq_zero_iff, eval_bergmanRep]
  norm_cast; omega

/-! ### Extreme indices of Bergman representations -/

/-- Most significant (largest) exponent $L(N)$ of `PaperLib.Nat.bergmanRep N`, defaulting to $0$
at $0$. -/
noncomputable def bergmanLeft (N : ℕ) : ℤ :=
  if h : (bergmanRep N).Nonempty then (bergmanRep N).max' h else 0

/-- Explicit unfolding of `PaperLib.Nat.bergmanLeft`. -/
theorem bergmanLeft_def (N : ℕ) :
    bergmanLeft N = if h : (bergmanRep N).Nonempty then (bergmanRep N).max' h else 0 := by rfl

/-- Least significant (smallest) exponent $R(N)$ of `PaperLib.Nat.bergmanRep N`, defaulting to $0$
at $0$. -/
noncomputable def bergmanRight (N : ℕ) : ℤ :=
  if h : (bergmanRep N).Nonempty then (bergmanRep N).min' h else 0

/-- Explicit unfolding of `PaperLib.Nat.bergmanRight`. -/
theorem bergmanRight_def (N : ℕ) :
    bergmanRight N = if h : (bergmanRep N).Nonempty then (bergmanRep N).min' h else 0 := by rfl

/-- Base value `PaperLib.Nat.bergmanLeft 0 = 0`. -/
@[simp] theorem bergmanLeft_zero : bergmanLeft 0 = 0 := by simp [bergmanLeft]

/-- Base value `PaperLib.Nat.bergmanRight 0 = 0`. -/
@[simp] theorem bergmanRight_zero : bergmanRight 0 = 0 := by simp [bergmanRight]

/-- Base value `PaperLib.Nat.bergmanLeft 1 = 0`. -/
@[simp] theorem bergmanLeft_one : bergmanLeft 1 = 0 := by simp [bergmanLeft]

/-- Base value `PaperLib.Nat.bergmanRight 1 = 0`. -/
@[simp] theorem bergmanRight_one : bergmanRight 1 = 0 := by simp [bergmanRight]

/-- For $1 \le N$, the largest exponent `PaperLib.Nat.bergmanLeft N` is nonnegative. -/
theorem bergmanLeft_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ bergmanLeft N := by
  have hne : (bergmanRep N).Nonempty := bergmanRep_nonempty_iff.mpr hN
  simp only [bergmanLeft, hne, ↓reduceDIte]
  by_contra hlt
  have heval_lt := PaperLib.BasePhi.eval_lt_zpow_of_isBergman (isBergman_bergmanRep N) (m := 0)
    fun i hi ↦ by
      have := Finset.le_max' (bergmanRep N) i hi; omega
  rw [eval_bergmanRep, zpow_zero] at heval_lt
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- For $1 \le N$, the smallest exponent `PaperLib.Nat.bergmanRight N` is nonpositive. -/
theorem bergmanRight_nonpos {N : ℕ} (hN : 1 ≤ N) : bergmanRight N ≤ 0 := by
  have hne : (bergmanRep N).Nonempty := bergmanRep_nonempty_iff.mpr hN
  simp only [bergmanRight, hne, ↓reduceDIte]
  by_contra hgt; push Not at hgt
  have hall : ∀ i ∈ bergmanRep N, 1 ≤ i := fun i hi ↦ by
    have := Finset.min'_le (bergmanRep N) i hi; omega
  have hsum := eval_eq_intFib_sum (bergmanRep N)
  rw [eval_bergmanRep] at hsum
  set a : ℤ := ∑ i ∈ bergmanRep N, Int.fib i
  set c : ℤ := ∑ i ∈ bergmanRep N, Int.fib (i - 1)
  have hapos : 0 < a := Finset.sum_pos (fun i hi ↦ by
    have hi1 := hall i hi
    rw [Int.fib_of_nonneg (by omega)]; exact_mod_cast Nat.fib_pos.mpr (by omega)) hne
  have hane : (a : ℝ) ≠ 0 := by exact_mod_cast hapos.ne'
  have hrat : Real.goldenRatio = (((N : ℚ) - (c : ℚ)) / (a : ℚ) : ℚ) := by
    push_cast; apply mul_right_cancel₀ hane; rw [div_mul_cancel₀ _ hane]; linarith
  exact Real.goldenRatio_irrational ⟨((N : ℚ) - (c : ℚ)) / (a : ℚ), hrat.symm⟩

end PaperLib.Nat

namespace PaperLib.BasePhi

/-! ### Radix-free words, block-gap decompositions, and free-group embedding -/

/-- Radix-free binary word `List Bool` of $S$ listing bits from `S.max'` down to `S.min'`. -/
def toWord (S : Finset ℤ) : List Bool :=
  if h : S.Nonempty then
    (List.range (S.max' h - S.min' h + 1).toNat).map (fun k : ℕ ↦ decide (S.max' h - (k : ℤ) ∈ S))
  else []

/-- Explicit unfolding of `PaperLib.BasePhi.toWord`. -/
theorem toWord_def (S : Finset ℤ) :
    toWord S =
      if h : S.Nonempty then
        (List.range (S.max' h - S.min' h + 1).toNat).map
          (fun k : ℕ ↦ decide (S.max' h - (k : ℤ) ∈ S))
      else [] := by rfl

/-- Reconstruct a finite support set from starting exponent $L$ and binary word $w$. -/
def ofWordAt (L : ℤ) (w : List Bool) : Finset ℤ :=
  ((Finset.range w.length).filter (fun k ↦ w[k]?.getD false)).image (fun k : ℕ ↦ L - (k : ℤ))

/-- Explicit unfolding of `PaperLib.BasePhi.ofWordAt`. -/
theorem ofWordAt_def (L : ℤ) (w : List Bool) :
    ofWordAt L w =
      ((Finset.range w.length).filter (fun k ↦ w[k]?.getD false)).image
        (fun k : ℕ ↦ L - (k : ℤ)) := by rfl

/-- Membership characterization for `PaperLib.BasePhi.ofWordAt`. -/
@[grind =] theorem mem_ofWordAt_iff {L x : ℤ} {w : List Bool} :
    x ∈ ofWordAt L w ↔ ∃ k < w.length, w[k]? = some true ∧ L - (k : ℤ) = x := by
  simp only [ofWordAt, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨k, ⟨hk, hbit⟩, hx⟩ ↦ ?_, fun ⟨k, hk, hbit, hx⟩ ↦ ⟨k, ⟨hk, by simp [hbit]⟩, hx⟩⟩
  rw [List.getElem?_eq_getElem hk, Option.getD_some] at hbit
  exact ⟨k, hk, by simp [hk, hbit], hx⟩

/-- Reconstructing from the empty word gives `∅`. -/
@[simp] theorem ofWordAt_nil (L : ℤ) : ofWordAt L [] = ∅ := by simp [ofWordAt]

/-- Recursive step for `PaperLib.BasePhi.ofWordAt` on `b :: w`. -/
@[simp] theorem ofWordAt_cons (L : ℤ) (b : Bool) (w : List Bool) :
    ofWordAt L (b :: w) =
      if b then insert L (ofWordAt (L - 1) w) else ofWordAt (L - 1) w := by
  ext x; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_ofWordAt_iff, List.length_cons]
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | j, hk, hbit, rfl⟩
      · simp at hbit
      · exact ⟨j, by omega, by simpa using hbit, by omega⟩
    · rintro ⟨j, hj, hbit, rfl⟩
      exact ⟨j + 1, Nat.succ_lt_succ hj, by simpa using hbit, by omega⟩
  · simp only [↓reduceIte, Finset.mem_insert, mem_ofWordAt_iff, List.length_cons]
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | j, hk, hbit, rfl⟩
      · left; omega
      · right; exact ⟨j, by omega, by simpa using hbit, by omega⟩
    · rintro (rfl | ⟨j, hj, hbit, rfl⟩)
      · exact ⟨0, by omega, rfl, by omega⟩
      · exact ⟨j + 1, by omega, by simpa using hbit, by omega⟩

/-- The word of the empty support set is `[]`. -/
@[simp] theorem toWord_empty : toWord ∅ = [] := by simp [toWord]

/-- Length of `PaperLib.BasePhi.toWord S` for a nonempty support set $S$. -/
theorem toWord_length {S : Finset ℤ} (h : S.Nonempty) :
    (toWord S).length = (S.max' h - S.min' h + 1).toNat := by simp [toWord, h]

/-- `PaperLib.BasePhi.toWord S` is empty if and only if $S = \emptyset$. -/
@[simp] theorem toWord_eq_nil_iff {S : Finset ℤ} : toWord S = [] ↔ S = ∅ := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ toWord_empty⟩
  by_contra hne
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hle : S.min' hS ≤ S.max' hS := Finset.min'_le S _ (Finset.max'_mem S hS)
  have hlen : 0 < (toWord S).length := by rw [toWord_length hS]; omega
  simp [hw] at hlen

/-- The word of any singleton support set $\{i\}$ is `[true]`. -/
@[simp] theorem toWord_singleton (i : ℤ) : toWord {i} = [true] := by simp [toWord]

/-- Indexing into `PaperLib.BasePhi.toWord S` tests membership of `S.max' h - k` in $S$. -/
theorem getElem_toWord {S : Finset ℤ} (h : S.Nonempty) {k : ℕ} (hk : k < (toWord S).length) :
    (toWord S)[k] = decide (S.max' h - (k : ℤ) ∈ S) := by
  simp only [toWord, h, ↓reduceDIte, List.getElem_map, List.getElem_range]

/-- Every nonempty support set has `toWord` starting with `true`. -/
theorem head?_toWord {S : Finset ℤ} (h : S.Nonempty) : (toWord S).head? = some true := by
  have hle : S.min' h ≤ S.max' h := Finset.min'_le S _ (Finset.max'_mem S h)
  have hlen : 0 < (toWord S).length := by rw [toWord_length h]; omega
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hlen), List.head_eq_getElem,
    getElem_toWord h hlen]
  simp [Finset.max'_mem S h]

/-- Every nonempty support set has `toWord` ending with `true`. -/
theorem getLast?_toWord {S : Finset ℤ} (h : S.Nonempty) : (toWord S).getLast? = some true := by
  have hle : S.min' h ≤ S.max' h := Finset.min'_le S _ (Finset.max'_mem S h)
  have hlen : 0 < (toWord S).length := by rw [toWord_length h]; omega
  rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hlen), List.getLast_eq_getElem,
    getElem_toWord h (by omega), toWord_length h]
  have hidx : (((S.max' h - S.min' h + 1).toNat - 1 : ℕ) : ℤ) = S.max' h - S.min' h := by omega
  rw [hidx, sub_sub_cancel]; simp [Finset.min'_mem S h]

/-- **Round-trip reconstruction of nonempty support sets**: `ofWordAt (S.max' h) (toWord S) = S`. -/
theorem ofWordAt_max'_toWord {S : Finset ℤ} (h : S.Nonempty) :
    ofWordAt (S.max' h) (toWord S) = S := by
  ext x; rw [mem_ofWordAt_iff]; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨k, hk, hbit, rfl⟩
    rwa [List.getElem?_eq_getElem hk, getElem_toWord h hk, Option.some.injEq,
      decide_eq_true_eq] at hbit
  · have hmin : S.min' h ≤ x := Finset.min'_le S x hx
    have hmax : x ≤ S.max' h := Finset.le_max' S x hx
    set k := (S.max' h - x).toNat
    have hk_int : (k : ℤ) = S.max' h - x := Int.toNat_of_nonneg (by omega)
    have hk_lt : k < (toWord S).length := by rw [toWord_length h]; omega
    refine ⟨k, hk_lt, ?_, by omega⟩
    rw [List.getElem?_eq_getElem hk_lt, getElem_toWord h hk_lt, hk_int, sub_sub_cancel]; simp [hx]

/-- **Round-trip word recovery**: if $w \ne []$ starts and ends with `true`, then
`toWord (ofWordAt L w) = w`. -/
theorem toWord_ofWordAt (L : ℤ) {w : List Bool} (hw : w ≠ []) (hhead : w.head? = some true)
    (hlast : w.getLast? = some true) : toWord (ofWordAt L w) = w := by
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  have hw0 : w[0]? = some true := by rwa [← List.head?_eq_getElem?]
  have hwlast : w[w.length - 1]? = some true := by
    rw [List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hw]
    rwa [← List.getLast?_eq_some_getLast hw]
  have hLmem : L ∈ ofWordAt L w := mem_ofWordAt_iff.mpr ⟨0, hlen, hw0, by omega⟩
  have hRmem : L - ((w.length - 1 : ℕ) : ℤ) ∈ ofWordAt L w :=
    mem_ofWordAt_iff.mpr ⟨w.length - 1, by omega, hwlast, rfl⟩
  have hne : (ofWordAt L w).Nonempty := ⟨L, hLmem⟩
  have hmax : (ofWordAt L w).max' hne = L :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
      obtain ⟨k, _, _, rfl⟩ := mem_ofWordAt_iff.mp hx; omega) (Finset.le_max' _ L hLmem)
  have hmin : (ofWordAt L w).min' hne = L - ((w.length - 1 : ℕ) : ℤ) :=
    le_antisymm (Finset.min'_le _ _ hRmem) (Finset.le_min' _ _ _ fun x hx ↦ by
      obtain ⟨k, hk, _, rfl⟩ := mem_ofWordAt_iff.mp hx; omega)
  have hlen_eq : (toWord (ofWordAt L w)).length = w.length := by
    rw [toWord_length hne, hmax, hmin]; omega
  refine List.ext_getElem hlen_eq fun k hk₁ hk₂ ↦ ?_
  rw [getElem_toWord hne hk₁, hmax]
  cases hwk : w[k]
  · simp only [decide_eq_false_iff_not, mem_ofWordAt_iff]
    rintro ⟨j, _, hjbit, hjeq⟩; obtain rfl : j = k := by omega
    rw [List.getElem?_eq_getElem hk₂, hwk] at hjbit; cases hjbit
  · simp only [decide_eq_true_eq, mem_ofWordAt_iff]
    exact ⟨k, hk₂, by rw [List.getElem?_eq_getElem hk₂, hwk], rfl⟩

/-- The cardinality of `ofWordAt L w` equals the number of `true` bits in $w$. -/
theorem card_ofWordAt (L : ℤ) (w : List Bool) : (ofWordAt L w).card = w.count true := by
  induction w generalizing L with
  | nil => simp
  | cons b tl ih =>
    cases b
    · simp [ih (L - 1)]
    · have hnot : L ∉ ofWordAt (L - 1) tl := by
        rw [mem_ofWordAt_iff]; rintro ⟨k, _, _, heq⟩; omega
      simp [Finset.card_insert_of_notMem hnot, ih (L - 1)]

/-- The number of `true` bits in `PaperLib.BasePhi.toWord S` equals `S.card`. -/
theorem count_true_toWord (S : Finset ℤ) : (toWord S).count true = S.card := by
  by_cases h : S.Nonempty
  · rw [← card_ofWordAt (S.max' h) (toWord S), ofWordAt_max'_toWord h]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

/-- **Word characterization of `IsBergman`**: $S$ satisfies `IsBergman` if and only if
`PaperLib.BasePhi.toWord S` has no two adjacent `true` entries. -/
theorem isBergman_iff_isChain_toWord {S : Finset ℤ} :
    IsBergman S ↔ (toWord S).IsChain (fun a b ↦ !(a && b)) := by
  by_cases h : S.Nonempty
  · rw [isBergman_iff, List.isChain_iff_getElem]
    refine ⟨fun hB k hk ↦ ?_, fun hchain i hi hi1 ↦ ?_⟩
    · rw [getElem_toWord h (by omega), getElem_toWord h hk]
      by_cases hmem : S.max' h - ((k + 1 : ℕ) : ℤ) ∈ S
      · have hnot : S.max' h - (k : ℤ) ∉ S := by
          have := hB _ hmem
          rwa [show S.max' h - ((k + 1 : ℕ) : ℤ) + 1 = S.max' h - (k : ℤ) by omega] at this
        rw [decide_eq_true hmem, decide_eq_false hnot]; rfl
      · rw [decide_eq_false hmem, Bool.and_false]; rfl
    · have hmin : S.min' h ≤ i := Finset.min'_le S i hi
      have hmax : i + 1 ≤ S.max' h := Finset.le_max' S (i + 1) hi1
      set k := (S.max' h - (i + 1)).toNat
      have hk_int : (k : ℤ) = S.max' h - (i + 1) := Int.toNat_of_nonneg (by omega)
      have hk1 : k + 1 < (toWord S).length := by rw [toWord_length h]; omega
      have hrel := hchain k hk1
      rw [getElem_toWord h (by omega), getElem_toWord h hk1,
        show S.max' h - (k : ℤ) = i + 1 by omega,
        show S.max' h - ((k + 1 : ℕ) : ℤ) = i by omega, decide_eq_true hi1,
        decide_eq_true hi] at hrel
      cases hrel
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp [isBergman_iff]

/-- Block-gap binary word $1 0^{s(n)} 1 0^{s(n - 1)} \cdots 1 0^{s(1)} 1$ with $n + 1$ ones. -/
def wordBlocks : ℕ → (ℕ → ℕ) → List Bool
  | 0, _ => [true]
  | k + 1, s => (true :: List.replicate (s (k + 1)) false) ++ wordBlocks k s

/-- Base case `wordBlocks 0 s = [true]`. -/
@[simp, grind =] theorem wordBlocks_zero (s : ℕ → ℕ) : wordBlocks 0 s = [true] := by rfl

/-- Recursive step for `PaperLib.BasePhi.wordBlocks`. -/
@[simp, grind =] theorem wordBlocks_succ (k : ℕ) (s : ℕ → ℕ) :
    wordBlocks (k + 1) s = (true :: List.replicate (s (k + 1)) false) ++ wordBlocks k s := by rfl

/-- Explicit pattern-matching characterization of `PaperLib.BasePhi.wordBlocks`. -/
theorem wordBlocks_def (n : ℕ) (s : ℕ → ℕ) :
    wordBlocks n s = match n with
      | 0 => [true]
      | k + 1 => (true :: List.replicate (s (k + 1)) false) ++ wordBlocks k s := by
  cases n <;> rfl

/-- `PaperLib.BasePhi.wordBlocks n s` depends only on the values of $s$ on $\{1, \dots, n\}$. -/
theorem wordBlocks_congr {n : ℕ} {s₁ s₂ : ℕ → ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ n → s₁ k = s₂ k) : wordBlocks n s₁ = wordBlocks n s₂ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [wordBlocks_succ, wordBlocks_succ, h (m + 1) (by omega) le_rfl,
      ih fun k hk1 hkm ↦ h k hk1 (by omega)]

/-- Every `PaperLib.BasePhi.wordBlocks n s` starts with `true`. -/
@[simp] theorem head?_wordBlocks (n : ℕ) (s : ℕ → ℕ) : (wordBlocks n s).head? = some true := by
  cases n <;> rfl

/-- Every `PaperLib.BasePhi.wordBlocks n s` ends with `true`. -/
@[simp] theorem getLast?_wordBlocks (n : ℕ) (s : ℕ → ℕ) :
    (wordBlocks n s).getLast? = some true := by
  induction n with
  | zero => rfl
  | succ k ih => rw [wordBlocks_succ, List.getLast?_append, ih, Option.some_or]

/-- `PaperLib.BasePhi.wordBlocks n s` is never empty. -/
theorem wordBlocks_ne_nil (n : ℕ) (s : ℕ → ℕ) : wordBlocks n s ≠ [] := fun h ↦ by
  have := head?_wordBlocks n s; simp [h] at this

/-- `PaperLib.BasePhi.wordBlocks n s` contains exactly $n + 1$ `true` bits. -/
@[simp] theorem count_true_wordBlocks (n : ℕ) (s : ℕ → ℕ) :
    (wordBlocks n s).count true = n + 1 := by
  induction n with | zero => rfl | succ m ih => simp [wordBlocks_succ, List.count_replicate, ih]

private theorem isChain_true_cons_replicate_false (d : ℕ) :
    (true :: List.replicate (d + 1) false).IsChain (fun a b ↦ !(a && b)) := by
  rw [List.replicate_succ, List.isChain_cons_cons]; refine ⟨rfl, ?_⟩
  induction d with
  | zero => exact List.isChain_singleton false
  | succ j ihj => rw [List.replicate_succ, List.isChain_cons_cons]; exact ⟨rfl, ihj⟩

private theorem getLast?_true_cons_replicate_false (d : ℕ) :
    (true :: List.replicate (d + 1) false).getLast? = some false := by
  induction d with | zero => rfl | succ j ihj => rwa [List.replicate_succ, List.getLast?_cons_cons]

/-- `PaperLib.BasePhi.wordBlocks n s` has no adjacent `true` entries iff $1 \le s(k)$ for
$1 \le k \le n$. -/
theorem isChain_wordBlocks_iff {n : ℕ} {s : ℕ → ℕ} :
    (wordBlocks n s).IsChain (fun a b ↦ !(a && b)) ↔ ∀ k, 1 ≤ k → k ≤ n → 1 ≤ s k := by
  induction n with
  | zero => simp only [wordBlocks_zero, List.isChain_singleton, true_iff]; intro k hk1 hk0; omega
  | succ m ih =>
    obtain ⟨b, tl, hbtl⟩ := List.exists_cons_of_ne_nil (wordBlocks_ne_nil m s)
    have hb : b = true := by
      have := head?_wordBlocks m s; rwa [hbtl, List.head?_cons, Option.some.injEq] at this
    subst hb
    cases hs : s (m + 1) with
    | zero =>
      rw [wordBlocks_succ, hs, List.replicate_zero, List.singleton_append, hbtl,
        List.isChain_cons_cons]
      simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, false_and, false_iff]
      intro hall; have := hall (m + 1) (by omega) le_rfl; omega
    | succ d =>
      rw [wordBlocks_succ, hs, List.isChain_append, getLast?_true_cons_replicate_false d,
        head?_wordBlocks]
      simp only [isChain_true_cons_replicate_false d, Option.mem_some_iff, forall_eq',
        Bool.false_and, Bool.not_false, and_true, true_and, ih]
      refine ⟨fun hall k hk1 hkm1 ↦ ?_, fun hall k hk1 hkm ↦ hall k hk1 (by omega)⟩
      rcases eq_or_lt_of_le hkm1 with rfl | hlt <;> [omega; exact hall k hk1 (by omega)]

/-- Explicit gap sequence $s_S : \mathbb{N} \to \mathbb{N}$ of a finite support set $S$. -/
def wordGaps (S : Finset ℤ) (k : ℕ) : ℕ :=
  let T := (fun A : Finset ℤ ↦ if h : A.Nonempty then A.erase (A.max' h) else ∅)^[S.card - 1 - k] S
  if h : T.Nonempty then
    if h' : (T.erase (T.max' h)).Nonempty then
      (T.max' h - (T.erase (T.max' h)).max' h' - 1).toNat
    else 0
  else 0

/-- Explicit unfolding of `PaperLib.BasePhi.wordGaps`. -/
theorem wordGaps_def (S : Finset ℤ) (k : ℕ) :
    wordGaps S k =
      let T :=
        (fun A : Finset ℤ ↦ if h : A.Nonempty then A.erase (A.max' h) else ∅)^[S.card - 1 - k] S
      if h : T.Nonempty then
        if h' : (T.erase (T.max' h)).Nonempty then
          (T.max' h - (T.erase (T.max' h)).max' h' - 1).toNat
        else 0
      else 0 := by rfl

private theorem toWord_eq_cons_replicate_append_erase_max' {S : Finset ℤ} (h : S.Nonempty)
    (h' : (S.erase (S.max' h)).Nonempty) :
    toWord S =
      (true :: List.replicate (S.max' h - (S.erase (S.max' h)).max' h' - 1).toNat false) ++
        toWord (S.erase (S.max' h)) := by
  set M := S.max' h; set S' := S.erase M; set M' := S'.max' h'
  have hM'S : M' ∈ S := Finset.mem_of_mem_erase (Finset.max'_mem S' h')
  have hM'_lt : M' < M := lt_of_le_of_ne (Finset.le_max' S M' hM'S)
    (Finset.ne_of_mem_erase (Finset.max'_mem S' h'))
  have hmin_eq : S'.min' h' = S.min' h := by
    have hmin_S' : S.min' h ∈ S' := Finset.mem_erase.mpr
      ⟨ne_of_lt (lt_of_le_of_lt (Finset.min'_le S M' hM'S) hM'_lt), Finset.min'_mem S h⟩
    exact le_antisymm (Finset.min'_le S' _ hmin_S')
      (Finset.le_min' S' _ _ fun x hx ↦ Finset.min'_le S x (Finset.mem_of_mem_erase hx))
  set g := (M - M' - 1).toNat
  have hg_int : (g : ℤ) = M - M' - 1 := Int.toNat_of_nonneg (by omega)
  have hR_le : S.min' h ≤ M' := hmin_eq ▸ Finset.min'_le S' M' (Finset.max'_mem S' h')
  have hlen_split : (M - S.min' h + 1).toNat = (g + 1) + (M' - S.min' h + 1).toNat := by omega
  change toWord S = (true :: List.replicate g false) ++ toWord S'
  simp only [toWord_def S, toWord_def S', h, h', ↓reduceDIte, hmin_eq]
  rw [hlen_split, List.range_add, List.map_append, List.map_map]; congr 1
  · have hr1 : List.range (g + 1) = 0 :: (List.range g).map (· + 1) := by
      simpa [add_comm] using List.range_succ_eq_map (n := g)
    rw [hr1, List.map_cons, List.map_map]
    simp only [CharP.cast_eq_zero, sub_zero, Finset.max'_mem S h, decide_true, List.cons.injEq,
      true_and]
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, Function.comp_apply,
      decide_eq_false_iff_not]
    have hj_lt : j < g := by simpa using hj₁
    intro hmem
    have := Finset.le_max' S' _ (Finset.mem_erase.mpr ⟨by omega, hmem⟩); omega
  · refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, decide_eq_decide]
    have heq_idx : S.max' h - ((g + 1 + j : ℕ) : ℤ) = M' - (j : ℤ) := by omega
    rw [heq_idx]
    change M' - (j : ℤ) ∈ S ↔ M' - (j : ℤ) ∈ S.erase M
    rw [Finset.mem_erase]; exact ⟨fun hm ↦ ⟨by omega, hm⟩, And.right⟩

/-- **Block-gap decomposition**: every $S$ with $|S| = n + 1$ has
`toWord S = wordBlocks n (wordGaps S)`. -/
theorem toWord_eq_wordBlocks_wordGaps {S : Finset ℤ} {n : ℕ} (hcard : S.card = n + 1) :
    toWord S = wordBlocks n (wordGaps S) := by
  induction n generalizing S with
  | zero => obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard; simp
  | succ m ih =>
    have h : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcard' : (S.erase (S.max' h)).card = m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem S h), hcard]; rfl
    have h' : (S.erase (S.max' h)).Nonempty := Finset.card_pos.mp (by omega)
    have hgap_top : wordGaps S (m + 1) =
        (S.max' h - (S.erase (S.max' h)).max' h' - 1).toNat := by
      have hzero : S.card - 1 - (m + 1) = 0 := by omega
      simp [wordGaps, hzero, h, h']
    have hgap_rest : ∀ k, 1 ≤ k → k ≤ m → wordGaps S k = wordGaps (S.erase (S.max' h)) k := by
      intro k _ hkm
      have hsub : S.card - 1 - k = ((S.erase (S.max' h)).card - 1 - k) + 1 := by omega
      simp only [wordGaps, hsub, Function.iterate_succ_apply, h, ↓reduceDIte]
    rw [toWord_eq_cons_replicate_append_erase_max' h h', ih hcard', wordBlocks_succ, hgap_top,
      wordBlocks_congr hgap_rest]

/-- When $S$ satisfies `IsBergman` and $|S| = n + 1$, every gap `wordGaps S k` ($1 \le k \le n$)
is at least $1$. -/
theorem one_le_wordGaps_of_isBergman {S : Finset ℤ} {n : ℕ} (hB : IsBergman S)
    (hcard : S.card = n + 1) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : 1 ≤ wordGaps S k :=
  isChain_wordBlocks_iff.mp
    (toWord_eq_wordBlocks_wordGaps hcard ▸ isBergman_iff_isChain_toWord.mp hB) k hk1 hkn

/-- Existential block-gap decomposition for any finite support set with $|S| = n + 1$. -/
theorem exists_wordBlocks_of_card_eq_succ {S : Finset ℤ} {n : ℕ} (hcard : S.card = n + 1) :
    ∃ s : ℕ → ℕ, toWord S = wordBlocks n s ∧ (IsBergman S → ∀ k, 1 ≤ k → k ≤ n → 1 ≤ s k) :=
  ⟨wordGaps S, toWord_eq_wordBlocks_wordGaps hcard,
    fun hB _ hk1 hkn ↦ one_le_wordGaps_of_isBergman hB hcard hk1 hkn⟩

/-- **Converse block-gap characterization**: if $S$ satisfies `IsBergman` and
`toWord S = wordBlocks n s`, then $|S| = n + 1$ and $1 \le s(k)$ for all $1 \le k \le n$. -/
theorem card_and_one_le_of_isBergman_of_toWord_eq_wordBlocks {S : Finset ℤ} {n : ℕ} {s : ℕ → ℕ}
    (hB : IsBergman S) (hw : toWord S = wordBlocks n s) :
    S.card = n + 1 ∧ ∀ k, 1 ≤ k → k ≤ n → 1 ≤ s k :=
  ⟨by rw [← count_true_toWord S, hw, count_true_wordBlocks],
    isChain_wordBlocks_iff.mp (hw ▸ isBergman_iff_isChain_toWord.mp hB)⟩

/-- Predicate asserting that a binary word $w$ ends with the terminal zero-block $1 0^s 1$. -/
def EndsWithZeroBlock (w : List Bool) (s : ℕ) : Prop :=
  ∃ pref : List Bool, w = pref ++ ([true] ++ List.replicate s false ++ [true])

/-- Explicit unfolding of `PaperLib.BasePhi.EndsWithZeroBlock`. -/
theorem endsWithZeroBlock_def (w : List Bool) (s : ℕ) :
    EndsWithZeroBlock w s =
      ∃ pref : List Bool, w = pref ++ ([true] ++ List.replicate s false ++ [true]) := by rfl

/-- Equivalence characterization of `PaperLib.BasePhi.EndsWithZeroBlock`. -/
@[grind =] theorem endsWithZeroBlock_iff {w : List Bool} {s : ℕ} :
    EndsWithZeroBlock w s ↔
      ∃ pref : List Bool, w = pref ++ ([true] ++ List.replicate s false ++ [true]) := Iff.rfl

/-- For every $n \ge 1$, `wordBlocks n s` ends with a zero block of length $s(1)$. -/
theorem endsWithZeroBlock_wordBlocks {n : ℕ} (hn : 1 ≤ n) (s : ℕ → ℕ) :
    EndsWithZeroBlock (wordBlocks n s) (s 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨pref, hpref⟩ := ih (Nat.le_add_left 1 k)
    refine ⟨(true :: List.replicate (s (k + 2)) false) ++ pref, ?_⟩
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, wordBlocks_succ, hpref]
    simp only [List.append_assoc]

private theorem replicate_false_append_true_inj :
    ∀ {s₁ s₂ : ℕ} {l₁ l₂ : List Bool},
      List.replicate s₁ false ++ (true :: l₁) = List.replicate s₂ false ++ (true :: l₂) → s₁ = s₂
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | s₁ + 1, s₂ + 1, _, _, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    exact congrArg (· + 1) (replicate_false_append_true_inj h)

/-- **Uniqueness of the terminal zero-block length**: `EndsWithZeroBlock w s` determines $s$. -/
theorem EndsWithZeroBlock.eq {w : List Bool} {s₁ s₂ : ℕ} (h₁ : EndsWithZeroBlock w s₁)
    (h₂ : EndsWithZeroBlock w s₂) : s₁ = s₂ := by
  obtain ⟨p₁, hp₁⟩ := h₁; obtain ⟨p₂, hp₂⟩ := h₂
  have hrev : (p₁ ++ ([true] ++ List.replicate s₁ false ++ [true])).reverse =
      (p₂ ++ ([true] ++ List.replicate s₂ false ++ [true])).reverse := by rw [← hp₁, ← hp₂]
  simp only [List.append_assoc, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.reverse_replicate, List.nil_append, List.cons_append, List.cons.injEq, true_and] at hrev
  exact replicate_false_append_true_inj hrev

/-- Positive-word evaluation `List Bool → FreeGroup Bool` mapping $b \mapsto \mathrm{of}(b)$. -/
def toFreeGroup (w : List Bool) : FreeGroup Bool := (w.map FreeGroup.of).prod

/-- Explicit unfolding of `PaperLib.BasePhi.toFreeGroup`. -/
theorem toFreeGroup_def (w : List Bool) : toFreeGroup w = (w.map FreeGroup.of).prod := by rfl

/-- `PaperLib.BasePhi.toFreeGroup` maps `[]` to `1`. -/
@[simp, grind =] theorem toFreeGroup_nil : toFreeGroup [] = 1 := by rfl

/-- `PaperLib.BasePhi.toFreeGroup` maps `b :: w` to `FreeGroup.of b * toFreeGroup w`. -/
@[simp, grind =] theorem toFreeGroup_cons (b : Bool) (w : List Bool) :
    toFreeGroup (b :: w) = FreeGroup.of b * toFreeGroup w := by simp [toFreeGroup]

/-- `PaperLib.BasePhi.toFreeGroup` maps `[b]` to `FreeGroup.of b`. -/
@[grind =] theorem toFreeGroup_singleton (b : Bool) : toFreeGroup [b] = FreeGroup.of b := by
  simp

/-- `PaperLib.BasePhi.toFreeGroup` maps concatenation `w₁ ++ w₂` to group multiplication. -/
@[simp, grind =] theorem toFreeGroup_append (w₁ w₂ : List Bool) :
    toFreeGroup (w₁ ++ w₂) = toFreeGroup w₁ * toFreeGroup w₂ := by simp [toFreeGroup]

private theorem toFreeGroup_eq_mk (w : List Bool) :
    toFreeGroup w = FreeGroup.mk (w.map fun b ↦ (b, true)) := by
  induction w with
  | nil => rfl
  | cons b tl ih =>
    rw [toFreeGroup_cons, ih, FreeGroup.of, FreeGroup.mul_mk, List.map_cons, List.singleton_append]

private theorem isReduced_map_true (w : List Bool) :
    FreeGroup.IsReduced (w.map fun b ↦ (b, true)) := by
  rw [FreeGroup.IsReduced, List.isChain_map]
  induction w with
  | nil => exact List.isChain_nil
  | cons b tl ih => rw [List.isChain_cons]; exact ⟨fun _ _ _ ↦ rfl, ih⟩

/-- **Injectivity of the free-group word embedding**: positive words over $\{0, 1\}$ suffer no
free-group cancellation, so `PaperLib.BasePhi.toFreeGroup` is injective. -/
theorem toFreeGroup_injective : Function.Injective toFreeGroup := by
  intro w₁ w₂ heq
  rw [toFreeGroup_eq_mk, toFreeGroup_eq_mk, FreeGroup.Red.exact] at heq
  obtain ⟨L, h₁, h₂⟩ := heq
  rw [(isReduced_map_true w₁).red_iff_eq] at h₁
  rw [(isReduced_map_true w₂).red_iff_eq] at h₂
  exact List.map_injective_iff.mpr (fun _ _ h ↦ (Prod.mk.inj h).1) (h₁.symm.trans h₂)

end PaperLib.BasePhi

namespace PaperLib.Nat

/-- Radix-free Bergman word `List Bool` of $N \in \mathbb{N}$ in base $\varphi$. -/
noncomputable def bergmanWord (N : ℕ) : List Bool := PaperLib.BasePhi.toWord (bergmanRep N)

/-- Explicit unfolding of `PaperLib.Nat.bergmanWord`. -/
theorem bergmanWord_def (N : ℕ) :
    bergmanWord N = PaperLib.BasePhi.toWord (bergmanRep N) := by rfl

/-- Base value `PaperLib.Nat.bergmanWord 0 = []`. -/
@[simp] theorem bergmanWord_zero : bergmanWord 0 = [] := by simp [bergmanWord]

/-- Base value `PaperLib.Nat.bergmanWord 1 = [true]`. -/
@[simp] theorem bergmanWord_one : bergmanWord 1 = [true] := by simp [bergmanWord]

/-- The Bergman word of any natural number has no two adjacent `true` bits. -/
theorem isChain_bergmanWord (N : ℕ) : (bergmanWord N).IsChain (fun a b ↦ !(a && b)) :=
  PaperLib.BasePhi.isBergman_iff_isChain_toWord.mp (isBergman_bergmanRep N)

end PaperLib.Nat

/-! ### Non-vacuity and sharpness benchmarks -/

namespace PaperLib.BasePhi

/-- Non-tautology benchmark: `{0, 1}` fails `IsBergman` and reduces in one `RevFlipStep` to `{2}`
with common evaluation $\varphi^2$. -/
theorem not_isBergman_zero_one_and_revFlip :
    ¬IsBergman ({0, 1} : Finset ℤ) ∧ RevFlipStep ({0, 1} : Finset ℤ) {2} ∧
      eval ({0, 1} : Finset ℤ) = eval ({2} : Finset ℤ) := by
  have hstep : RevFlipStep ({0, 1} : Finset ℤ) {2} := ⟨1, by decide, by decide⟩
  exact ⟨by decide, hstep, hstep.eval_eq⟩

/-- Sharpness of `eq_of_isBergman_of_eval_eq`: distinct finite sets can share evaluation when one
is not Bergman. -/
theorem exists_ne_and_eval_eq :
    ∃ S₁ S₂ : Finset ℤ, S₁ ≠ S₂ ∧ IsBergman S₂ ∧ eval S₁ = eval S₂ :=
  ⟨{0, 1}, {2}, by decide, isBergman_singleton 2, not_isBergman_zero_one_and_revFlip.2.2⟩

/-- Non-commutativity benchmark in `FreeGroup Bool` under `PaperLib.BasePhi.toFreeGroup`. -/
theorem toFreeGroup_true_false_ne_false_true :
    toFreeGroup [true, false] ≠ toFreeGroup [false, true] :=
  fun h ↦ by cases toFreeGroup_injective h

end PaperLib.BasePhi

namespace PaperLib.Nat

/-- Intended-domain multi-block benchmark at $N = 5$: `bergmanLeft 5 = 3`, `bergmanRight 5 = -4`,
and `bergmanWord 5 = 10001001` ends with a zero block of length $2$. -/
theorem bergmanWord_five_eq_and_endsWithZeroBlock :
    bergmanLeft 5 = 3 ∧ bergmanRight 5 = -4 ∧
      bergmanWord 5 = [true, false, false, false, true, false, false, true] ∧
      PaperLib.BasePhi.EndsWithZeroBlock (bergmanWord 5) 2 := by
  have hrep := bergmanRep_five
  have hne : ({3, -1, -4} : Finset ℤ).Nonempty := by decide
  have hmax : ({3, -1, -4} : Finset ℤ).max' hne = 3 :=
    le_antisymm (Finset.max'_le _ _ _ (by decide)) (Finset.le_max' _ 3 (by decide))
  have hmin : ({3, -1, -4} : Finset ℤ).min' hne = -4 :=
    le_antisymm (Finset.min'_le _ (-4) (by decide)) (Finset.le_min' _ _ _ (by decide))
  have hL : bergmanLeft 5 = 3 := by simp [bergmanLeft_def, hrep, hne, hmax]
  have hR : bergmanRight 5 = -4 := by simp [bergmanRight_def, hrep, hne, hmin]
  have hw : bergmanWord 5 = [true, false, false, false, true, false, false, true] := by
    simp only [bergmanWord_def, hrep, PaperLib.BasePhi.toWord_def, hne, ↓reduceDIte, hmax, hmin]
    decide
  exact ⟨hL, hR, hw, hw ▸ ⟨[true, false, false, false], rfl⟩⟩

end PaperLib.Nat
