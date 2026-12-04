/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import PaperLib.GroupTheory.Perm.LehmerSpectrum

/-!
# Lehmer Factorial Norm and Right-Invariant Lehmer Metric on Finite Symmetric Groups

This module develops the *Lehmer factorial norm* $\mathcal{LF}_2 : \mathfrak{S}_n \to \mathbb{N}$
and its induced right-invariant metric $d_{\mathrm{L}}$ on finite symmetric groups
`Equiv.Perm (Fin n)`, extending `PaperLib.GroupTheory.Perm.LehmerCode` and
`PaperLib.GroupTheory.Perm.LehmerSpectrum`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Lehmer factorial norm**: `Equiv.Perm.lehmerFactorialNorm σ` is defined by
   $$
     \mathcal{LF}_2(\sigma)
     = \sum_{i = 0}^{n - 1} \bigl(2^{n - 1 - i} - 2^{n - 1 - i - c_i(\sigma)}\bigr),
   $$
   where $c_i(\sigma) = \sigma.\mathrm{lehmerCode}\;i$ is the Lehmer code entry at index $i$.
2. **Extremal and transposition values**: $\mathcal{LF}_2(1) = 0$ uniquely characterizes the
   identity, $\mathcal{LF}_2(\overline{\varepsilon}_n) = 2^n - (n + 1)$ uniquely maximizes
   $\mathcal{LF}_2$ on `Equiv.Perm (Fin n)` (at `Fin.revPerm`), and adjacent transpositions satisfy
   $\mathcal{LF}_2(s_k) = 2^{n - 2 - k}$, strictly decreasing in $k$.
3. **Symmetry, adjacent-step identity, and triangle inequality**: counting right ascents
   $r_i(\sigma) = |\{j > i \mid \sigma(i) < \sigma(j)\}|$ yields
   $\mathcal{LF}_2(\sigma) + \sum_i 2^{r_i(\sigma)} = 2^n - 1$ (for $n \ge 1$) and the exact
   conjugation identity $r_i(\sigma) = r_{\sigma(i)}(\sigma^{-1})$, proving
   $\mathcal{LF}_2(\sigma^{-1}) = \mathcal{LF}_2(\sigma)$. Analyzing right multiplication by
   adjacent transpositions gives the exact step shift
   $|\mathcal{LF}_2(\sigma s_k) - \mathcal{LF}_2(\sigma)|
   = 2^{n - 2 - k - \min(c_k(\sigma), c_{k+1}(\sigma))} \le \mathcal{LF}_2(s_k)$;
   peeling off the largest right descent inductively establishes the subadditive triangle
   inequality $\mathcal{LF}_2(\sigma \tau) \le \mathcal{LF}_2(\sigma) + \mathcal{LF}_2(\tau)$.
4. **Right-invariant Lehmer distance and metric space**: `Equiv.Perm.lehmerDist σ τ` is
   $\mathcal{LF}_2(\sigma \tau^{-1})$, satisfying symmetry, definiteness, the triangle inequality,
   right-invariance, and an explicit `MetricSpace` instance on `Equiv.Perm.PermLehmer n`.

## Main definitions

* `Equiv.Perm.lehmerFactorialNorm`: the Lehmer factorial norm $\mathcal{LF}_2(\sigma)$ on
  `Equiv.Perm (Fin n)`.
* `Equiv.Perm.rightAscentCount`: right-ascent count $r_i(\sigma)$ complementary to
  `Equiv.Perm.lehmerCode`.
* `Equiv.Perm.lehmerDist`: the right-invariant Lehmer distance
  $d_{\mathrm{L}}(\sigma, \tau) = \mathcal{LF}_2(\sigma \tau^{-1})$.
* `Equiv.Perm.PermLehmer`, `Equiv.Perm.PermLehmer.toPermLehmer`,
  `Equiv.Perm.PermLehmer.ofPermLehmer`, `Equiv.Perm.PermLehmer.instDist`,
  `Equiv.Perm.PermLehmer.instPseudoMetricSpace`, `Equiv.Perm.PermLehmer.instMetricSpace`:
  type synonym equipping `Equiv.Perm (Fin n)` with its real-valued `MetricSpace` structure.

## Main results

* `Equiv.Perm.lehmerFactorialNorm_one`, `Equiv.Perm.lehmerFactorialNorm_eq_zero_iff`,
  `Equiv.Perm.lehmerFactorialNorm_pos_of_ne_one`: minimality and identity characterization.
* `Equiv.Perm.lehmerCode_revPerm`, `Equiv.Perm.lehmerFactorialNorm_revPerm`,
  `Equiv.Perm.lehmerFactorialNorm_le`, `Equiv.Perm.lehmerFactorialNorm_eq_max_iff`,
  `Equiv.Perm.isGreatest_range_lehmerFactorialNorm`: maximal value $2^n - (n + 1)$ and uniqueness
  at `Fin.revPerm`.
* `Equiv.Perm.lehmerCode_transposition`, `Equiv.Perm.lehmerFactorialNorm_transposition`,
  `Equiv.Perm.lehmerFactorialNorm_transposition_strictAnti`: exact values on adjacent
  transpositions and strict monotonicity from top to bottom rankings.
* `Equiv.Perm.lehmerCode_add_rightAscentCount`, `Equiv.Perm.rightAscentCount_inv_apply`,
  `Equiv.Perm.lehmerFactorialNorm_add_sum_two_pow_rightAscentCount`,
  `Equiv.Perm.lehmerFactorialNorm_inv`: right-ascent partition identity and inversion symmetry.
* `Equiv.Perm.lehmerFactorialNorm_mul_transposition_of_lt`,
  `Equiv.Perm.natAbs_lehmerFactorialNorm_mul_transposition_sub`,
  `Equiv.Perm.lehmerFactorialNorm_mul_transposition_le`,
  `Equiv.Perm.lehmerFactorialNorm_mul_le`: adjacent-transposition shift identity and triangle
  inequality.
* `Equiv.Perm.lehmerDist_self`, `Equiv.Perm.lehmerDist_eq_zero_iff`,
  `Equiv.Perm.lehmerDist_comm`, `Equiv.Perm.lehmerDist_one_right`,
  `Equiv.Perm.lehmerDist_one_left`, `Equiv.Perm.lehmerDist_mul_right`,
  `Equiv.Perm.lehmerDist_triangle`, `Equiv.Perm.lehmerDist_le`,
  `Equiv.Perm.lehmerDist_one_revPerm`, `Equiv.Perm.isGreatest_range_lehmerDist`:
  right-invariant Lehmer distance laws and sharp diameter $2^n - (n + 1)$.
* `Equiv.Perm.lehmerFactorialNorm_witness_four`: concrete nontrivial verification on `Fin 4`.

## References

* P. Zawiślak, *The Lehmer factorial norm on $S_n$*, arXiv:2111.03951 (2021),
  Definition 3.4 and Theorem 3.6.
* D. H. Lehmer, *Teaching combinatorial tricks to a computer*, in *Combinatorial Analysis*,
  Proc. Sympos. Appl. Math., Vol. 10, Amer. Math. Soc., Providence, RI (1960), pp. 179–193.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press (2012), Ch. 1 (§1.3), ISBN 978-1-107-60262-5.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics
  231, Springer, New York (2005), Ch. 1–2, ISBN 3-540-44238-3, MR2133266.

## Tags

symmetric group, permutation, Lehmer code, factorial norm, right-invariant metric, Coxeter length
-/

public section

open TauCeti TauCeti.BraidGroup

namespace Equiv.Perm

section LehmerFactorialNormDef

variable {n : ℕ}

/-- The Lehmer factorial norm $\mathcal{LF}_2(\sigma)$ of a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, defined by
$\sum_{i=0}^{n-1} (2^{n-1-i} - 2^{n-1-i-c_i(\sigma)})$. -/
@[expose] def lehmerFactorialNorm (σ : Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, (2 ^ (n - 1 - i.val) - 2 ^ (n - 1 - i.val - σ.lehmerCode i))

/-- Unfolding identity for `Equiv.Perm.lehmerFactorialNorm`. -/
theorem lehmerFactorialNorm_def (σ : Perm (Fin n)) :
    σ.lehmerFactorialNorm =
      ∑ i : Fin n, (2 ^ (n - 1 - i.val) - 2 ^ (n - 1 - i.val - σ.lehmerCode i)) :=
  rfl

/-- The Lehmer factorial norm of the identity permutation is zero. -/
@[simp, grind =]
theorem lehmerFactorialNorm_one : (1 : Perm (Fin n)).lehmerFactorialNorm = 0 := by
  simp [lehmerFactorialNorm_def]

/-- A permutation has Lehmer factorial norm zero if and only if it is the identity. -/
@[simp, grind =]
theorem lehmerFactorialNorm_eq_zero_iff {σ : Perm (Fin n)} :
    σ.lehmerFactorialNorm = 0 ↔ σ = 1 := by
  rw [lehmerFactorialNorm_def, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    rw [← lehmerCode_eq_zero_iff]
    intro i
    have hi := h i (Finset.mem_univ i)
    have hlt := σ.lehmerCode_lt i
    have hpow : 2 ^ (n - 1 - i.val - σ.lehmerCode i) ≤ 2 ^ (n - 1 - i.val) :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    have heq : 2 ^ (n - 1 - i.val - σ.lehmerCode i) = 2 ^ (n - 1 - i.val) := by omega
    have hinj := Nat.pow_right_injective (by omega : 1 < 2) heq
    omega
  · intro h i _
    subst h
    simp

/-- A non-identity permutation has strictly positive Lehmer factorial norm. -/
theorem lehmerFactorialNorm_pos_of_ne_one {σ : Perm (Fin n)} (hσ : σ ≠ 1) :
    0 < σ.lehmerFactorialNorm :=
  Nat.pos_of_ne_zero (mt lehmerFactorialNorm_eq_zero_iff.mp hσ)

end LehmerFactorialNormDef

section RightAscentsAndSymmetry

variable {n : ℕ}

/-- The number of right ascents of $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ strictly after index
$i$: $r_i(\sigma) = |\{j \in \mathrm{Fin}\,n \mid i < j \wedge \sigma(i) < \sigma(j)\}|$. -/
@[expose] def rightAscentCount (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ i < σ j).card

/-- Unfolding identity for `Equiv.Perm.rightAscentCount`. -/
theorem rightAscentCount_def (σ : Perm (Fin n)) (i : Fin n) :
    σ.rightAscentCount i = (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ i < σ j).card :=
  rfl

private lemma card_filter_lt_fin (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ i < j).card = n - 1 - i.val := by
  rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]

/-- At every index $i$, the Lehmer code entry and the right ascent count sum to $n - 1 - i$. -/
theorem lehmerCode_add_rightAscentCount (σ : Perm (Fin n)) (i : Fin n) :
    σ.lehmerCode i + σ.rightAscentCount i = n - 1 - i.val := by
  rw [lehmerCode_def, rightAscentCount_def]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun j : Fin n ↦ i < j) (fun j : Fin n ↦ σ j < σ i)
  have h1 : (Finset.univ.filter fun j : Fin n ↦ i < j).filter (fun j : Fin n ↦ σ j < σ i) =
      Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ j < σ i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : (Finset.univ.filter fun j : Fin n ↦ i < j).filter (fun j : Fin n ↦ ¬σ j < σ i) =
      Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ i < σ j := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    refine ⟨fun ⟨hij, hle⟩ ↦ ⟨hij, lt_of_le_of_ne hle fun heq ↦ hij.ne (σ.injective heq)⟩,
      fun ⟨hij, hlt⟩ ↦ ⟨hij, hlt.le⟩⟩
  rw [h1, h2, card_filter_lt_fin i] at hpart
  exact hpart

/-- The complement exponent $n - 1 - i - c_i(\sigma)$ equals `σ.rightAscentCount i`. -/
theorem sub_lehmerCode_eq_rightAscentCount (σ : Perm (Fin n)) (i : Fin n) :
    n - 1 - i.val - σ.lehmerCode i = σ.rightAscentCount i := by
  have h := σ.lehmerCode_add_rightAscentCount i
  omega

/-- Reindexing right ascents under inversion: $r_{\sigma(i)}(\sigma^{-1}) = r_i(\sigma)$. -/
theorem rightAscentCount_inv_apply (σ : Perm (Fin n)) (i : Fin n) :
    σ⁻¹.rightAscentCount (σ i) = σ.rightAscentCount i := by
  rw [rightAscentCount_def, rightAscentCount_def]
  refine Finset.card_bij (fun y _ ↦ σ⁻¹ y) ?_ ?_ ?_
  · intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa using h2
    · simpa using h1
  · intro _ _ _ _ h
    exact σ⁻¹.injective h
  · intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ?_⟩, σ.symm_apply_apply j⟩
    simpa using h1

private lemma sum_two_pow_sub_fin : ∀ n : ℕ, (∑ i : Fin n, 2 ^ (n - 1 - i.val)) = 2 ^ n - 1
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_succ]
    have hhead : 2 ^ (m + 1 - 1 - (0 : Fin (m + 1)).val) = 2 ^ m := by simp
    have htail : (∑ i : Fin m, 2 ^ (m + 1 - 1 - i.succ.val)) =
        ∑ i : Fin m, 2 ^ (m - 1 - i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ]
      congr 1
      omega
    rw [hhead, htail, sum_two_pow_sub_fin m]
    have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Fundamental partition identity for the Lehmer factorial norm: for any
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$,
$\mathcal{LF}_2(\sigma) + \sum_{i} 2^{r_i(\sigma)} = 2^n - 1$. -/
theorem lehmerFactorialNorm_add_sum_two_pow_rightAscentCount (σ : Perm (Fin n)) :
    σ.lehmerFactorialNorm + ∑ i : Fin n, 2 ^ σ.rightAscentCount i = 2 ^ n - 1 := by
  rw [lehmerFactorialNorm_def]
  have hle : ∀ i : Fin n, 2 ^ σ.rightAscentCount i ≤ 2 ^ (n - 1 - i.val) := fun i ↦ by
    rw [← sub_lehmerCode_eq_rightAscentCount]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hsum : ∑ i : Fin n, (2 ^ (n - 1 - i.val) - 2 ^ (n - 1 - i.val - σ.lehmerCode i)) =
      ∑ i : Fin n, (2 ^ (n - 1 - i.val) - 2 ^ σ.rightAscentCount i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sub_lehmerCode_eq_rightAscentCount]
  rw [hsum, ← Finset.sum_add_distrib]
  have hcongr : (∑ i : Fin n, ((2 ^ (n - 1 - i.val) - 2 ^ σ.rightAscentCount i) +
      2 ^ σ.rightAscentCount i)) = ∑ i : Fin n, 2 ^ (n - 1 - i.val) :=
    Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
  rw [hcongr, sum_two_pow_sub_fin n]

/-- **Symmetry of the Lehmer factorial norm**:
$\mathcal{LF}_2(\sigma^{-1}) = \mathcal{LF}_2(\sigma)$ for all
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_inv (σ : Perm (Fin n)) :
    σ⁻¹.lehmerFactorialNorm = σ.lehmerFactorialNorm := by
  have h1 := σ.lehmerFactorialNorm_add_sum_two_pow_rightAscentCount
  have h2 := σ⁻¹.lehmerFactorialNorm_add_sum_two_pow_rightAscentCount
  have hsum : (∑ y : Fin n, 2 ^ σ⁻¹.rightAscentCount y) =
      ∑ i : Fin n, 2 ^ σ.rightAscentCount i := by
    rw [← Equiv.sum_comp σ (fun y : Fin n ↦ 2 ^ σ⁻¹.rightAscentCount y)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [rightAscentCount_inv_apply]
  omega

end RightAscentsAndSymmetry

section ExtremalAndTranspositions

variable {n : ℕ}

/-- Every Lehmer code entry of the reversal permutation `Fin.revPerm` at position `i` equals
`n - 1 - i.val`. -/
@[simp, grind =]
theorem lehmerCode_revPerm (i : Fin n) :
    (Fin.revPerm : Perm (Fin n)).lehmerCode i = n - 1 - i.val := by
  rw [lehmerCode_def]
  have heq : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ Fin.revPerm j < Fin.revPerm i) =
      Finset.univ.filter fun j : Fin n ↦ i < j := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.lt_def,
      Fin.val_rev]
    exact ⟨fun ⟨hij, _⟩ ↦ hij, fun hij ↦ ⟨hij, by omega⟩⟩
  rw [heq, card_filter_lt_fin i]

/-- The Lehmer factorial norm of the reversal permutation `Fin.revPerm` equals $2^n - (n + 1)$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_revPerm (n : ℕ) :
    (Fin.revPerm : Perm (Fin n)).lehmerFactorialNorm = 2 ^ n - (n + 1) := by
  have h := (Fin.revPerm : Perm (Fin n)).lehmerFactorialNorm_add_sum_two_pow_rightAscentCount
  have hsum : (∑ i : Fin n, 2 ^ (Fin.revPerm : Perm (Fin n)).rightAscentCount i) = n := by
    have h0 : ∀ i : Fin n, (Fin.revPerm : Perm (Fin n)).rightAscentCount i = 0 := fun i ↦ by
      rw [← sub_lehmerCode_eq_rightAscentCount, lehmerCode_revPerm, Nat.sub_self]
    simp [h0]
  rw [hsum] at h
  cases n with
  | zero => simp [lehmerFactorialNorm_def]
  | succ m => omega

/-- Upper bound on the Lehmer factorial norm: $\mathcal{LF}_2(\sigma) \le 2^n - (n + 1)$ for all
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem lehmerFactorialNorm_le (σ : Perm (Fin n)) :
    σ.lehmerFactorialNorm ≤ 2 ^ n - (n + 1) := by
  have h := σ.lehmerFactorialNorm_add_sum_two_pow_rightAscentCount
  have hge : n ≤ ∑ i : Fin n, 2 ^ σ.rightAscentCount i := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, 2 ^ σ.rightAscentCount i :=
        Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow _ _ (by omega)
  cases n with
  | zero => simp [lehmerFactorialNorm_def]
  | succ m => omega

/-- The reversal permutation `Fin.revPerm` is the unique maximizer of `lehmerFactorialNorm` on
`Equiv.Perm (Fin n)`. -/
theorem lehmerFactorialNorm_eq_max_iff {σ : Perm (Fin n)} :
    σ.lehmerFactorialNorm = 2 ^ n - (n + 1) ↔ σ = Fin.revPerm := by
  constructor
  · intro hmax
    have h := σ.lehmerFactorialNorm_add_sum_two_pow_rightAscentCount
    have hge : ∀ i : Fin n, 1 ≤ 2 ^ σ.rightAscentCount i := fun i ↦ Nat.one_le_pow _ _ (by omega)
    have hsum_eq : ∑ _i : Fin n, 1 = ∑ i : Fin n, 2 ^ σ.rightAscentCount i := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      cases n with
      | zero => simp
      | succ m =>
        have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
        omega
    have heach : ∀ i : Fin n, 1 = 2 ^ σ.rightAscentCount i := fun i ↦
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hge j).mp hsum_eq i (Finset.mem_univ i)
    apply lehmerCode_injective
    ext i
    rw [lehmerCode_revPerm]
    have hri : σ.rightAscentCount i = 0 :=
      Nat.pow_right_injective (by omega : 1 < 2) (heach i).symm
    have hadd := σ.lehmerCode_add_rightAscentCount i
    omega
  · intro h
    subst h
    exact lehmerFactorialNorm_revPerm n

/-- The greatest value attained by `lehmerFactorialNorm` on `Equiv.Perm (Fin n)` is
$2^n - (n + 1)$. -/
theorem isGreatest_range_lehmerFactorialNorm (n : ℕ) :
    IsGreatest (Set.range (lehmerFactorialNorm (n := n))) (2 ^ n - (n + 1)) :=
  ⟨⟨Fin.revPerm, lehmerFactorialNorm_revPerm n⟩,
    by rintro _ ⟨σ, rfl⟩; exact lehmerFactorialNorm_le σ⟩

/-- The Lehmer code of the adjacent transposition `transposition s` is `1` at `strand s` and `0`
elsewhere. -/
theorem lehmerCode_transposition (s : Fin (n - 1)) (x : Fin n) :
    (transposition s).lehmerCode x = if x = strand s then 1 else 0 := by
  have h1 : (1 : Perm (Fin n)) (strand s) < (1 : Perm (Fin n)) (strandSucc s) := by
    simp [Fin.lt_def]
  have h := lehmerCode_mul_simple_of_lt (σ := (1 : Perm (Fin n))) (k := s) h1 x
  simp only [one_mul, permCoxeterSystem_simple, lehmerCode_one, zero_add] at h
  rw [h]
  split_ifs <;> rfl

/-- The Lehmer factorial norm of the adjacent transposition `transposition s` ($0 \le s < n - 1$)
equals $2^{n - 2 - s}$. -/
@[simp, grind =]
theorem lehmerFactorialNorm_transposition (s : Fin (n - 1)) :
    (transposition s).lehmerFactorialNorm = 2 ^ (n - 2 - s.val) := by
  rw [lehmerFactorialNorm_def, Finset.sum_eq_single (strand s)]
  · simp only [lehmerCode_transposition, ↓reduceIte, val_strand]
    have hs : s.val + 1 ≤ n - 1 := s.isLt
    have hsub : n - 1 - s.val = (n - 2 - s.val) + 1 := by omega
    rw [hsub, Nat.add_sub_cancel, pow_succ]
    omega
  · intro x _ hx
    simp [lehmerCode_transposition, hx]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Adjacent transpositions have strictly decreasing Lehmer factorial norms from the top position
($s = 0$) down to the bottom position ($s = n - 2$). -/
theorem lehmerFactorialNorm_transposition_strictAnti :
    StrictAnti (fun s : Fin (n - 1) ↦ (transposition s).lehmerFactorialNorm) := by
  intro s₁ s₂ hlt
  dsimp only
  rw [lehmerFactorialNorm_transposition, lehmerFactorialNorm_transposition]
  refine Nat.pow_lt_pow_right (by omega : 1 < 2) ?_
  have : s₂.val < n - 1 := s₂.isLt
  have : s₁.val < s₂.val := hlt
  omega

end ExtremalAndTranspositions

section StepAndTriangle

variable {n : ℕ}

private lemma sum_fin_eq_strand_add_strandSucc_add_erase (f : Fin n → ℕ) (k : Fin (n - 1)) :
    ∑ x : Fin n, f x =
      f (strand k) + f (strandSucc k) +
        ∑ x ∈ (Finset.univ.erase (strand k)).erase (strandSucc k), f x := by
  have hne : strand k ≠ strandSucc k := strand_ne_strandSucc k
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (strand k)),
    ← Finset.add_sum_erase (Finset.univ.erase (strand k)) f
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  ring

/-- Exact Lehmer factorial norm increment under right multiplication by a non-descent adjacent
transposition `transposition k`:
$\mathcal{LF}_2(\sigma s_k) = \mathcal{LF}_2(\sigma) + 2^{n - 2 - k - c_k(\sigma)}$. -/
theorem lehmerFactorialNorm_mul_transposition_of_lt {σ : Perm (Fin n)} {k : Fin (n - 1)}
    (h : σ (strand k) < σ (strandSucc k)) :
    (σ * transposition k).lehmerFactorialNorm =
      σ.lehmerFactorialNorm + 2 ^ (n - 2 - k.val - σ.lehmerCode (strand k)) := by
  -- Step 1: bound `σ.lehmerCode (strand k) < n - 1 - k` from the right ascent `(k, k + 1)`.
  have : k.val < n - 1 := k.isLt
  have hc_lt : σ.lehmerCode (strand k) < n - 1 - k.val := by
    have hlt : σ.lehmerCode (strand k) < n - (strand k).val := σ.lehmerCode_lt (strand k)
    rw [val_strand] at hlt
    have hne : σ.lehmerCode (strand k) ≠ n - 1 - k.val := fun heq ↦ by
      have h0 : σ.rightAscentCount (strand k) = 0 := by
        have := σ.sub_lehmerCode_eq_rightAscentCount (strand k)
        rw [val_strand] at this
        omega
      have hpos : 0 < σ.rightAscentCount (strand k) := by
        rw [rightAscentCount_def, Finset.card_pos]
        exact ⟨strandSucc k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp), h⟩⟩
      omega
    omega
  -- Step 2: compute the updated Lehmer code and right ascent counts of `σ * transposition k`.
  have hcode : ∀ x : Fin n, (σ * transposition k).lehmerCode x =
      if x = strand k then σ.lehmerCode (strandSucc k) + 1
      else if x = strandSucc k then σ.lehmerCode (strand k)
      else σ.lehmerCode x := fun x ↦ by
    simpa only [permCoxeterSystem_simple] using lehmerCode_mul_simple_of_lt h x
  have hasc : ∀ x : Fin n, (σ * transposition k).rightAscentCount x =
      if x = strand k then σ.rightAscentCount (strandSucc k)
      else if x = strandSucc k then σ.rightAscentCount (strand k) - 1
      else σ.rightAscentCount x := by
    intro x
    rw [← sub_lehmerCode_eq_rightAscentCount, hcode x]
    split_ifs with h1 h2
    · subst h1
      rw [← sub_lehmerCode_eq_rightAscentCount, val_strand, val_strandSucc]
      omega
    · subst h2
      rw [← sub_lehmerCode_eq_rightAscentCount, val_strand, val_strandSucc]
      omega
    · rw [sub_lehmerCode_eq_rightAscentCount]
  -- Step 3: isolate the swapped coordinates `{strand k, strandSucc k}` in the partition identity.
  have h1 := σ.lehmerFactorialNorm_add_sum_two_pow_rightAscentCount
  have h2 := (σ * transposition k).lehmerFactorialNorm_add_sum_two_pow_rightAscentCount
  have hne : strand k ≠ strandSucc k := strand_ne_strandSucc k
  let f : Fin n → ℕ := fun x ↦ 2 ^ (σ * transposition k).rightAscentCount x
  let g : Fin n → ℕ := fun x ↦ 2 ^ σ.rightAscentCount x
  have hsplit_f := sum_fin_eq_strand_add_strandSucc_add_erase f k
  have hsplit_g := sum_fin_eq_strand_add_strandSucc_add_erase g k
  have htail : ∑ x ∈ (Finset.univ.erase (strand k)).erase (strandSucc k), f x =
      ∑ x ∈ (Finset.univ.erase (strand k)).erase (strandSucc k), g x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : x ≠ strandSucc k := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ strand k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [f, g, hasc x, hx1, hx2]
  have hfk : f (strand k) = g (strandSucc k) := by simp [f, g, hasc (strand k)]
  have hfks : f (strandSucc k) = 2 ^ (σ.rightAscentCount (strand k) - 1) := by
    simp [f, hasc (strandSucc k), hne.symm]
  have hrpos : 1 ≤ σ.rightAscentCount (strand k) := by
    rw [← sub_lehmerCode_eq_rightAscentCount, val_strand]
    omega
  have hg_split : g (strand k) = 2 ^ (σ.rightAscentCount (strand k) - 1) +
      2 ^ (σ.rightAscentCount (strand k) - 1) := by
    have hsucc : σ.rightAscentCount (strand k) = (σ.rightAscentCount (strand k) - 1) + 1 := by
      omega
    dsimp only [g]
    conv_lhs => rw [hsucc, pow_succ]
    ring
  have hexp : σ.rightAscentCount (strand k) - 1 = n - 2 - k.val - σ.lehmerCode (strand k) := by
    rw [← sub_lehmerCode_eq_rightAscentCount, val_strand]
    omega
  change σ.lehmerFactorialNorm + ∑ x : Fin n, g x = 2 ^ n - 1 at h1
  change (σ * transposition k).lehmerFactorialNorm + ∑ x : Fin n, f x = 2 ^ n - 1 at h2
  rw [hsplit_g, hg_split, hexp] at h1
  rw [hsplit_f, hfk, hfks, htail, hexp] at h2
  omega

/-- Exact symmetric absolute difference of `lehmerFactorialNorm` under right multiplication by an
adjacent transposition `transposition k`:
$|\mathcal{LF}_2(\sigma s_k) - \mathcal{LF}_2(\sigma)|
= 2^{n - 2 - k - \min(c_k(\sigma), c_{k+1}(\sigma))}$. -/
theorem natAbs_lehmerFactorialNorm_mul_transposition_sub (σ : Perm (Fin n)) (k : Fin (n - 1)) :
    Int.natAbs (((σ * transposition k).lehmerFactorialNorm : ℤ) - σ.lehmerFactorialNorm) =
      2 ^ (n - 2 - k.val - min (σ.lehmerCode (strand k)) (σ.lehmerCode (strandSucc k))) := by
  rcases (σ.injective.ne (strand_ne_strandSucc k)).lt_or_gt with h | h
  · have hstep := lehmerFactorialNorm_mul_transposition_of_lt h
    have hle : σ.lehmerCode (strand k) ≤ σ.lehmerCode (strandSucc k) := by
      rw [lehmerCode_def, lehmerCode_def]
      refine Finset.card_le_card_of_injOn id ?_ fun _ _ _ _ heq ↦ heq
      intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
      have hjk : strand k < j := hj.1
      have hne : j ≠ strandSucc k := by
        intro heq
        subst heq
        exact lt_asymm h hj.2
      have hlt_j : strandSucc k < j := by
        rw [Fin.lt_def, val_strandSucc]
        have h1 : (strand k).val < j.val := hjk
        have h2 : j.val ≠ (strandSucc k).val := fun hv ↦ hne (Fin.ext hv)
        rw [val_strand] at h1
        rw [val_strandSucc] at h2
        omega
      exact ⟨hlt_j, lt_trans hj.2 h⟩
    rw [min_eq_left hle, hstep]
    push_cast
    simp
  · set τ := σ * transposition k
    have hτ : τ (strand k) < τ (strandSucc k) := by simpa [τ] using h
    have hσ : τ * transposition k = σ := by simp [τ]
    have hstep := lehmerFactorialNorm_mul_transposition_of_lt hτ
    rw [hσ] at hstep
    have hcode : τ.lehmerCode (strand k) = σ.lehmerCode (strandSucc k) := by
      have := lehmerCode_mul_simple_of_lt hτ (strandSucc k)
      rw [permCoxeterSystem_simple, hσ] at this
      have hne : strandSucc k ≠ strand k := (strand_ne_strandSucc k).symm
      simpa [hne] using this.symm
    have hle : σ.lehmerCode (strandSucc k) ≤ σ.lehmerCode (strand k) := by
      rw [lehmerCode_def, lehmerCode_def]
      have hsub : (Finset.univ.filter fun j : Fin n ↦ strandSucc k < j ∧ σ j < σ (strandSucc k)) ⊆
          Finset.univ.filter fun j : Fin n ↦ strand k < j ∧ σ j < σ (strand k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨lt_trans (Fin.lt_def.mpr (by simp)) hj.1, lt_trans hj.2 h⟩
      exact Finset.card_le_card hsub
    rw [min_eq_right hle]
    rw [hcode] at hstep
    rw [hstep]
    push_cast
    simp

/-- Single adjacent-transposition step bound:
$\mathcal{LF}_2(\sigma s_k) \le \mathcal{LF}_2(\sigma) + \mathcal{LF}_2(s_k)$. -/
theorem lehmerFactorialNorm_mul_transposition_le (σ : Perm (Fin n)) (k : Fin (n - 1)) :
    (σ * transposition k).lehmerFactorialNorm ≤
      σ.lehmerFactorialNorm + (transposition k).lehmerFactorialNorm := by
  rw [lehmerFactorialNorm_transposition]
  have hdiff := natAbs_lehmerFactorialNorm_mul_transposition_sub σ k
  have hpow : 2 ^ (n - 2 - k.val - min (σ.lehmerCode (strand k)) (σ.lehmerCode (strandSucc k))) ≤
      2 ^ (n - 2 - k.val) := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  omega

private lemma apply_lt_of_forall_strand_lt {τ : Perm (Fin n)} {k : Fin (n - 1)}
    (hk_max : ∀ i : Fin (n - 1), k < i → τ (strand i) < τ (strandSucc i))
    {a b : Fin n} (ha : (strandSucc k).val ≤ a.val) (hab : a < b) :
    τ a < τ b := by
  have hstep : ∀ d : ℕ, ∀ x : Fin n, (strandSucc k).val ≤ x.val → (hxlt : x.val + d + 1 < n) →
      τ x < τ ⟨x.val + d + 1, hxlt⟩ := by
    intro d
    induction d with
    | zero =>
      intro x hx hxlt
      have hxk : k.val + 1 ≤ x.val := by simpa [val_strandSucc] using hx
      let i : Fin (n - 1) := ⟨x.val, by omega⟩
      have hki : k < i := Fin.lt_def.mpr (by change k.val < x.val; omega)
      have h1 : strand i = x := Fin.ext (val_strand i)
      have h2 : strandSucc i = ⟨x.val + 0 + 1, hxlt⟩ := Fin.ext (by simp [i])
      have hlt_step := hk_max i hki
      rwa [h1, h2] at hlt_step
    | succ d ih =>
      intro x hx hxlt
      have hxk : k.val + 1 ≤ x.val := by simpa [val_strandSucc] using hx
      have hx1 : x.val + d + 1 < n := by omega
      have hfirst := ih x hx hx1
      let y : Fin n := ⟨x.val + d + 1, hx1⟩
      let i : Fin (n - 1) := ⟨x.val + d + 1, by omega⟩
      have hki : k < i := Fin.lt_def.mpr (by change k.val < x.val + d + 1; omega)
      have h1 : strand i = y := Fin.ext (val_strand i)
      have h2 : strandSucc i = ⟨x.val + (d + 1) + 1, hxlt⟩ := Fin.ext (by simp [i]; ring)
      have hlt_step := hk_max i hki
      rw [h1, h2] at hlt_step
      exact lt_trans hfirst hlt_step
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 := ⟨b.val - a.val - 1, by
    have : a.val < b.val := hab; omega⟩
  have hfin : (⟨a.val + d + 1, by omega⟩ : Fin n) = b := Fin.ext hd.symm
  rw [← hfin]
  exact hstep d a ha (by omega)

/-- Every non-identity permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ possesses a right
descent $k$ whose peeling decomposes the norm additively:
$\mathcal{LF}_2(\tau) = \mathcal{LF}_2(\tau s_k) + \mathcal{LF}_2(s_k)$ with
$\ell(\tau s_k) < \ell(\tau)$. -/
private theorem exists_rightDescent_lehmerFactorialNorm_eq {τ : Perm (Fin n)} (hτ : τ ≠ 1) :
    ∃ k : Fin (n - 1),
      (permCoxeterSystem n).length (τ * transposition k) < (permCoxeterSystem n).length τ ∧
      τ.lehmerFactorialNorm = (τ * transposition k).lehmerFactorialNorm +
        (transposition k).lehmerFactorialNorm := by
  -- Step 1: pick the largest right descent `k` of `τ` and set `ρ = τ * transposition k`.
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun i : Fin (n - 1) ↦
    τ (strandSucc i) < τ (strand i)
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := (permCoxeterSystem n).exists_rightDescent_of_ne_one hτ
    rw [isRightDescent_permCoxeterSystem_iff] at hk
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k : Fin (n - 1) := S.max' hSne
  have hk_desc : τ (strandSucc k) < τ (strand k) :=
    (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hk_max : ∀ i : Fin (n - 1), k < i → τ (strand i) < τ (strandSucc i) := by
    intro i hi
    have hnot : i ∉ S := fun him ↦ (not_le.mpr hi) (Finset.le_max' S i him)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact lt_of_le_of_ne hnot (τ.injective.ne (strand_ne_strandSucc i))
  set ρ : Perm (Fin n) := τ * transposition k
  have hρ_lt : ρ (strand k) < ρ (strandSucc k) := by simpa [ρ] using hk_desc
  have hρ_mul : ρ * transposition k = τ := by simp [ρ]
  have hlen : (permCoxeterSystem n).length ρ < (permCoxeterSystem n).length τ := by
    have hrd : (permCoxeterSystem n).IsRightDescent τ k :=
      isRightDescent_permCoxeterSystem_iff.mpr hk_desc
    have := (permCoxeterSystem n).length_mul_simple τ k
    rw [CoxeterSystem.IsRightDescent] at hrd
    rw [permCoxeterSystem_simple] at hrd this
    change (permCoxeterSystem n).length ρ < _ at hrd
    omega
  -- Step 2: maximality of `k` makes `τ` strictly increasing from `strandSucc k`, so `c_k(ρ) = 0`.
  have hcode0 : ρ.lehmerCode (strand k) = 0 := by
    rw [lehmerCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hkj, hlt⟩
    have hkj_val : k.val < j.val := by simpa [val_strand] using (Fin.lt_def.mp hkj)
    rcases eq_or_ne j (strandSucc k) with rfl | hjne
    · exact lt_asymm hlt hρ_lt
    · have hj_ge : k.val + 1 < j.val := by
        have hv : j.val ≠ k.val + 1 := by
          simpa [val_strandSucc] using fun hval ↦ hjne (Fin.ext hval)
        omega
      have hρk : ρ (strand k) = τ (strandSucc k) := by simp [ρ]
      have hρj : ρ j = τ j := by
        have htj : transposition k j = j := by
          apply Fin.ext
          rw [val_transposition_apply]
          split_ifs with h1 h2 <;> omega
        simp [ρ, htj]
      rw [hρk, hρj] at hlt
      exact lt_asymm hlt
        (apply_lt_of_forall_strand_lt hk_max le_rfl
          (Fin.lt_def.mpr (by rw [val_strandSucc]; exact hj_ge)))
  -- Step 3: apply the non-descent step identity to `ρ` at `k`.
  have hadd := lehmerFactorialNorm_mul_transposition_of_lt hρ_lt
  rw [hρ_mul, hcode0, Nat.sub_zero, ← lehmerFactorialNorm_transposition k] at hadd
  exact ⟨k, hlen, hadd⟩

/-- **Triangle inequality for the Lehmer factorial norm**:
$\mathcal{LF}_2(\sigma \tau) \le \mathcal{LF}_2(\sigma) + \mathcal{LF}_2(\tau)$ for all
$\sigma, \tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem lehmerFactorialNorm_mul_le (σ τ : Perm (Fin n)) :
    (σ * τ).lehmerFactorialNorm ≤ σ.lehmerFactorialNorm + τ.lehmerFactorialNorm := by
  suffices ∀ l : ℕ, ∀ τ : Perm (Fin n), (permCoxeterSystem n).length τ = l →
      (σ * τ).lehmerFactorialNorm ≤ σ.lehmerFactorialNorm + τ.lehmerFactorialNorm from
    this ((permCoxeterSystem n).length τ) τ rfl
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro τ hl
    by_cases hτ : τ = 1
    · subst hτ; simp
    · obtain ⟨k, hlen, hnorm⟩ := exists_rightDescent_lehmerFactorialNorm_eq hτ
      set ρ : Perm (Fin n) := τ * transposition k
      have hih := ih ((permCoxeterSystem n).length ρ) (hl ▸ hlen) ρ rfl
      have hstep := lehmerFactorialNorm_mul_transposition_le (σ * ρ) k
      have hmul : (σ * ρ) * transposition k = σ * τ := by
        rw [mul_assoc]; simp [ρ]
      rw [hmul] at hstep
      omega

end StepAndTriangle

section LehmerMetric

variable {n : ℕ}

/-- The Lehmer distance $d_{\mathrm{L}}(\sigma, \tau) = \mathcal{LF}_2(\sigma \tau^{-1})$ on
`Equiv.Perm (Fin n)`. -/
@[expose] def lehmerDist (σ τ : Perm (Fin n)) : ℕ :=
  (σ * τ⁻¹).lehmerFactorialNorm

/-- Unfolding identity for `Equiv.Perm.lehmerDist`. -/
theorem lehmerDist_def (σ τ : Perm (Fin n)) :
    σ.lehmerDist τ = (σ * τ⁻¹).lehmerFactorialNorm :=
  rfl

/-- The Lehmer distance from a permutation to itself is zero. -/
@[simp, grind =]
theorem lehmerDist_self (σ : Perm (Fin n)) : σ.lehmerDist σ = 0 := by
  rw [lehmerDist_def, mul_inv_cancel, lehmerFactorialNorm_one]

/-- Two permutations have Lehmer distance zero if and only if they are equal. -/
@[simp, grind =]
theorem lehmerDist_eq_zero_iff {σ τ : Perm (Fin n)} : σ.lehmerDist τ = 0 ↔ σ = τ := by
  rw [lehmerDist_def, lehmerFactorialNorm_eq_zero_iff, mul_inv_eq_one]

/-- Symmetry of the Lehmer distance:
$d_{\mathrm{L}}(\sigma, \tau) = d_{\mathrm{L}}(\tau, \sigma)$. -/
theorem lehmerDist_comm (σ τ : Perm (Fin n)) : σ.lehmerDist τ = τ.lehmerDist σ := by
  rw [lehmerDist_def, lehmerDist_def, ← lehmerFactorialNorm_inv (σ * τ⁻¹), mul_inv_rev, inv_inv]

/-- The Lehmer distance to the identity equals the Lehmer factorial norm. -/
@[simp, grind =]
theorem lehmerDist_one_right (σ : Perm (Fin n)) : σ.lehmerDist 1 = σ.lehmerFactorialNorm := by
  rw [lehmerDist_def, inv_one, mul_one]

/-- The Lehmer distance from the identity equals the Lehmer factorial norm. -/
@[simp, grind =]
theorem lehmerDist_one_left (σ : Perm (Fin n)) :
    (1 : Perm (Fin n)).lehmerDist σ = σ.lehmerFactorialNorm := by
  rw [lehmerDist_comm, lehmerDist_one_right]

/-- Right-invariance of the Lehmer distance:
$d_{\mathrm{L}}(\sigma \rho, \tau \rho) = d_{\mathrm{L}}(\sigma, \tau)$. -/
@[simp, grind =]
theorem lehmerDist_mul_right (σ τ ρ : Perm (Fin n)) :
    (σ * ρ).lehmerDist (τ * ρ) = σ.lehmerDist τ := by
  rw [lehmerDist_def, lehmerDist_def, mul_inv_rev, mul_assoc, ← mul_assoc ρ ρ⁻¹ τ⁻¹,
    mul_inv_cancel, one_mul]

/-- Triangle inequality for the Lehmer distance:
$d_{\mathrm{L}}(\sigma, \rho) \le d_{\mathrm{L}}(\sigma, \tau) + d_{\mathrm{L}}(\tau, \rho)$. -/
theorem lehmerDist_triangle (σ τ ρ : Perm (Fin n)) :
    σ.lehmerDist ρ ≤ σ.lehmerDist τ + τ.lehmerDist ρ := by
  rw [lehmerDist_def, lehmerDist_def, lehmerDist_def]
  have hmul : σ * ρ⁻¹ = (σ * τ⁻¹) * (τ * ρ⁻¹) := by group
  rw [hmul]
  exact lehmerFactorialNorm_mul_le (σ * τ⁻¹) (τ * ρ⁻¹)

/-- Upper bound on the Lehmer distance: $d_{\mathrm{L}}(\sigma, \tau) \le 2^n - (n + 1)$. -/
theorem lehmerDist_le (σ τ : Perm (Fin n)) : σ.lehmerDist τ ≤ 2 ^ n - (n + 1) := by
  rw [lehmerDist_def]
  exact lehmerFactorialNorm_le (σ * τ⁻¹)

/-- The identity permutation and the reversal permutation `Fin.revPerm` lie at the maximal Lehmer
distance $2^n - (n + 1)$. -/
theorem lehmerDist_one_revPerm (n : ℕ) :
    (1 : Perm (Fin n)).lehmerDist Fin.revPerm = 2 ^ n - (n + 1) := by
  rw [lehmerDist_one_left, lehmerFactorialNorm_revPerm]

/-- The diameter of $(\mathfrak{S}_n, d_{\mathrm{L}})$ equals $2^n - (n + 1)$. -/
theorem isGreatest_range_lehmerDist (n : ℕ) :
    IsGreatest (Set.range fun p : Perm (Fin n) × Perm (Fin n) ↦ p.1.lehmerDist p.2)
      (2 ^ n - (n + 1)) :=
  ⟨⟨(1, Fin.revPerm), lehmerDist_one_revPerm n⟩,
    by rintro _ ⟨⟨σ, τ⟩, rfl⟩; exact lehmerDist_le σ τ⟩

/-- Type synonym around `Equiv.Perm (Fin n)` equipping the symmetric group $\mathfrak{S}_n$ with
the real-valued Lehmer `MetricSpace` structure `d(σ, τ) = (σ.lehmerDist τ : ℝ)`. -/
@[expose] def PermLehmer (n : ℕ) : Type := Perm (Fin n)

namespace PermLehmer

/-- The identity permutation inhabits `PermLehmer n`. -/
instance instInhabited : Inhabited (PermLehmer n) := ⟨(1 : Perm (Fin n))⟩

/-- `PermLehmer n` is nontrivial whenever `Perm (Fin n)` is nontrivial ($n \ge 2$). -/
instance instNontrivial [Nontrivial (Perm (Fin n))] : Nontrivial (PermLehmer n) :=
  inferInstanceAs <| Nontrivial (Perm (Fin n))

/-- Equivalence wrapping `Perm (Fin n)` into `PermLehmer n`. -/
@[expose, match_pattern] def toPermLehmer : Perm (Fin n) ≃ PermLehmer n := Equiv.refl _

/-- Equivalence unwrapping `PermLehmer n` into `Perm (Fin n)`. -/
@[expose, match_pattern] def ofPermLehmer : PermLehmer n ≃ Perm (Fin n) := Equiv.refl _

/-- The inverse of `toPermLehmer` is `ofPermLehmer`. -/
@[simp, grind =] theorem toPermLehmer_symm_eq : (@toPermLehmer n).symm = ofPermLehmer := rfl

/-- The inverse of `ofPermLehmer` is `toPermLehmer`. -/
@[simp, grind =] theorem ofPermLehmer_symm_eq : (@ofPermLehmer n).symm = toPermLehmer := rfl

/-- Applying `toPermLehmer` after `ofPermLehmer` is the identity. -/
@[simp, grind =] theorem toPermLehmer_ofPermLehmer (σ : PermLehmer n) :
    toPermLehmer (ofPermLehmer σ) = σ := rfl

/-- Applying `ofPermLehmer` after `toPermLehmer` is the identity. -/
@[simp, grind =] theorem ofPermLehmer_toPermLehmer (σ : Perm (Fin n)) :
    ofPermLehmer (toPermLehmer σ) = σ := rfl

/-- Injectivity characterization for `toPermLehmer`. -/
theorem toPermLehmer_inj {σ τ : Perm (Fin n)} : toPermLehmer σ = toPermLehmer τ ↔ σ = τ := Iff.rfl

/-- Injectivity characterization for `ofPermLehmer`. -/
theorem ofPermLehmer_inj {σ τ : PermLehmer n} : ofPermLehmer σ = ofPermLehmer τ ↔ σ = τ := Iff.rfl

/-- Decidable equality on `PermLehmer n` inherited from `Perm (Fin n)`. -/
instance instDecidableEq : DecidableEq (PermLehmer n) :=
  fun σ τ ↦ decidable_of_iff (ofPermLehmer σ = ofPermLehmer τ) ofPermLehmer_inj

/-- Real-valued Lehmer distance on `PermLehmer n`. -/
instance instDist : Dist (PermLehmer n) where
  dist σ τ := ((ofPermLehmer σ).lehmerDist (ofPermLehmer τ) : ℝ)

/-- Unfolding identity for `dist` on `PermLehmer n`. -/
@[simp, grind =]
theorem dist_eq (σ τ : PermLehmer n) :
    dist σ τ = ((ofPermLehmer σ).lehmerDist (ofPermLehmer τ) : ℝ) :=
  rfl

/-- Pseudo-metric space structure on `PermLehmer n`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (PermLehmer n) where
  dist_self σ := by simp [dist_eq]
  dist_comm σ τ := by simp [dist_eq, lehmerDist_comm]
  dist_triangle σ τ ρ := by
    simp only [dist_eq]
    exact_mod_cast lehmerDist_triangle (ofPermLehmer σ) (ofPermLehmer τ) (ofPermLehmer ρ)

/-- Metric space structure on `PermLehmer n`. -/
instance instMetricSpace : MetricSpace (PermLehmer n) where
  eq_of_dist_eq_zero h := by
    simp only [dist_eq, Nat.cast_eq_zero, lehmerDist_eq_zero_iff] at h
    exact ofPermLehmer_inj.mp h

end PermLehmer

end LehmerMetric

section Witnesses

/-- Concrete `[Nontrivial]` verification of the Lehmer factorial norm on `Fin 4`:
identity has norm `0`, reversal `Fin.revPerm` attains maximum `2 ^ 4 - 5 = 11`, the three
adjacent transpositions `s 0, s 1, s 2` take strictly decreasing values `4 > 2 > 1`, and the
cyclic rotation `finRotate 4` has norm `7`. -/
theorem lehmerFactorialNorm_witness_four :
    (1 : Perm (Fin 4)).lehmerFactorialNorm = 0 ∧
      (Fin.revPerm : Perm (Fin 4)).lehmerFactorialNorm = 11 ∧
      (transposition (n := 4) 0).lehmerFactorialNorm = 4 ∧
      (transposition (n := 4) 1).lehmerFactorialNorm = 2 ∧
      (transposition (n := 4) 2).lehmerFactorialNorm = 1 ∧
      (finRotate 4).lehmerFactorialNorm = 7 := by
  have h1 : (1 : Perm (Fin 4)).lehmerFactorialNorm = 0 := lehmerFactorialNorm_one
  have hrev : (Fin.revPerm : Perm (Fin 4)).lehmerFactorialNorm = 11 := by
    rw [lehmerFactorialNorm_revPerm]; decide
  have ht0 : (transposition (n := 4) 0).lehmerFactorialNorm = 4 := by
    rw [lehmerFactorialNorm_transposition]; decide
  have ht1 : (transposition (n := 4) 1).lehmerFactorialNorm = 2 := by
    rw [lehmerFactorialNorm_transposition]; decide
  have ht2 : (transposition (n := 4) 2).lehmerFactorialNorm = 1 := by
    rw [lehmerFactorialNorm_transposition]; decide
  have hrot : (finRotate 4).lehmerFactorialNorm = 7 := by
    rw [lehmerFactorialNorm_def]
    have hc : ∀ i : Fin 4, (finRotate 4).lehmerCode i = if i.val < 3 then 1 else 0 := fun i ↦ by
      fin_cases i <;> decide
    simp [Fin.sum_univ_four, hc]
  exact ⟨h1, hrev, ht0, ht1, ht2, hrot⟩

end Witnesses

end Equiv.Perm

end
