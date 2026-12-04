module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Irregular-Distance Codes and Packing Bounds

This module develops binary irregular-distance codes specified by pairwise Hamming distance
requirement matrices, together with optimal block-length bounds:

1. **Distance requirement matrices and $D$-codes**: `Coding.IsDistReqMatrix`,
   `Coding.IsIrregularDistCode`, `Coding.minIrregularCodeLen` ($N(D)$), finite attainability for
   matrices with zero diagonal, and the constant-distance specialization
   `Coding.constDistReqMatrix` and `Coding.minConstDistCodeLen` ($N(M, d)$).
2. **Irregular Plotkin bound**: coordinatewise double-counting lower bounds on
   `Coding.minIrregularCodeLen D` with exact even/odd parity sharpenings
   (`Coding.plotkin_minIrregularCodeLen_mul`, `Coding.plotkin_minIrregularCodeLen_even`,
   `Coding.plotkin_minIrregularCodeLen_odd`).
3. **Irregular Gilbert–Varshamov bound**: truncated binary Hamming ball volume
   `Coding.truncHammingBallVolume` and greedy permutation-ordered construction
   `Coding.gilbertVarshamov_minIrregularCodeLen`.
4. **Chernoff random-coding bound**: denominator positivity
   `Coding.one_sub_two_mul_sqrt_log_div_pos` and the explicit upper bound
   `Coding.minConstDistCodeLen_le_chernoff` for $D \ge 10$ and $M \le D^2$.
5. **Witnesses**: exact Plotkin-sharp constant-distance witnesses
   `Coding.minConstDistCodeLen_four_two` and `Coding.minConstDistCodeLen_three_two`, a tight
   irregular Plotkin/Gilbert–Varshamov witness `Coding.minIrregularCodeLen_witness_three`, and
   the negative diagonal-nonzero witness `Coding.not_isIrregularDistCode_all_ones_fin_two`.

## Main declarations

* `Coding.IsDistReqMatrix`, `Coding.isDistReqMatrix_def`, `Coding.isDistReqMatrix_iff`,
  `Coding.IsIrregularDistCode`, `Coding.isIrregularDistCode_def`,
  `Coding.isIrregularDistCode_iff`, `Coding.minIrregularCodeLen`,
  `Coding.minIrregularCodeLen_def`, `Coding.exists_isIrregularDistCode_of_diag_eq_zero`,
  `Coding.minIrregularCodeLen_le_iff`, `Coding.le_minIrregularCodeLen_iff`,
  `Coding.exists_isIrregularDistCode_minIrregularCodeLen`.
* `Coding.constDistReqMatrix`, `Coding.constDistReqMatrix_def`,
  `Coding.isDistReqMatrix_constDistReqMatrix`, `Coding.minConstDistCodeLen`,
  `Coding.minConstDistCodeLen_def`.
* `Coding.plotkin_minIrregularCodeLen_mul`, `Coding.plotkin_minIrregularCodeLen_even`,
  `Coding.plotkin_minIrregularCodeLen_odd`.
* `Coding.truncHammingBallVolume`, `Coding.truncHammingBallVolume_def`,
  `Coding.gilbertVarshamov_minIrregularCodeLen`.
* `Coding.one_sub_two_mul_sqrt_log_div_pos`, `Coding.minConstDistCodeLen_le_chernoff`.
* `Coding.minConstDistCodeLen_four_two`, `Coding.minConstDistCodeLen_three_two`,
  `Coding.minIrregularCodeLen_witness_three`, `Coding.not_isDistReqMatrix_all_ones_fin_two`,
  `Coding.not_isIrregularDistCode_all_ones_fin_two`.
-/

public section

namespace Coding

open TauCeti

/-! ### Distance requirement matrices and irregular-distance codes -/

section IrregularCodeDefs

/-- A matrix `D : Matrix (Fin M) (Fin M) ℕ` is a distance requirement matrix if it has zero
diagonal and is symmetric. -/
def IsDistReqMatrix {M : ℕ} (D : Matrix (Fin M) (Fin M) ℕ) : Prop :=
  (∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i)

/-- Definitional expansion of `Coding.IsDistReqMatrix`. -/
theorem isDistReqMatrix_def {M : ℕ} (D : Matrix (Fin M) (Fin M) ℕ) :
    IsDistReqMatrix D = ((∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i)) := by rfl

/-- Equivalence characterization of `Coding.IsDistReqMatrix`. -/
@[simp, grind =]
theorem isDistReqMatrix_iff {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ} :
    IsDistReqMatrix D ↔ (∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i) := Iff.rfl

/-- Diagonal entries of a distance requirement matrix vanish. -/
theorem IsDistReqMatrix.diag {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hD : IsDistReqMatrix D) (i : Fin M) : D i i = 0 := hD.1 i

/-- Entries of a distance requirement matrix are symmetric. -/
theorem IsDistReqMatrix.symm {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hD : IsDistReqMatrix D) (i j : Fin M) : D i j = D j i := hD.2 i j

/-- The zero matrix is a distance requirement matrix. -/
theorem isDistReqMatrix_zero (M : ℕ) : IsDistReqMatrix (0 : Matrix (Fin M) (Fin M) ℕ) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- A family `p : Fin M → (Fin r → ZMod 2)` is a `D`-code (irregular-distance code of length `r`)
if `D i j ≤ hammingDist (p i) (p j)` for all `i, j : Fin M`. -/
def IsIrregularDistCode {M r : ℕ} (D : Matrix (Fin M) (Fin M) ℕ)
    (p : Fin M → (Fin r → ZMod 2)) : Prop :=
  ∀ i j, D i j ≤ hammingDist (p i) (p j)

/-- Definitional expansion of `Coding.IsIrregularDistCode`. -/
theorem isIrregularDistCode_def {M r : ℕ} (D : Matrix (Fin M) (Fin M) ℕ)
    (p : Fin M → (Fin r → ZMod 2)) :
    IsIrregularDistCode D p = (∀ i j, D i j ≤ hammingDist (p i) (p j)) := by rfl

/-- Equivalence characterization of `Coding.IsIrregularDistCode`. -/
@[simp, grind =]
theorem isIrregularDistCode_iff {M r : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    {p : Fin M → (Fin r → ZMod 2)} :
    IsIrregularDistCode D p ↔ ∀ i j, D i j ≤ hammingDist (p i) (p j) := Iff.rfl

/-- Any matrix admitting a `D`-code has zero diagonal. -/
theorem IsIrregularDistCode.diag_eq_zero {M r : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    {p : Fin M → (Fin r → ZMod 2)} (hp : IsIrregularDistCode D p) (i : Fin M) : D i i = 0 := by
  have hle := hp i i; rw [hammingDist_self] at hle; exact Nat.eq_zero_of_le_zero hle

/-- For a distance requirement matrix `D`, `IsIrregularDistCode D p` holds if and only if
`D i j ≤ hammingDist (p i) (p j)` for all `i < j`. -/
theorem IsDistReqMatrix.isIrregularDistCode_iff_lt {M r : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hD : IsDistReqMatrix D) {p : Fin M → (Fin r → ZMod 2)} :
    IsIrregularDistCode D p ↔ ∀ i j, i < j → D i j ≤ hammingDist (p i) (p j) := by
  refine ⟨fun hp i j _ ↦ hp i j, fun h i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact h i j hij
  · simp [hD.diag i]
  · rw [hD.symm i j, hammingDist_comm]; exact h j i hji

/-- The minimum block length `N(D)` of a binary `D`-code (defaulting to `0` when no `D`-code
exists). -/
noncomputable def minIrregularCodeLen {M : ℕ} (D : Matrix (Fin M) (Fin M) ℕ) : ℕ :=
  sInf {r : ℕ | ∃ p : Fin M → (Fin r → ZMod 2), IsIrregularDistCode D p}

/-- Definitional expansion of `Coding.minIrregularCodeLen`. -/
theorem minIrregularCodeLen_def {M : ℕ} (D : Matrix (Fin M) (Fin M) ℕ) :
    minIrregularCodeLen D =
      sInf {r : ℕ | ∃ p : Fin M → (Fin r → ZMod 2), IsIrregularDistCode D p} := by rfl

/-- Any `D`-code of length `r` upper-bounds `minIrregularCodeLen D ≤ r`. -/
theorem minIrregularCodeLen_le {M r : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    {p : Fin M → (Fin r → ZMod 2)} (hp : IsIrregularDistCode D p) :
    minIrregularCodeLen D ≤ r := by rw [minIrregularCodeLen_def]; exact Nat.sInf_le ⟨p, hp⟩

/-- Every matrix `D : Matrix (Fin M) (Fin M) ℕ` with zero diagonal admits a binary `D`-code of
some finite length. -/
theorem exists_isIrregularDistCode_of_diag_eq_zero {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hdiag : ∀ i, D i i = 0) :
    ∃ r : ℕ, ∃ p : Fin M → (Fin r → ZMod 2), IsIrregularDistCode D p := by
  let m : ℕ := Finset.univ.sup fun ij : Fin M × Fin M ↦ D ij.1 ij.2
  let r : ℕ := M * m
  let p : Fin M → (Fin r → ZMod 2) := fun i k ↦ if k.1 / m = i.1 then 1 else 0
  refine ⟨r, p, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simp [hdiag i]
  have hm_ge : D i j ≤ m := Finset.le_sup (f := fun ij : Fin M × Fin M ↦ D ij.1 ij.2)
    (Finset.mem_univ (i, j))
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [hm0] at hm_ge
    simp [hm_ge]
  have hblock : m ≤ hammingDist (p i) (p j) := by
    let f : Fin m → Fin r := fun b ↦ ⟨i.1 * m + b.1, by
      calc
        i.1 * m + b.1 < i.1 * m + m := Nat.add_lt_add_left b.isLt (i.1 * m)
        _ = (i.1 + 1) * m := by ring
        _ ≤ M * m := Nat.mul_le_mul_right m i.isLt⟩
    have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin m)) := by
      intro b₁ _ b₂ _ heq
      ext; have := congrArg Fin.val heq; dsimp [f] at this; omega
    have hf_mem : ∀ b ∈ (Finset.univ : Finset (Fin m)),
        f b ∈ (Finset.univ : Finset (Fin r)).filter fun k ↦ p i k ≠ p j k := by
      intro b _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hdiv : (f b).1 / m = i.1 := by
        dsimp [f]
        rw [Nat.add_comm (i.1 * m) b.1, Nat.add_mul_div_right _ _ hm_pos,
          Nat.div_eq_of_lt b.isLt, zero_add]
      have hne_val : i.1 ≠ j.1 := fun hval ↦ hij (Fin.ext hval)
      simp [p, hdiv, hne_val]
    simpa [hammingDist, Fintype.card_fin] using Finset.card_le_card_of_injOn f hf_mem hf_inj
  exact hm_ge.trans hblock

/-- Whenever `D` has zero diagonal, `minIrregularCodeLen D` is attained by a binary `D`-code. -/
theorem exists_isIrregularDistCode_minIrregularCodeLen {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hdiag : ∀ i, D i i = 0) :
    ∃ p : Fin M → (Fin (minIrregularCodeLen D) → ZMod 2), IsIrregularDistCode D p := by
  obtain ⟨r, p, hp⟩ := exists_isIrregularDistCode_of_diag_eq_zero hdiag
  rw [minIrregularCodeLen_def]
  exact Nat.sInf_mem (s := {r : ℕ | ∃ p : Fin M → (Fin r → ZMod 2), IsIrregularDistCode D p})
    ⟨r, p, hp⟩

private lemma isIrregularDistCode_pad {M r r' : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hrr' : r ≤ r') {p : Fin M → (Fin r → ZMod 2)} (hp : IsIrregularDistCode D p) :
    IsIrregularDistCode D
      (fun i (k : Fin r') ↦ if hk : k.1 < r then p i ⟨k.1, hk⟩ else 0) := by
  let q : Fin M → (Fin r' → ZMod 2) := fun i k ↦ if hk : k.1 < r then p i ⟨k.1, hk⟩ else 0
  intro i j
  have hdist : hammingDist (p i) (p j) = hammingDist (q i) (q j) := by
    rw [hammingDist, hammingDist]
    refine Finset.card_nbij (fun k : Fin r ↦ (⟨k.1, k.2.trans_le hrr'⟩ : Fin r')) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simpa [q, k.isLt] using hk
    · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      by_cases hkr : k.1 < r
      · refine ⟨⟨k.1, hkr⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          Fin.ext rfl⟩
        simpa [q, hkr] using hk
      · exfalso; dsimp [q] at hk
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hkr,
          dite_eq_right_iff.mpr fun h ↦ absurd h hkr] at hk
        exact hk rfl
  rw [← hdist]; exact hp i j

/-- For a matrix `D` with zero diagonal, `minIrregularCodeLen D ≤ r` if and only if there exists
a `D`-code of length `r`. -/
theorem minIrregularCodeLen_le_iff {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hdiag : ∀ i, D i i = 0) {r : ℕ} :
    minIrregularCodeLen D ≤ r ↔ ∃ p : Fin M → (Fin r → ZMod 2), IsIrregularDistCode D p := by
  refine ⟨fun hle ↦ ?_, fun ⟨p, hp⟩ ↦ minIrregularCodeLen_le hp⟩
  obtain ⟨p₀, hp₀⟩ := exists_isIrregularDistCode_minIrregularCodeLen hdiag
  exact ⟨_, isIrregularDistCode_pad hle hp₀⟩

/-- For a matrix `D` with zero diagonal, `r ≤ minIrregularCodeLen D` if and only if every
`D`-code has length at least `r`. -/
theorem le_minIrregularCodeLen_iff {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hdiag : ∀ i, D i i = 0) {r : ℕ} :
    r ≤ minIrregularCodeLen D ↔
      ∀ (r' : ℕ) (p : Fin M → (Fin r' → ZMod 2)), IsIrregularDistCode D p → r ≤ r' := by
  refine ⟨fun hle _ _ hp ↦ hle.trans (minIrregularCodeLen_le hp), fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_isIrregularDistCode_minIrregularCodeLen hdiag
  exact h _ p hp

/-- For `M ≤ 1` and zero diagonal, `minIrregularCodeLen D = 0`. -/
theorem minIrregularCodeLen_eq_zero_of_le_one {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hM : M ≤ 1) (hdiag : ∀ i, D i i = 0) :
    minIrregularCodeLen D = 0 := by
  refine Nat.eq_zero_of_le_zero ((minIrregularCodeLen_le_iff hdiag).mpr ?_)
  refine ⟨fun _ _ ↦ 0, fun i j ↦ ?_⟩
  have hij : i = j := Fin.ext (by omega); subst hij; simp [hdiag i]

/-- Constant-distance requirement matrix with `0` on the diagonal and `d` off the diagonal. -/
def constDistReqMatrix (M d : ℕ) : Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else d

/-- Definitional expansion of `Coding.constDistReqMatrix`. -/
theorem constDistReqMatrix_def (M d : ℕ) :
    constDistReqMatrix M d = Matrix.of fun i j ↦ if i = j then 0 else d := by rfl

/-- Entrywise evaluation of `Coding.constDistReqMatrix`. -/
@[simp, grind =]
theorem constDistReqMatrix_apply (M d : ℕ) (i j : Fin M) :
    constDistReqMatrix M d i j = if i = j then 0 else d := by rfl

/-- Every constant-distance matrix `constDistReqMatrix M d` is a distance requirement matrix. -/
theorem isDistReqMatrix_constDistReqMatrix (M d : ℕ) :
    IsDistReqMatrix (constDistReqMatrix M d) :=
  ⟨fun i ↦ by simp, fun i j ↦ by by_cases hij : i = j <;> simp [hij, eq_comm]⟩

/-- A code satisfies `IsIrregularDistCode (constDistReqMatrix M d) p` if and only if distinct
indices have pairwise Hamming distance at least `d`. -/
theorem isIrregularDistCode_constDistReqMatrix_iff {M r d : ℕ}
    {p : Fin M → (Fin r → ZMod 2)} :
    IsIrregularDistCode (constDistReqMatrix M d) p ↔
      ∀ i j, i ≠ j → d ≤ hammingDist (p i) (p j) := by
  refine ⟨fun hp i j hij ↦ by simpa [hij] using hp i j, fun h i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · simpa [hij] using h i j hij

/-- Minimum block length `N(M, d)` of a binary `M`-word code with pairwise minimum distance at
least `d`. -/
noncomputable def minConstDistCodeLen (M d : ℕ) : ℕ :=
  minIrregularCodeLen (constDistReqMatrix M d)

/-- Definitional expansion of `Coding.minConstDistCodeLen`. -/
theorem minConstDistCodeLen_def (M d : ℕ) :
    minConstDistCodeLen M d = minIrregularCodeLen (constDistReqMatrix M d) := by rfl

/-- For `d = 0`, `minConstDistCodeLen M 0 = 0`. -/
@[simp]
theorem minConstDistCodeLen_zero_right (M : ℕ) : minConstDistCodeLen M 0 = 0 :=
  Nat.eq_zero_of_le_zero (minIrregularCodeLen_le (p := fun (_ : Fin M) (_ : Fin 0) ↦ 0)
    fun _ _ ↦ by simp)

/-- For `M ≤ 1`, `minConstDistCodeLen M d = 0`. -/
theorem minConstDistCodeLen_eq_zero_of_le_one {M : ℕ} (hM : M ≤ 1) (d : ℕ) :
    minConstDistCodeLen M d = 0 :=
  minIrregularCodeLen_eq_zero_of_le_one hM (isDistReqMatrix_constDistReqMatrix M d).diag

end IrregularCodeDefs

/-! ### Irregular Plotkin bound -/

section IrregularPlotkin

private lemma sum_ite_ne_eq_two_mul_count {M r : ℕ} (p : Fin M → (Fin r → ZMod 2)) (h : Fin r) :
    (∑ i : Fin M, ∑ j : Fin M, if p i h ≠ p j h then (1 : ℕ) else 0) =
      2 * (Finset.univ.filter fun i : Fin M ↦ p i h = 1).card *
        (M - (Finset.univ.filter fun i : Fin M ↦ p i h = 1).card) := by
  let A : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ p i h = 1
  have hzmod : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
  have hAc : Aᶜ = Finset.univ.filter fun i : Fin M ↦ p i h = 0 := by
    ext i; simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hzmod (p i h) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hAc_card : Aᶜ.card = M - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hrow : ∀ i : Fin M,
      (∑ j : Fin M, if p i h ≠ p j h then (1 : ℕ) else 0) =
        if i ∈ A then Aᶜ.card else A.card := fun i ↦ by
    rw [← Finset.card_filter]
    by_cases hi : i ∈ A
    · have hi1 : p i h = 1 := (Finset.mem_filter.mp hi).2
      have hfilt : (Finset.univ.filter fun j : Fin M ↦ p i h ≠ p j h) = Aᶜ := by
        ext j; rw [hAc, Finset.mem_filter, Finset.mem_filter]
        rcases hzmod (p j h) with hj0 | hj1
        · simp [hi1, hj0]
        · simp [hi1, hj1]
      simp [hi, hfilt]
    · have hi0 : p i h = 0 := (hzmod (p i h)).resolve_right (by simpa [A] using hi)
      have hfilt : (Finset.univ.filter fun j : Fin M ↦ p i h ≠ p j h) = A := by
        ext j; rw [Finset.mem_filter, Finset.mem_filter]
        rcases hzmod (p j h) with hj0 | hj1
        · simp [hi0, hj0]
        · simp [hi0, hj1]
      simp [hi, hfilt]
  calc
    (∑ i : Fin M, ∑ j : Fin M, if p i h ≠ p j h then (1 : ℕ) else 0)
      = ∑ i : Fin M, (if i ∈ A then Aᶜ.card else A.card) := Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = ∑ i ∈ A, (if i ∈ A then Aᶜ.card else A.card) +
          ∑ i ∈ Aᶜ, (if i ∈ A then Aᶜ.card else A.card) := (Finset.sum_add_sum_compl A _).symm
    _ = ∑ _i ∈ A, Aᶜ.card + ∑ _i ∈ Aᶜ, A.card := by
          congr 1
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          · exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
    _ = 2 * A.card * (M - A.card) := by simp only [Finset.sum_const, smul_eq_mul, hAc_card]; ring

private lemma four_mul_mul_sub_le {a M : ℕ} (hM : 1 ≤ M) (ha : a ≤ M) :
    4 * a * (M - a) ≤ if Even M then M ^ 2 else M ^ 2 - 1 := by
  have haZ : (a : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr ha
  split_ifs with hMeven
  · have hZ : ((4 * a * (M - a) : ℕ) : ℤ) ≤ ((M ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [sq_nonneg ((M : ℤ) - 2 * a)]
    exact Int.ofNat_le.mp hZ
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hMeven
    have hdiff_ne : (M : ℤ) - 2 * (a : ℤ) ≠ 0 := fun h0 ↦ by omega
    have hsq_pos : (1 : ℤ) ≤ ((M : ℤ) - 2 * (a : ℤ)) ^ 2 := by
      rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt <;> nlinarith
    have hM2_pos : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM
    have hZ : ((4 * a * (M - a) : ℕ) : ℤ) ≤ ((M ^ 2 - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hM2_pos, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
      nlinarith
    exact Int.ofNat_le.mp hZ

private lemma two_mul_sum_lt_le_sum_hammingDist {M r : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    {p : Fin M → (Fin r → ZMod 2)} (hp : IsIrregularDistCode D p) :
    2 * ∑ i : Fin M, ∑ j : Fin M, (if i < j then D i j else 0) ≤
      ∑ i : Fin M, ∑ j : Fin M, hammingDist (p i) (p j) := by
  have h1 :
      ∑ i : Fin M, ∑ j : Fin M, (if i < j then D i j else 0) ≤
        ∑ i : Fin M, ∑ j : Fin M, (if i < j then hammingDist (p i) (p j) else 0) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      split_ifs
      · exact hp i j
      · exact le_rfl
  have hswap :
      ∑ i : Fin M, ∑ j : Fin M, (if i < j then hammingDist (p i) (p j) else 0) =
        ∑ i : Fin M, ∑ j : Fin M, (if j < i then hammingDist (p i) (p j) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hammingDist_comm]
  have h2 :
      2 * ∑ i : Fin M, ∑ j : Fin M, (if i < j then hammingDist (p i) (p j) else 0) =
        ∑ i : Fin M, ∑ j : Fin M, hammingDist (p i) (p j) := by
    rw [two_mul]; conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp
    · simp [hji, hji.not_gt]
  exact (Nat.mul_le_mul_left 2 h1).trans_eq h2

/-- **Division-free irregular Plotkin bound**: for `1 ≤ M` and any matrix `D` with zero diagonal,
`4 * ∑_{i < j} D i j ≤ (if Even M then M ^ 2 else M ^ 2 - 1) * minIrregularCodeLen D`. -/
theorem plotkin_minIrregularCodeLen_mul {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hM : 1 ≤ M) (hdiag : ∀ i, D i i = 0) :
    4 * ∑ i : Fin M, ∑ j : Fin M, (if i < j then D i j else 0) ≤
      (if Even M then M ^ 2 else M ^ 2 - 1) * minIrregularCodeLen D := by
  obtain ⟨p, hp⟩ := exists_isIrregularDistCode_minIrregularCodeLen hdiag
  let r := minIrregularCodeLen D
  have hsum_dist :
      ∑ i : Fin M, ∑ j : Fin M, hammingDist (p i) (p j) =
        ∑ h : Fin r, ∑ i : Fin M, ∑ j : Fin M, if p i h ≠ p j h then (1 : ℕ) else 0 := by
    simp_rw [hammingDist, Finset.card_filter]
    calc
      ∑ i : Fin M, ∑ j : Fin M, ∑ h : Fin r, (if p i h ≠ p j h then 1 else 0)
        = ∑ i : Fin M, ∑ h : Fin r, ∑ j : Fin M, (if p i h ≠ p j h then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ h : Fin r, ∑ i : Fin M, ∑ j : Fin M, (if p i h ≠ p j h then 1 else 0) :=
            Finset.sum_comm
  have hbound :
      2 * ∑ i : Fin M, ∑ j : Fin M, hammingDist (p i) (p j) ≤
        r * (if Even M then M ^ 2 else M ^ 2 - 1) := by
    rw [hsum_dist, Finset.mul_sum]
    calc
      ∑ h : Fin r, 2 * ∑ i : Fin M, ∑ j : Fin M, (if p i h ≠ p j h then 1 else 0)
        = ∑ h : Fin r, 4 * (Finset.univ.filter fun i : Fin M ↦ p i h = 1).card *
            (M - (Finset.univ.filter fun i : Fin M ↦ p i h = 1).card) :=
            Finset.sum_congr rfl fun h _ ↦ by rw [sum_ite_ne_eq_two_mul_count p h]; ring
      _ ≤ ∑ _h : Fin r, (if Even M then M ^ 2 else M ^ 2 - 1) :=
            Finset.sum_le_sum fun h _ ↦ four_mul_mul_sub_le hM <| by
              simpa [Fintype.card_fin] using
                Finset.card_filter_le (Finset.univ : Finset (Fin M)) fun i ↦ p i h = 1
      _ = r * (if Even M then M ^ 2 else M ^ 2 - 1) := by simp
  calc
    4 * ∑ i : Fin M, ∑ j : Fin M, (if i < j then D i j else 0)
      = 2 * (2 * ∑ i : Fin M, ∑ j : Fin M, (if i < j then D i j else 0)) := by ring
    _ ≤ 2 * ∑ i : Fin M, ∑ j : Fin M, hammingDist (p i) (p j) :=
          Nat.mul_le_mul_left 2 (two_mul_sum_lt_le_sum_hammingDist hp)
    _ ≤ r * (if Even M then M ^ 2 else M ^ 2 - 1) := hbound
    _ = (if Even M then M ^ 2 else M ^ 2 - 1) * r := mul_comm _ _

/-- **Irregular Plotkin bound (even `M`)**: for `1 ≤ M` with `Even M` and any matrix `D` with zero
diagonal, `(4 / M ^ 2) * ∑_{i < j} D i j ≤ minIrregularCodeLen D`. -/
theorem plotkin_minIrregularCodeLen_even {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hM : 1 ≤ M) (hMeven : Even M) (hdiag : ∀ i, D i i = 0) :
    (4 / (M : ℝ) ^ 2) * ∑ i : Fin M, ∑ j : Fin M, (if i < j then (D i j : ℝ) else 0) ≤
      (minIrregularCodeLen D : ℝ) := by
  have hmul := plotkin_minIrregularCodeLen_mul hM hdiag
  simp only [hMeven, ↓reduceIte] at hmul
  have hmulR :
      (4 : ℝ) * ∑ i : Fin M, ∑ j : Fin M, (if i < j then (D i j : ℝ) else 0) ≤
        (M : ℝ) ^ 2 * (minIrregularCodeLen D : ℝ) := by
    have hcast : ((4 * ∑ i : Fin M, ∑ j : Fin M, (if i < j then D i j else 0) : ℕ) : ℝ) ≤
        ((M ^ 2 * minIrregularCodeLen D : ℕ) : ℝ) := by exact_mod_cast hmul
    simpa [apply_ite (Nat.cast (R := ℝ))] using hcast
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) ^ 2)]
  linarith

/-- **Irregular Plotkin bound (odd `M ≥ 2`)**: for `2 ≤ M` with `Odd M` and any matrix `D` with
zero diagonal, `(4 / (M ^ 2 - 1)) * ∑_{i < j} D i j ≤ minIrregularCodeLen D`. -/
theorem plotkin_minIrregularCodeLen_odd {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hM : 2 ≤ M) (hModd : Odd M) (hdiag : ∀ i, D i i = 0) :
    (4 / ((M : ℝ) ^ 2 - 1)) * ∑ i : Fin M, ∑ j : Fin M, (if i < j then (D i j : ℝ) else 0) ≤
      (minIrregularCodeLen D : ℝ) := by
  have hmul := plotkin_minIrregularCodeLen_mul (by omega : 1 ≤ M) hdiag
  simp only [Nat.not_even_iff_odd.mpr hModd, ↓reduceIte] at hmul
  have hM2_ge : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega)
  have hmulR :
      (4 : ℝ) * ∑ i : Fin M, ∑ j : Fin M, (if i < j then (D i j : ℝ) else 0) ≤
        ((M : ℝ) ^ 2 - 1) * (minIrregularCodeLen D : ℝ) := by
    have hcast : ((4 * ∑ i : Fin M, ∑ j : Fin M, (if i < j then D i j else 0) : ℕ) : ℝ) ≤
        (((M ^ 2 - 1) * minIrregularCodeLen D : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast [Nat.cast_sub hM2_ge] at hcast
    simpa [apply_ite (Nat.cast (R := ℝ))] using hcast
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [div_mul_eq_mul_div, div_le_iff₀ (by nlinarith : (0 : ℝ) < (M : ℝ) ^ 2 - 1)]
  linarith

end IrregularPlotkin

/-! ### Truncated ball volume and irregular Gilbert–Varshamov bound -/

section IrregularGilbertVarshamov

/-- Truncated binary Hamming ball volume: `0` when `d = 0`, and `hammingBallVolume 2 r (d - 1)`
when `d ≥ 1` (avoiding `ℕ` subtraction underflow `0 - 1 = 0`). -/
def truncHammingBallVolume (r d : ℕ) : ℕ :=
  if d = 0 then 0 else hammingBallVolume 2 r (d - 1)

/-- Definitional expansion of `Coding.truncHammingBallVolume`. -/
theorem truncHammingBallVolume_def (r d : ℕ) :
    truncHammingBallVolume r d = if d = 0 then 0 else hammingBallVolume 2 r (d - 1) := by
  rfl

/-- At `d = 0`, the truncated binary Hamming ball volume is `0`. -/
@[simp, grind =]
theorem truncHammingBallVolume_zero_right (r : ℕ) :
    truncHammingBallVolume r 0 = 0 := by
  simp [truncHammingBallVolume_def]

/-- For `d + 1`, `truncHammingBallVolume r (d + 1) = hammingBallVolume 2 r d`. -/
@[simp, grind =]
theorem truncHammingBallVolume_succ (r d : ℕ) :
    truncHammingBallVolume r (d + 1) = hammingBallVolume 2 r d := by
  simp [truncHammingBallVolume_def]

private lemma exists_greedy_prefix_code {M r : ℕ} {D' : Matrix (Fin M) (Fin M) ℕ}
    (hD' : IsDistReqMatrix D')
    (hr : ∀ j : Fin M,
      ∑ i : Fin M, (if i < j then truncHammingBallVolume r (D' i j) else 0) < 2 ^ r) :
    ∀ k (hk : k ≤ M), ∃ q : Fin k → (Fin r → ZMod 2),
      ∀ (i j : Fin k), D' ⟨i.1, i.2.trans_le hk⟩ ⟨j.1, j.2.trans_le hk⟩ ≤
        hammingDist (q i) (q j) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨q₀, hq₀⟩ := ih (Nat.le_of_succ_le hk)
    let j₀ : Fin M := ⟨k, hk⟩
    let badBall : Fin k → Finset (Fin r → ZMod 2) := fun i ↦
      if D' ⟨i.1, by omega⟩ j₀ = 0 then ∅
      else hammingBall (q₀ i) (D' ⟨i.1, by omega⟩ j₀ - 1)
    let bad : Finset (Fin r → ZMod 2) := Finset.univ.biUnion badBall
    have hbad_card_i : ∀ i : Fin k,
        (badBall i).card = truncHammingBallVolume r (D' ⟨i.1, by omega⟩ j₀) := fun i ↦ by
      dsimp [badBall]
      split_ifs with h0
      · simp [h0]
      · rw [card_hammingBall, ZMod.card, Fintype.card_fin, truncHammingBallVolume_def]
        simp [h0]
    have hsum_eq :
        ∑ i : Fin k, truncHammingBallVolume r (D' ⟨i.1, by omega⟩ j₀) =
          ∑ i : Fin M, if i < j₀ then truncHammingBallVolume r (D' i j₀) else 0 := by
      have hsplit :
          (∑ i : Fin M, if i < j₀ then truncHammingBallVolume r (D' i j₀) else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 < k),
              truncHammingBallVolume r (D' i j₀) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [show i < j₀ ↔ i.1 < k from Iff.rfl]
      rw [hsplit]
      refine Finset.sum_nbij (fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
      · intro i _; simp [i.isLt]
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro i _; rfl
    have hbad_lt : bad.card < (Finset.univ : Finset (Fin r → ZMod 2)).card := by
      calc
        bad.card ≤ ∑ i : Fin k, (badBall i).card := Finset.card_biUnion_le
        _ = ∑ i : Fin k, truncHammingBallVolume r (D' ⟨i.1, by omega⟩ j₀) :=
              Finset.sum_congr rfl fun i _ ↦ hbad_card_i i
        _ = ∑ i : Fin M, if i < j₀ then truncHammingBallVolume r (D' i j₀) else 0 := hsum_eq
        _ < 2 ^ r := hr j₀
        _ = (Finset.univ : Finset (Fin r → ZMod 2)).card := by
              simp [Fintype.card_pi, ZMod.card, Fintype.card_fin]
    obtain ⟨y, -, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hy_good : ∀ i : Fin k, D' ⟨i.1, by omega⟩ j₀ ≤ hammingDist (q₀ i) y := by
      intro i
      by_cases h0 : D' ⟨i.1, by omega⟩ j₀ = 0
      · simp [h0]
      have hy_not_ball : y ∉ hammingBall (q₀ i) (D' ⟨i.1, by omega⟩ j₀ - 1) := fun hymem ↦
        hy_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simpa [badBall, h0] using hymem⟩)
      rw [mem_hammingBall] at hy_not_ball; omega
    refine ⟨Fin.snoc (α := fun _ ↦ Fin r → ZMod 2) q₀ y, fun a b ↦ ?_⟩
    refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
    · simp only [Fin.snoc_last, hammingDist_self]
      have h0 : D' ⟨k, hk⟩ ⟨k, hk⟩ = 0 := hD'.diag j₀
      simp [h0]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
      rw [hD'.symm j₀ ⟨b₀.1, by omega⟩, hammingDist_comm]; exact hy_good b₀
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      exact hy_good a₀
    · simp only [Fin.snoc_castSucc]; exact hq₀ a₀ b₀

/-- **Irregular Gilbert–Varshamov bound**: for any distance requirement matrix `D`, any
ordering permutation `π : Equiv.Perm (Fin M)`, and any length `r : ℕ`, if every greedy step
`j : Fin M` satisfies `∑_{i < j} truncHammingBallVolume r (D (π i) (π j)) < 2 ^ r`, then
`minIrregularCodeLen D ≤ r`. -/
theorem gilbertVarshamov_minIrregularCodeLen {M : ℕ} {D : Matrix (Fin M) (Fin M) ℕ}
    (hD : IsDistReqMatrix D) (π : Equiv.Perm (Fin M)) (r : ℕ)
    (hr : ∀ j : Fin M,
      ∑ i : Fin M, (if i < j then truncHammingBallVolume r (D (π i) (π j)) else 0) < 2 ^ r) :
    minIrregularCodeLen D ≤ r := by
  let D' : Matrix (Fin M) (Fin M) ℕ := Matrix.of fun i j ↦ D (π i) (π j)
  have hD' : IsDistReqMatrix D' := ⟨fun i ↦ hD.diag (π i), fun i j ↦ hD.symm (π i) (π j)⟩
  obtain ⟨q, hq⟩ := exists_greedy_prefix_code hD' hr M le_rfl
  refine minIrregularCodeLen_le (p := fun i ↦ q (π.symm i)) fun i j ↦ ?_
  simpa [D'] using hq (π.symm i) (π.symm j)

end IrregularGilbertVarshamov

/-! ### Chernoff random-coding upper bound -/

section ChernoffBound

private lemma pow_four_lt_exp_of_ten_le {D : ℕ} (hD : 10 ≤ D) : (D : ℝ) ^ 4 < Real.exp D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  induction k with
  | zero =>
    have hexp1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp10 : (2.71 : ℝ) ^ 10 < Real.exp 10 := by
      have h := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide : 10 ≠ 0)
      rw [← Real.exp_nat_mul] at h; simpa using h
    exact (by norm_num : ((10 : ℕ) : ℝ) ^ 4 < (2.71 : ℝ) ^ 10).trans (by simpa using hexp10)
  | succ k ih =>
    have h10k : (10 : ℝ) ≤ (10 + k : ℕ) := by exact_mod_cast Nat.le_add_right 10 k
    have hpos : (0 : ℝ) < (10 + k : ℕ) := by linarith
    have hratio : (((10 + k + 1 : ℕ) : ℝ) / (10 + k : ℕ)) ^ 4 < Real.exp 1 := by
      have hdiv : ((10 + k + 1 : ℕ) : ℝ) / (10 + k : ℕ) ≤ 11 / 10 := by
        rw [div_le_div_iff₀ hpos (by norm_num)]; push_cast; linarith
      exact (pow_le_pow_left₀ (by positivity) hdiv 4).trans_lt
        ((by norm_num : (11 / 10 : ℝ) ^ 4 < 2).trans Real.exp_one_gt_two)
    have hstep : (((10 + (k + 1) : ℕ) : ℝ) ^ 4) =
        ((10 + k : ℕ) : ℝ) ^ 4 * (((10 + k + 1 : ℕ) : ℝ) / (10 + k : ℕ)) ^ 4 := by
      rw [← mul_pow]; congr 1
      rw [show ((10 + (k + 1) : ℕ) : ℝ) = ((10 + k + 1 : ℕ) : ℝ) by push_cast; ring]
      field_simp [hpos.ne']
    have hexp_split : Real.exp ((10 + (k + 1) : ℕ) : ℝ) =
        Real.exp ((10 + k : ℕ) : ℝ) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hstep, hexp_split]
    exact mul_lt_mul' (ih (Nat.le_add_right 10 k)).le hratio (by positivity) (Real.exp_pos _)

/-- For every `D ≥ 10`, the Chernoff denominator `1 - 2 * √((log D) / D)` is strictly positive. -/
theorem one_sub_two_mul_sqrt_log_div_pos {D : ℕ} (hD : 10 ≤ D) :
    0 < 1 - 2 * Real.sqrt (Real.log D / D) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlog : 4 * Real.log D < D := by
    have h1 := Real.log_lt_log (by positivity) (pow_four_lt_exp_of_ten_le hD)
    rwa [Real.log_pow, Real.log_exp] at h1
  have hdiv : Real.log D / D < 1 / 4 := by rw [div_lt_div_iff₀ hDpos (by norm_num)]; linarith
  have hsqrt : Real.sqrt (Real.log D / D) < 1 / 2 :=
    (Real.sqrt_lt_sqrt (by positivity) hdiv).trans_eq
      (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  linarith

private lemma two_lt_log_of_ten_le {D : ℕ} (hD : 10 ≤ D) : 2 < Real.log D := by
  have hexp2 : Real.exp 2 < (10 : ℝ) := by
    have hsq := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2 |>.trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast hD))

private lemma kl_binary_lower_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 ≤ (1 + δ) * Real.log (1 + δ) + (1 - δ) * Real.log (1 - δ) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  let f : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
  have h1p : ∀ t ∈ Set.Icc 0 δ, 1 + t ∈ ({0}ᶜ : Set ℝ) := fun t ht ↦
    Set.mem_compl_singleton_iff.mpr (by have ht' := Set.mem_Icc.mp ht; linarith [ht'.1])
  have h1m : ∀ t ∈ Set.Icc 0 δ, 1 - t ∈ ({0}ᶜ : Set ℝ) := fun t ht ↦
    Set.mem_compl_singleton_iff.mpr (by have ht' := Set.mem_Icc.mp ht; linarith [ht'.2, hδ1])
  have hg_cont : ContinuousOn g (Set.Icc 0 δ) :=
    ((Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) h1p).sub
      (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) h1m)).sub
      (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2, hδ1]
    have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log ht1
    have hd2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log ht2
    have hd3 : HasDerivAt (fun x ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]; field_simp [ht1, ht2]; ring
  have hg_mono : MonotoneOn g (Set.Icc 0 δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) hg_cont
      (by rw [interior_Icc]
          exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg_deriv t ht).deriv]
        exact div_nonneg (by positivity) (by nlinarith [ht.1, ht.2, hδ1])
  have hg_nonneg : ∀ t ∈ Set.Icc 0 δ, 0 ≤ g t := fun t ht ↦
    (by simp [g] : g 0 = 0) ▸ hg_mono ⟨le_rfl, hδ0⟩ ht ht.1
  have hf_cont : ContinuousOn f (Set.Icc 0 δ) :=
    (((continuousOn_const.add continuousOn_id).mul
      (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) h1p)).add
      ((continuousOn_const.sub continuousOn_id).mul
      (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) h1m))).sub
      (continuousOn_id.pow 2)
  have hf_deriv : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt f (g t) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ht2 : 1 - t ≠ 0 := by linarith [ht.2, hδ1]
    have ha1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hb1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by simpa using ha1.log ht1
    have hd1 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x)) (Real.log (1 + t) + 1) t := by
      refine (ha1.mul hb1).congr_deriv ?_; field_simp [ht1]
    have ha2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hb2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa using ha2.log ht2
    have hd2 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x)) (-Real.log (1 - t) - 1) t := by
      refine (ha2.mul hb2).congr_deriv ?_; field_simp [ht2]; ring
    have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_; dsimp [g]; ring
  have hf_mono : MonotoneOn f (Set.Icc 0 δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) hf_cont
      (by rw [interior_Icc]
          exact fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hf_deriv t ht).deriv]
        exact hg_nonneg t (Set.Ioo_subset_Icc_self ht)
  have hle := hf_mono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  rw [(by simp [f] : f 0 = 0)] at hle; dsimp [f] at hle; linarith

private lemma sum_choose_lt_div_pow_two_le_exp {r D : ℕ} (hD : 2 ≤ D) (hr : 2 * (D - 1) < r) :
    (∑ k ∈ Finset.range D, (r.choose k : ℝ)) / (2 : ℝ) ^ r ≤
      Real.exp (-(r : ℝ) * (1 - 2 * ((D : ℝ) - 1) / (r : ℝ)) ^ 2 / 2) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h2Dm1_lt : 2 * ((D : ℝ) - 1) < (r : ℝ) := by
    have h : ((2 * (D - 1) : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hr
    push_cast [Nat.cast_sub (by omega : 1 ≤ D)] at h; exact h
  set δ : ℝ := 1 - 2 * ((D : ℝ) - 1) / (r : ℝ)
  have hδ0 : 0 < δ := by dsimp [δ]; rw [sub_pos, div_lt_one hr_pos]; exact h2Dm1_lt
  have hδ1 : δ < 1 := by
    have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ D by exact_mod_cast hD]
    have : 0 < 2 * ((D : ℝ) - 1) / (r : ℝ) := div_pos (by positivity) hr_pos
    dsimp [δ]; linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have h1mδ : 0 < 1 - δ := by linarith
  set x : ℝ := (1 - δ) / (1 + δ)
  have hx0 : 0 < x := div_pos h1mδ h1pδ
  have hx1 : x ≤ 1 := (div_le_one h1pδ).mpr (by linarith)
  have hsum_le : (∑ k ∈ Finset.range D, (r.choose k : ℝ)) * x ^ (D - 1) ≤ (1 + x) ^ r := by
    rw [Finset.sum_mul]
    calc
      ∑ k ∈ Finset.range D, (r.choose k : ℝ) * x ^ (D - 1)
        ≤ ∑ k ∈ Finset.range D, (r.choose k : ℝ) * x ^ k := Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hx0.le hx1 (Nat.le_pred_of_lt (Finset.mem_range.mp hk)))
              (by positivity)
      _ ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * x ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ ↦ by positivity
      _ = (1 + x) ^ r := by
            rw [add_comm 1 x, add_pow x 1 r]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  have hdiv_le :
      (∑ k ∈ Finset.range D, (r.choose k : ℝ)) / (2 : ℝ) ^ r ≤
        ((1 + x) / 2) ^ r / x ^ (D - 1) := by
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (∑ k ∈ Finset.range D, (r.choose k : ℝ)) * ((2 : ℝ) ^ r * x ^ (D - 1))
        = ((∑ k ∈ Finset.range D, (r.choose k : ℝ)) * x ^ (D - 1)) * (2 : ℝ) ^ r := by ring
      _ ≤ (1 + x) ^ r * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right hsum_le (by positivity)
  have hid_1px : (1 + x) / 2 = 1 / (1 + δ) := by dsimp [x]; field_simp [h1pδ.ne']; ring
  have hid_Dm1 : ((D - 1 : ℕ) : ℝ) = (r : ℝ) * (1 - δ) / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]; dsimp [δ]; field_simp [hr_pos.ne']; ring
  have hlog_eq :
      Real.log (((1 + x) / 2) ^ r / x ^ (D - 1)) =
        -(r : ℝ) / 2 * ((1 + δ) * Real.log (1 + δ) + (1 - δ) * Real.log (1 - δ)) := by
    rw [Real.log_div (pow_pos (by positivity) r).ne' (pow_pos hx0 (D - 1)).ne',
      Real.log_pow, Real.log_pow, hid_1px, one_div, Real.log_inv,
      show x = (1 - δ) / (1 + δ) by rfl, Real.log_div h1mδ.ne' h1pδ.ne', hid_Dm1]
    ring
  have hkl := kl_binary_lower_bound hδ0.le hδ1
  calc
    (∑ k ∈ Finset.range D, (r.choose k : ℝ)) / (2 : ℝ) ^ r
      ≤ ((1 + x) / 2) ^ r / x ^ (D - 1) := hdiv_le
    _ = Real.exp (Real.log (((1 + x) / 2) ^ r / x ^ (D - 1))) :=
          (Real.exp_log (div_pos (pow_pos (by positivity) r) (pow_pos hx0 (D - 1)))).symm
    _ ≤ Real.exp (-(r : ℝ) * δ ^ 2 / 2) := by
          rw [hlog_eq]
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left hkl (by positivity : 0 ≤ (r : ℝ) / 2)
          linarith

private lemma chernoff_nat_ball_bound {D : ℕ} (hD : 10 ≤ D) :
    let r := ⌊(2 * (D : ℝ) - 2) / (1 - 2 * Real.sqrt (Real.log D / D))⌋₊
    D ^ 4 * hammingBallVolume 2 r (D - 1) ≤ 2 ^ r := by
  have hden_pos : 0 < 1 - 2 * Real.sqrt (Real.log D / D) :=
    one_sub_two_mul_sqrt_log_div_pos hD
  have hD_ge10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < D := by linarith
  have hlogD : 2 < Real.log D := two_lt_log_of_ten_le hD
  set ε : ℝ := 2 * Real.sqrt (Real.log D / D)
  set xBound : ℝ := (2 * (D : ℝ) - 2) / (1 - ε)
  set r : ℕ := ⌊xBound⌋₊
  have hε0 : 0 < ε := by
    dsimp [ε]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) hD_pos))
  have hε1 : ε < 1 := by linarith
  have hε_sq : ε ^ 2 = 4 * Real.log D / D := by
    dsimp [ε]; rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hD_pos.le)]; ring
  have hDε_gt8 : 8 < D * ε := by
    have hsq : (8 : ℝ) ^ 2 < (D * ε) ^ 2 := by
      rw [mul_pow, hε_sq]; field_simp [hD_pos.ne']; nlinarith
    nlinarith [mul_nonneg hD_pos.le hε0.le]
  have hx_ge_2D : (2 * D : ℝ) ≤ xBound := by
    dsimp [xBound]; rw [le_div_iff₀ hden_pos]; linarith
  have hx_pos : 0 < xBound := div_pos (by linarith) hden_pos
  have hr_ge_2D : 2 * D ≤ r := (Nat.le_floor_iff hx_pos.le).mpr (by exact_mod_cast hx_ge_2D)
  have hr_le_x : (r : ℝ) ≤ xBound := Nat.floor_le hx_pos.le
  have hx_lt_r1 : xBound < (r : ℝ) + 1 := Nat.lt_floor_add_one xBound
  have hr_gt_2Dm1 : 2 * (D - 1) < r := by omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set δ : ℝ := 1 - 2 * ((D : ℝ) - 1) / (r : ℝ)
  have hxε_gt14 : 14 < xBound * ε := by
    have h1 : 2 * (D : ℝ) - 2 < xBound := by
      dsimp [xBound]; exact (lt_div_iff₀ hden_pos).mpr (by nlinarith)
    have hmul := mul_lt_mul_of_pos_right h1 hε0
    nlinarith
  have hrδ_gt : xBound * ε - 1 < (r : ℝ) * δ := by
    have hrδ_eq : (r : ℝ) * δ = (r : ℝ) - (2 * (D : ℝ) - 2) := by
      dsimp [δ]; field_simp [hr_pos.ne']
    have hxε_eq : xBound * ε = xBound - (2 * (D : ℝ) - 2) := by
      dsimp [xBound]; field_simp [hden_pos.ne']; ring
    linarith
  have hexp_ge_quad : (xBound * ε - 1) ^ 2 / (2 * xBound) ≤ (r : ℝ) * δ ^ 2 / 2 := by
    have hnum_le : (xBound * ε - 1) ^ 2 ≤ ((r : ℝ) * δ) ^ 2 := by nlinarith
    have h1 : (xBound * ε - 1) ^ 2 / (2 * xBound) ≤ ((r : ℝ) * δ) ^ 2 / (2 * xBound) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have h2 : ((r : ℝ) * δ) ^ 2 / (2 * xBound) ≤ ((r : ℝ) * δ) ^ 2 / (2 * (r : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact (h1.trans h2).trans_eq (by field_simp [hr_pos.ne'])
  have hquad_ge : 4 * Real.log D ≤ (xBound * ε - 1) ^ 2 / (2 * xBound) := by
    have hdiff_pos : 0 < xBound * ε ^ 2 / 2 - ε - 4 * Real.log D := by
      refine pos_of_mul_pos_left ?_ (mul_pos hD_pos hden_pos).le
      have halg :
          (xBound * ε ^ 2 / 2 - ε - 4 * Real.log D) * ((D : ℝ) * (1 - ε)) =
            (D * ε) * (4 * Real.log D - (1 - ε)) - 4 * Real.log D := by
        dsimp [xBound]; field_simp [hD_pos.ne', hden_pos.ne']
        rw [show ε * ((D - 1 : ℝ) * ε - (1 - ε)) = (D - 1 : ℝ) * ε ^ 2 - ε * (1 - ε) by ring,
          hε_sq]
        field_simp [hD_pos.ne']; ring
      rw [halg]
      have h1 : 2 * Real.log D < 4 * Real.log D - (1 - ε) := by linarith
      have h2 : 16 * Real.log D < (D * ε) * (4 * Real.log D - (1 - ε)) := by nlinarith
      linarith
    rw [show (xBound * ε - 1) ^ 2 / (2 * xBound) = xBound * ε ^ 2 / 2 - ε + 1 / (2 * xBound) by
      field_simp [hx_pos.ne']; ring]
    linarith [show 0 < 1 / (2 * xBound) by positivity]
  have hchernoff : (∑ k ∈ Finset.range D, (r.choose k : ℝ)) / (2 : ℝ) ^ r ≤ ((D : ℝ) ^ 4)⁻¹ := by
    have h1 := sum_choose_lt_div_pow_two_le_exp (by omega : 2 ≤ D) hr_gt_2Dm1
    have h2 : Real.exp (-(r : ℝ) * δ ^ 2 / 2) ≤ Real.exp (-(4 * Real.log D)) :=
      Real.exp_le_exp.mpr (by linarith [hquad_ge.trans hexp_ge_quad])
    have h3 : Real.exp (-(4 * Real.log D)) = ((D : ℝ) ^ 4)⁻¹ := by
      rw [Real.exp_neg, show (4 : ℝ) * Real.log D = ((4 : ℕ) : ℝ) * Real.log D by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    exact h1.trans (h2.trans_eq h3)
  have hball_eq : hammingBallVolume 2 r (D - 1) = ∑ k ∈ Finset.range D, r.choose k := by
    rw [hammingBallVolume_def, Nat.sub_add_cancel (by omega : 1 ≤ D)]; simp
  have hR : (D : ℝ) ^ 4 * (hammingBallVolume 2 r (D - 1) : ℝ) ≤ (2 : ℝ) ^ r := by
    rw [hball_eq, Nat.cast_sum]
    have hmul := mul_le_mul_of_nonneg_left hchernoff
      (by positivity : 0 ≤ (D : ℝ) ^ 4 * (2 : ℝ) ^ r)
    have h2_ne : ((2 : ℝ) ^ r) ≠ 0 := by positivity
    calc
      (D : ℝ) ^ 4 * ∑ k ∈ Finset.range D, (r.choose k : ℝ)
        = ((D : ℝ) ^ 4 * (2 : ℝ) ^ r) *
            ((∑ k ∈ Finset.range D, (r.choose k : ℝ)) / (2 : ℝ) ^ r) := by field_simp [h2_ne]
      _ ≤ ((D : ℝ) ^ 4 * (2 : ℝ) ^ r) * ((D : ℝ) ^ 4)⁻¹ := hmul
      _ = (2 : ℝ) ^ r := by field_simp [show ((D : ℝ) ^ 4) ≠ 0 by positivity]
  exact_mod_cast hR

/-- **Chernoff random-coding upper bound**: for `10 ≤ D` and `M ≤ D ^ 2`,
`minConstDistCodeLen M D ≤ (2 * D - 2) / (1 - 2 * √((log D) / D))`. -/
theorem minConstDistCodeLen_le_chernoff {M D : ℕ} (hD : 10 ≤ D) (hM : M ≤ D ^ 2) :
    (minConstDistCodeLen M D : ℝ) ≤
      (2 * (D : ℝ) - 2) / (1 - 2 * Real.sqrt (Real.log D / D)) := by
  have hden_pos : 0 < 1 - 2 * Real.sqrt (Real.log D / D) :=
    one_sub_two_mul_sqrt_log_div_pos hD
  have hD_ge10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
  have hnum_pos : 0 < 2 * (D : ℝ) - 2 := by linarith
  rcases le_or_gt M 1 with hM1 | hM2
  · rw [minConstDistCodeLen_eq_zero_of_le_one hM1 D, Nat.cast_zero]
    exact div_nonneg hnum_pos.le hden_pos.le
  set xBound : ℝ := (2 * (D : ℝ) - 2) / (1 - 2 * Real.sqrt (Real.log D / D))
  set r : ℕ := ⌊xBound⌋₊
  have hr_le_x : (r : ℝ) ≤ xBound := Nat.floor_le (by positivity)
  have hnat_bound : D ^ 4 * hammingBallVolume 2 r (D - 1) ≤ 2 ^ r := chernoff_nat_ball_bound hD
  have hgv : minConstDistCodeLen M D ≤ r := by
    rw [minConstDistCodeLen_def]
    refine gilbertVarshamov_minIrregularCodeLen
      (isDistReqMatrix_constDistReqMatrix M D) (Equiv.refl (Fin M)) r fun j ↦ ?_
    have hsum_le :
        (∑ i : Fin M,
            if i < j then truncHammingBallVolume r (constDistReqMatrix M D i j) else 0) ≤
          (M - 1) * hammingBallVolume 2 r (D - 1) := by
      have hterm : ∀ i : Fin M,
          (if i < j then truncHammingBallVolume r (constDistReqMatrix M D i j) else 0) ≤
            if i ≠ j then hammingBallVolume 2 r (D - 1) else 0 := fun i ↦ by
        split_ifs with hij hne
        · rw [constDistReqMatrix_apply]
          simp [ne_of_lt hij, truncHammingBallVolume_def, show D ≠ 0 by omega]
        · exact absurd (ne_of_lt hij) hne
        · exact Nat.zero_le _
        · exact le_rfl
      calc
        (∑ i : Fin M, if i < j then truncHammingBallVolume r (constDistReqMatrix M D i j) else 0)
          ≤ ∑ i : Fin M, (if i ≠ j then hammingBallVolume 2 r (D - 1) else 0) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (Finset.univ.erase j).card * hammingBallVolume 2 r (D - 1) := by
              rw [← Finset.sum_filter]
              have hfilt : (Finset.univ.filter fun i : Fin M ↦ i ≠ j) = Finset.univ.erase j := by
                ext i; simp
              simp [hfilt, Finset.sum_const, smul_eq_mul]
        _ = (M - 1) * hammingBallVolume 2 r (D - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hM_lt_D4 : M - 1 < D ^ 4 := by
      have hD2_lt : D ^ 2 < D ^ 4 := by nlinarith
      omega
    calc
      (∑ i : Fin M, if i < j then truncHammingBallVolume r (constDistReqMatrix M D i j) else 0)
        ≤ (M - 1) * hammingBallVolume 2 r (D - 1) := hsum_le
      _ < D ^ 4 * hammingBallVolume 2 r (D - 1) :=
            Nat.mul_lt_mul_of_pos_right hM_lt_D4 (hammingBallVolume_pos 2 r (D - 1))
      _ ≤ 2 ^ r := hnat_bound
  exact (Nat.cast_le.mpr hgv).trans hr_le_x

end ChernoffBound

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- **Positive constant-distance witness (even Plotkin sharpness)**:
`minConstDistCodeLen 4 2 = 3`, realized by the four even-weight words of length `3`. -/
theorem minConstDistCodeLen_four_two : minConstDistCodeLen 4 2 = 3 := by
  let p : Fin 4 → (Fin 3 → ZMod 2) := fun i j ↦
    if i.1 = 0 then 0 else if j.1 + 1 = i.1 then 0 else 1
  have hp : IsIrregularDistCode (constDistReqMatrix 4 2) p := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hle : minConstDistCodeLen 4 2 ≤ 3 := minIrregularCodeLen_le hp
  have hge : 3 ≤ minConstDistCodeLen 4 2 := by
    have hplot := plotkin_minIrregularCodeLen_mul (by omega : 1 ≤ 4)
      (isDistReqMatrix_constDistReqMatrix 4 2).diag
    have hsum :
        ∑ i : Fin 4, ∑ j : Fin 4, (if i < j then constDistReqMatrix 4 2 i j else 0) = 12 := by
      decide
    rw [hsum, ← minConstDistCodeLen_def] at hplot
    have heven : Even 4 := ⟨2, rfl⟩
    simp only [heven, ↓reduceIte] at hplot; omega
  omega

/-- **Positive constant-distance witness (odd Plotkin sharpness)**:
`minConstDistCodeLen 3 2 = 3`. -/
theorem minConstDistCodeLen_three_two : minConstDistCodeLen 3 2 = 3 := by
  let p : Fin 3 → (Fin 3 → ZMod 2) := fun i j ↦
    if i.1 = 0 then 0 else if j.1 + 1 = i.1 then 0 else 1
  have hp : IsIrregularDistCode (constDistReqMatrix 3 2) p := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hle : minConstDistCodeLen 3 2 ≤ 3 := minIrregularCodeLen_le hp
  have hge : 3 ≤ minConstDistCodeLen 3 2 := by
    have hplot := plotkin_minIrregularCodeLen_mul (by omega : 1 ≤ 3)
      (isDistReqMatrix_constDistReqMatrix 3 2).diag
    have hsum :
        ∑ i : Fin 3, ∑ j : Fin 3, (if i < j then constDistReqMatrix 3 2 i j else 0) = 6 := by
      decide
    rw [hsum, ← minConstDistCodeLen_def] at hplot
    have hodd : ¬ Even 3 := by decide
    simp only [hodd, ↓reduceIte] at hplot; omega
  omega

/-- **Positive irregular-distance witness (tight Plotkin and Gilbert–Varshamov bounds)**:
for the `3 × 3` symmetric zero-diagonal matrix with off-diagonal requirements `(2, 1, 1)`,
both the irregular Plotkin bound and the irregular Gilbert–Varshamov bound give length `2`. -/
theorem minIrregularCodeLen_witness_three :
    let D : Matrix (Fin 3) (Fin 3) ℕ :=
      Matrix.of fun i j ↦ if i = j then 0 else if i.1 + j.1 = 1 then 2 else 1
    minIrregularCodeLen D = 2 := by
  intro D
  have hD : IsDistReqMatrix D := ⟨fun i ↦ by simp [D], fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide⟩
  have hle : minIrregularCodeLen D ≤ 2 := by
    refine gilbertVarshamov_minIrregularCodeLen hD (Equiv.refl (Fin 3)) 2 fun j ↦ ?_
    fin_cases j
    · decide
    · simp only [Fin.mk_one, Fin.isValue, Fin.lt_one_iff, Nat.reduceAdd, Equiv.refl_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, truncHammingBallVolume_def,
        hammingBallVolume_def, D]
      decide
    · simp only [Fin.reduceFinMk, Fin.isValue, Equiv.refl_apply, truncHammingBallVolume_def,
        hammingBallVolume_def, D]
      decide
  have hge : 2 ≤ minIrregularCodeLen D := by
    have hplot := plotkin_minIrregularCodeLen_mul (by omega : 1 ≤ 3) hD.diag
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, (if i < j then D i j else 0) = 4 := by decide
    rw [hsum] at hplot
    have hodd : ¬ Even 3 := by decide
    simp only [hodd, ↓reduceIte] at hplot; omega
  omega

/-- **Negative witness for `IsDistReqMatrix`**: the `2 × 2` all-ones matrix is not a distance
requirement matrix because its `(0, 0)` diagonal entry is `1 ≠ 0`. -/
theorem not_isDistReqMatrix_all_ones_fin_two :
    ¬ IsDistReqMatrix (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) := by
  intro h; have h00 := h.diag 0; simp at h00

/-- **Negative witness for `IsIrregularDistCode`**: the `2 × 2` all-ones matrix admits no
binary irregular-distance code of any length `r`. -/
theorem not_isIrregularDistCode_all_ones_fin_two (r : ℕ) (p : Fin 2 → (Fin r → ZMod 2)) :
    ¬ IsIrregularDistCode (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℕ)) p := by
  intro hp; have h00 := hp.diag_eq_zero 0; simp at h00

end Witnesses

end Coding
