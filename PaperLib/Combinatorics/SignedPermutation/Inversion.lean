module

public import PaperLib.Combinatorics.Enumerative.Mahonian.Basic
public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import PaperLib.Combinatorics.SignedPermutation.FlagMajor

/-!
# Type-$B$ Inversion Tables, Backward Permutations, and Type-$B$ Mahonian Numbers

This module develops the type-$B$ inversion table `SignedPerm.invEntry` on `SignedPerm n`,
proves Arslan's coordinatewise inversion-table formula and the bijection `SignedPerm.invTableEquiv`
onto sub-factorial tables `SignedPerm.BoundedInvTable n`, derives the Mahonian generating-function
product identity for `SignedPerm.invCount` and the Coxeter Poincaré polynomial of `SignedPerm n`,
and establishes equidistribution with `SignedPerm.flagMajor` together with the connection between
`SignedPerm.gammaGen` and the Coxeter generators `SignedPerm.flipGen` and `SignedPerm.swapGen`.

It further develops the backward involution `SignedPerm.backward` and its inversion complementarity
law, the last-coordinate insertion decomposition `SignedPerm.insertLast` /
`SignedPerm.insertLastEquiv`, the type-$B$ Mahonian numbers `Nat.mahonianB` (balls-in-boxes model,
palindromic symmetry, step and longitudinal recurrences), and the total signed-permutation
inversion count `Nat.totalSignedPermInversions` ($2^{n-1} n^2 n!$ for $1 \le n$).

## Main declarations

- `SignedPerm.invAtPos`, `SignedPerm.invEntry`, `SignedPerm.invEntry_def`,
  `SignedPerm.sum_invEntry_eq_invCount`, `SignedPerm.invEntry_eq`,
  `SignedPerm.invEntry_eq_of_isNegative`, `SignedPerm.invEntry_eq_of_not_isNegative`,
  `SignedPerm.invEntry_lt`, `SignedPerm.BoundedInvTable`, `SignedPerm.invTableEquiv`,
  `SignedPerm.invTableEquiv_apply_val`, `SignedPerm.sum_invTableEquiv_eq_invCount`:
  type-$B$ inversion table, Arslan's formula, and bijection with bounded inversion tables.
- `SignedPerm.sum_pow_invCount`, `SignedPerm.poincarePolynomial_coxeterSystem`,
  `SignedPerm.poincarePolynomial_coxeterSystemRev_eq_prod`,
  `SignedPerm.sum_pow_invCount_eq_sum_pow_flagMajor`,
  `SignedPerm.card_filter_invCount_eq_card_filter_flagMajor`,
  `SignedPerm.gammaGen_zero_eq_flipGen`, `SignedPerm.gammaGen_succ_eq_swapGen_mul`:
  Mahonian generating polynomial, type-$B_n$ Poincaré polynomial product formula, flag-major
  equidistribution, and Adin–Roichman generator decomposition.
- `SignedPerm.backward`, `SignedPerm.backward_def`, `SignedPerm.backward_perm`,
  `SignedPerm.backward_sign`, `SignedPerm.signedVal_backward`, `SignedPerm.backward_backward`,
  `SignedPerm.invCount_add_invCount_backward`: backward permutation involution and
  inversion complementarity identity.
- `SignedPerm.insertLast`, `SignedPerm.insertLastEquiv`, `SignedPerm.invCount_insertLast`:
  last-coordinate fiber decomposition and inversion insertion formula.
- `Nat.mahonianB`, `Nat.mahonianB_def`, `Nat.mahonianB_eq_card_boundedInvTable`,
  `Nat.mahonianB_eq_card_filter_flagMajor`, `Nat.mahonianB_zero_zero`,
  `Nat.mahonianB_zero_succ`, `Nat.mahonianB_zero_right`, `Nat.mahonianB_sq`,
  `SignedPerm.exists_invCount_eq`, `Nat.mahonianB_eq_zero_of_lt`,
  `Nat.mahonianB_pos_of_le_sq`, `Nat.mahonianB_sub`, `Nat.mahonianB_one_zero`,
  `Nat.mahonianB_one_one`, `Nat.sum_mahonianB_mul_pow_eq_prod`, `Nat.sum_mahonianB_eq`,
  `Nat.mahonianB_succ_rec`, `Nat.mahonianB_Icc_rec`, `Nat.mahonianB_Icc_rec_int`:
  type-$B$ Mahonian numbers $i_B(n, k)$ and their properties.
- `Nat.totalSignedPermInversions`, `Nat.totalSignedPermInversions_def`,
  `Nat.totalSignedPermInversions_zero`, `Nat.totalSignedPermInversions_one`,
  `Nat.totalSignedPermInversions_eq`, `Nat.totalSignedPermInversions_succ_rec`,
  `Nat.totalSignedPermInversions_eq_sum_mahonianB`: total inversion count $\mathcal{B}_n$
  across `SignedPerm n`, together with concrete witnesses on `SignedPerm 2` and `SignedPerm 3`.
-/

@[expose] public section

namespace SignedPerm

section InversionTable

variable {n : ℕ}

/-- Number of type-$B$ inversions contributed at position `p : Fin n` of `w : SignedPerm n`. -/
def invAtPos {n : ℕ} (w : SignedPerm n) (p : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.signedVal p < w.signedVal j).card +
    (Finset.univ.filter fun j : Fin n ↦ j ≤ p ∧ w.signedVal j + w.signedVal p < 0).card

lemma invAtPos_def (w : SignedPerm n) (p : Fin n) :
    w.invAtPos p =
      (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.signedVal p < w.signedVal j).card +
        (Finset.univ.filter fun j : Fin n ↦ j ≤ p ∧ w.signedVal j + w.signedVal p < 0).card :=
  rfl

/-- Entry `i : Fin n` of the type-$B$ inversion table of `w : SignedPerm n`, counting type-$B$
inversions ending at the reversed position `i.rev`. -/
def invEntry {n : ℕ} (w : SignedPerm n) (i : Fin n) : ℕ :=
  w.invAtPos i.rev

lemma invEntry_def (w : SignedPerm n) (i : Fin n) : w.invEntry i = w.invAtPos i.rev := rfl

private lemma sum_invAtPos_eq_invCount (w : SignedPerm n) :
    (∑ p : Fin n, w.invAtPos p) = w.invCount := by
  rw [invCount_def]
  simp only [invAtPos_def, Finset.sum_add_distrib, Finset.card_filter]
  congr 1 <;> rw [Fintype.sum_prod_type_right]

/-- The sum of the entries of the type-$B$ inversion table equals `w.invCount`. -/
theorem sum_invEntry_eq_invCount (w : SignedPerm n) :
    (∑ i : Fin n, w.invEntry i) = w.invCount := by
  simp_rw [invEntry_def]
  refine (Fintype.sum_equiv (Fin.revPerm : Fin n ≃ Fin n)
    (fun i ↦ w.invAtPos i.rev) (fun p ↦ w.invAtPos p) fun _ ↦ rfl).trans ?_
  exact sum_invAtPos_eq_invCount w

private lemma invAtPos_point_aux (sp sj : Bool) (a b : ℕ) (hne : a ≠ b) :
    (if (if sp then (-1 : ℤ) else 1) * (a + 1) < (if sj then (-1 : ℤ) else 1) * (b + 1)
      then 1 else 0) +
    (if (if sj then (-1 : ℤ) else 1) * (b + 1) + (if sp then (-1 : ℤ) else 1) * (a + 1) < 0
      then 1 else 0) =
    (if sp then 2 * (if b < a then 1 else 0) else 0) + (if a < b then 1 else 0) := by
  cases sp <;> cases sj <;> split_ifs <;> omega

private lemma invAtPos_eq (w : SignedPerm n) (p : Fin n) :
    w.invAtPos p =
      (if w.sign p then 1 else 0) +
      2 * (if w.sign p then
        (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm j < w.perm p).card else 0) +
      (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm p < w.perm j).card := by
  have hpoint : ∀ j : Fin n, j ≠ p →
      (if j < p ∧ w.signedVal p < w.signedVal j then 1 else 0) +
        (if j ≤ p ∧ w.signedVal j + w.signedVal p < 0 then 1 else 0) =
      (if w.sign p then 2 * (if j < p ∧ w.perm j < w.perm p then 1 else 0) else 0) +
        (if j < p ∧ w.perm p < w.perm j then 1 else 0) := fun j hjp ↦ by
    by_cases hlt : j < p
    · have hne : (w.perm p).val ≠ (w.perm j).val :=
        fun hv ↦ hjp (w.perm.injective (Fin.ext hv)).symm
      simp only [hlt, hlt.le, true_and, signedVal_def]
      exact invAtPos_point_aux (w.sign p) (w.sign j) (w.perm p).val (w.perm j).val hne
    · have hnle : ¬ j ≤ p := fun h ↦ hlt (lt_of_le_of_ne h hjp)
      simp [hlt, hnle]
  have hp_term : (if p < p ∧ w.signedVal p < w.signedVal p then (1 : ℕ) else 0) +
      (if p ≤ p ∧ w.signedVal p + w.signedVal p < 0 then 1 else 0) =
      if w.sign p then 1 else 0 := by
    simp only [lt_self_iff_false, false_and, ↓reduceIte, le_rfl, true_and, zero_add, signedVal_def]
    cases w.sign p <;> split_ifs <;> omega
  have hlhs : w.invAtPos p =
      (if w.sign p then 1 else 0) +
        ∑ j ∈ Finset.univ.erase p,
          ((if j < p ∧ w.signedVal p < w.signedVal j then 1 else 0) +
            (if j ≤ p ∧ w.signedVal j + w.signedVal p < 0 then 1 else 0)) := by
    rw [invAtPos_def, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), hp_term]
  have h1 : 2 * (if w.sign p then
        (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm j < w.perm p).card else 0) =
      ∑ j : Fin n, if w.sign p then 2 * (if j < p ∧ w.perm j < w.perm p then 1 else 0) else 0 := by
    cases w.sign p
    · simp
    · simp only [↓reduceIte, Finset.card_filter, Finset.mul_sum]
  have hrhs_split : 2 * (if w.sign p then
        (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm j < w.perm p).card else 0) +
        (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm p < w.perm j).card =
      ∑ j ∈ Finset.univ.erase p,
        ((if w.sign p then 2 * (if j < p ∧ w.perm j < w.perm p then 1 else 0) else 0) +
          (if j < p ∧ w.perm p < w.perm j then 1 else 0)) := by
    rw [h1, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [lt_self_iff_false, false_and, ↓reduceIte, mul_zero, ite_self, add_zero, zero_add]
  rw [hlhs, add_assoc, hrhs_split]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ hpoint j (Finset.mem_erase.mp hj).1)

/-- Arslan's coordinatewise formula for the type-$B$ inversion table entry `w.invEntry i`. -/
theorem invEntry_eq (w : SignedPerm n) (i : Fin n) :
    w.invEntry i =
      (if w.sign i.rev then 1 else 0) +
      2 * (if w.sign i.rev then
        (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm j < w.perm i.rev).card else 0) +
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card :=
  invAtPos_eq w i.rev

/-- Arslan's inversion-table formula when coordinate `i.rev` is negative. -/
theorem invEntry_eq_of_isNegative {w : SignedPerm n} {i : Fin n} (h : w.IsNegative i.rev) :
    w.invEntry i =
      1 + 2 * (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm j < w.perm i.rev).card +
        (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card := by
  rw [invEntry_eq, ite_eq_left ((isNegative_iff _ _).mp h),
    ite_eq_left ((isNegative_iff _ _).mp h)]

/-- Arslan's inversion-table formula when coordinate `i.rev` is positive. -/
theorem invEntry_eq_of_not_isNegative {w : SignedPerm n} {i : Fin n} (h : ¬ w.IsNegative i.rev) :
    w.invEntry i =
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card := by
  have hs : w.sign i.rev ≠ true := fun ht ↦ h ((isNegative_iff _ _).mpr ht)
  rw [invEntry_eq, ite_eq_right hs, ite_eq_right hs]
  omega

private lemma card_lt_perm_add_card_gt_perm (w : SignedPerm n) (p : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm j < w.perm p).card +
      (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm p < w.perm j).card = p.val := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun j : Fin n ↦ j < p) (fun j ↦ w.perm j < w.perm p)
  have h2 : ((Finset.univ.filter fun j : Fin n ↦ j < p).filter
      fun j ↦ ¬ w.perm j < w.perm p) =
      Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm p < w.perm j := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact and_congr_right fun hj ↦
      ⟨fun hle ↦ lt_of_le_of_ne hle (w.perm.injective.ne hj.ne).symm, fun hlt ↦ hlt.le⟩
  have hpcard : (Finset.univ.filter fun j : Fin n ↦ j < p).card = p.val := by
    rw [show (Finset.univ.filter fun j : Fin n ↦ j < p) =
      Finset.univ.filter fun j : Fin n ↦ j.val < p.val from rfl,
      Fin.card_filter_val_lt, Nat.min_eq_right p.isLt.le]
  rwa [Finset.filter_filter, h2, hpcard] at hpart

/-- Sharp upper bound on each entry of the type-$B$ inversion table:
`w.invEntry i < 2 * (n - i.val)`. -/
theorem invEntry_lt (w : SignedPerm n) (i : Fin n) : w.invEntry i < 2 * (n - i.val) := by
  have hsum := card_lt_perm_add_card_gt_perm w i.rev
  have hrev : i.rev.val + 1 = n - i.val := by rw [Fin.val_rev]; have := i.isLt; omega
  rw [invEntry_eq]; split_ifs <;> omega

/-- Sub-factorial table type $\prod_{i=0}^{n-1} [0, 2(n - i) - 1]$ parametrizing type-$B$
inversion tables of `SignedPerm n`. -/
abbrev BoundedInvTable (n : ℕ) : Type := ∀ i : Fin n, Fin (2 * (n - i.val))

private lemma sign_eq_of_invAtPos_eq {w₁ w₂ : SignedPerm n} {p : Fin n}
    (h : w₁.invAtPos p = w₂.invAtPos p) : w₁.sign p = w₂.sign p := by
  have h1 := card_lt_perm_add_card_gt_perm w₁ p
  have h2 := card_lt_perm_add_card_gt_perm w₂ p
  rw [invAtPos_eq, invAtPos_eq] at h
  by_cases hs1 : w₁.sign p = true <;> by_cases hs2 : w₂.sign p = true
  · rw [hs1, hs2]
  · simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true] at h; omega
  · simp only [hs1, hs2, ↓reduceIte, Bool.false_eq_true] at h; omega
  · exact (Bool.eq_false_iff.mpr hs1).trans (Bool.eq_false_iff.mpr hs2).symm

private lemma eq_of_card_filter_lt_eq {α : Type*} [LinearOrder α] {T : Finset α}
    {a b : α} (ha : a ∈ T) (hb : b ∈ T)
    (h : (T.filter fun y ↦ a < y).card = (T.filter fun y ↦ b < y).card) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hsub : (T.filter fun y ↦ b < y) ⊂ T.filter fun y ↦ a < y := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨b, Finset.mem_filter.mpr ⟨hb, hlt⟩, by simp⟩
      · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hlt.trans hy.2⟩
    exact absurd h (Finset.card_lt_card hsub).ne'
  · rfl
  · have hsub : (T.filter fun y ↦ a < y) ⊂ T.filter fun y ↦ b < y := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hgt⟩, by simp⟩
      · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hgt.trans hy.2⟩
    exact absurd h (Finset.card_lt_card hsub).ne

private lemma perm_eq_of_forall_card_gt {w₁ w₂ : SignedPerm n}
    (h : ∀ p : Fin n,
      (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w₁.perm p < w₁.perm j).card =
        (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w₂.perm p < w₂.perm j).card) :
    w₁.perm = w₂.perm := by
  suffices hpt : ∀ m : ℕ, ∀ p : Fin n, n - p.val = m → w₁.perm p = w₂.perm p by
    exact Equiv.Perm.ext fun p ↦ hpt (n - p.val) p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hm
    have hq_eq : ∀ q : Fin n, p < q → w₁.perm q = w₂.perm q := fun q hpq ↦ by
      have hpq' : p.val < q.val := hpq; have hqlt := q.isLt
      exact ih (n - q.val) (by omega) q rfl
    let S : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ p < w₁.perm.symm y
    have hS1 : ∀ y : Fin n, y ∉ S ↔ w₁.perm.symm y ≤ p := fun y ↦ by simp [S]
    have hS2 : ∀ y : Fin n, y ∉ S ↔ w₂.perm.symm y ≤ p := fun y ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      refine ⟨fun h1 ↦ by_contra fun hlt ↦ ?_, fun h2 ↦ by_contra fun hlt ↦ ?_⟩
      · have hlt' : p < w₂.perm.symm y := lt_of_not_ge hlt
        have hsymm := w₁.perm.injective (by rw [Equiv.apply_symm_apply, hq_eq _ hlt',
          Equiv.apply_symm_apply] : w₁.perm (w₁.perm.symm y) = w₁.perm (w₂.perm.symm y))
        exact not_lt_of_ge h1 (hsymm ▸ hlt')
      · have hlt' : p < w₁.perm.symm y := lt_of_not_ge hlt
        have heq := hq_eq _ hlt'
        rw [Equiv.apply_symm_apply] at heq
        have hsymm : w₂.perm.symm y = w₁.perm.symm y :=
          w₂.perm.injective (by rw [Equiv.apply_symm_apply]; exact heq)
        exact not_lt_of_ge h2 (hsymm ▸ hlt')
    have hcard_eq : ∀ (w : SignedPerm n), (∀ y : Fin n, y ∉ S ↔ w.perm.symm y ≤ p) →
        (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm p < w.perm j).card =
          (Sᶜ.filter fun y : Fin n ↦ w.perm p < y).card := fun w hw ↦ by
      have hle : (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm p < w.perm j) =
          Finset.univ.filter fun j : Fin n ↦ j ≤ p ∧ w.perm p < w.perm j := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, b⟩ ↦ ⟨a.le, b⟩,
          fun ⟨a, b⟩ ↦ ⟨lt_of_le_of_ne a (fun e ↦ lt_irrefl _ (e ▸ b)), b⟩⟩
      rw [hle]
      refine Finset.card_equiv w.perm fun j ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, hw (w.perm j)]
      rw [Equiv.symm_apply_apply]
    exact eq_of_card_filter_lt_eq (by rw [Finset.mem_compl, hS1, Equiv.symm_apply_apply])
      (by rw [Finset.mem_compl, hS2, Equiv.symm_apply_apply])
      (by rw [← hcard_eq w₁ hS1, ← hcard_eq w₂ hS2, h p])

private lemma invEntry_injective (n : ℕ) :
    Function.Injective (fun w : SignedPerm n ↦ fun i : Fin n ↦
      (⟨w.invEntry i, w.invEntry_lt i⟩ : Fin (2 * (n - i.val)))) := by
  intro w₁ w₂ h
  have hpos : ∀ p : Fin n, w₁.invAtPos p = w₂.invAtPos p := fun p ↦ by
    simpa [invEntry_def] using congrArg (fun f : BoundedInvTable n ↦ (f p.rev).val) h
  have hsign : ∀ p : Fin n, w₁.sign p = w₂.sign p := fun p ↦ sign_eq_of_invAtPos_eq (hpos p)
  have hcard : ∀ p : Fin n,
      (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w₁.perm p < w₁.perm j).card =
        (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w₂.perm p < w₂.perm j).card := by
    intro p
    have hp := hpos p
    have h1 := card_lt_perm_add_card_gt_perm w₁ p
    have h2 := card_lt_perm_add_card_gt_perm w₂ p
    rw [invAtPos_eq, invAtPos_eq, hsign p] at hp
    by_cases hs : w₂.sign p = true <;>
      simp only [hs, ↓reduceIte, Bool.false_eq_true] at hp <;> omega
  exact SignedPerm.ext (perm_eq_of_forall_card_gt hcard) (funext hsign)

private lemma card_boundedInvTable_eq (n : ℕ) :
    Fintype.card (BoundedInvTable n) = 2 ^ n * n.factorial := by
  change Fintype.card (∀ i : Fin n, Fin (2 * (n - i.val))) = 2 ^ n * n.factorial
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fintype.prod_equiv (Fin.revPerm : Fin n ≃ Fin n) _
    (fun j : Fin n ↦ 2 * (j.val + 1)) fun i ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hi := i.isLt
      omega]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.val_last, Nat.factorial_succ, mul_comm (n + 1)]
    simp only [Fin.val_castSucc]
    rw [ih]

/-- Canonical bijection `SignedPerm n ≃ ∀ i : Fin n, Fin (2 * (n - i.val))` sending a signed
permutation to its type-$B$ inversion table. -/
noncomputable def invTableEquiv (n : ℕ) : SignedPerm n ≃ ∀ i : Fin n, Fin (2 * (n - i.val)) :=
  Equiv.ofBijective (fun w i ↦ ⟨w.invEntry i, w.invEntry_lt i⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨invEntry_injective n, by rw [SignedPerm.card_eq, card_boundedInvTable_eq]⟩

@[simp, grind =] lemma invTableEquiv_apply_val (w : SignedPerm n) (i : Fin n) :
    (invTableEquiv n w i).val = w.invEntry i := rfl

/-- The sum of the entries of `invTableEquiv n w` equals `w.invCount`. -/
theorem sum_invTableEquiv_eq_invCount (w : SignedPerm n) :
    (∑ i : Fin n, (invTableEquiv n w i).val) = w.invCount := by
  simp_rw [invTableEquiv_apply_val]
  exact w.sum_invEntry_eq_invCount

end InversionTable

section GeneratingFunctionAndFlagMajor

private lemma prod_fin_two_mul_eq_prod_Icc {R : Type*} [CommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∏ i : Fin n, f (2 * (i.val + 1)) = ∏ i ∈ Finset.Icc 1 n, f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Fin.prod_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Type-$B$ Mahonian generating function for `invCount` over any commutative semiring `R`:
$\sum_{w \in B_n} q^{\mathrm{inv}_B(w)} = \prod_{i=1}^n \sum_{j=0}^{2i-1} q^j$. -/
theorem sum_pow_invCount {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ w : SignedPerm n, q ^ w.invCount) =
      ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (2 * i), q ^ j := by
  calc
    (∑ w : SignedPerm n, q ^ w.invCount)
        = ∑ t : BoundedInvTable n, q ^ ∑ i : Fin n, (t i).val :=
      Fintype.sum_equiv (invTableEquiv n) _ _ fun w ↦ by rw [sum_invTableEquiv_eq_invCount]
    _ = ∑ t : BoundedInvTable n, ∏ i : Fin n, q ^ (t i).val :=
      Finset.sum_congr rfl fun t _ ↦
        (Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ (t i).val) q).symm
    _ = ∏ i : Fin n, ∑ x : Fin (2 * (n - i.val)), q ^ x.val :=
      (Fintype.prod_sum fun (i : Fin n) (x : Fin (2 * (n - i.val))) ↦ q ^ x.val).symm
    _ = ∏ i : Fin n, ∑ j ∈ Finset.range (2 * (n - i.val)), q ^ j :=
      Finset.prod_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range _ _
    _ = ∏ i : Fin n, ∑ j ∈ Finset.range (2 * (i.val + 1)), q ^ j :=
      (Fintype.prod_equiv (Fin.revPerm : Fin n ≃ Fin n) _ _ fun i ↦ by
        simp only [Fin.revPerm_apply, Fin.val_rev]; have := i.isLt
        rw [show n - (n - (i.val + 1)) = i.val + 1 by omega]).symm
    _ = ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (2 * i), q ^ j :=
      prod_fin_two_mul_eq_prod_Icc (fun d ↦ ∑ j ∈ Finset.range d, q ^ j) n

/-- Product formula for the Poincaré polynomial of `SignedPerm.coxeterSystem n`. -/
theorem poincarePolynomial_coxeterSystem (n : ℕ) :
    TauCeti.poincarePolynomial (coxeterSystem n) =
      ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (2 * i), (Polynomial.X : Polynomial ℤ) ^ j := by
  rw [TauCeti.poincarePolynomial_eq_sum]
  simp_rw [coxeterSystem_length_eq_invCount]
  exact sum_pow_invCount (Polynomial.X : Polynomial ℤ) n

/-- Product formula for the Poincaré polynomial of `SignedPerm.coxeterSystemRev n`. -/
theorem poincarePolynomial_coxeterSystemRev_eq_prod (n : ℕ) :
    TauCeti.poincarePolynomial (coxeterSystemRev n) =
      ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (2 * i), (Polynomial.X : Polynomial ℤ) ^ j := by
  rw [poincarePolynomial_coxeterSystemRev, poincarePolynomial_coxeterSystem]

/-- Generating-polynomial equidistribution of `invCount` and `flagMajor` over `SignedPerm n`
for any commutative semiring `R`. -/
theorem sum_pow_invCount_eq_sum_pow_flagMajor {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ w : SignedPerm n, q ^ w.invCount) = ∑ w : SignedPerm n, q ^ w.flagMajor := by
  rw [sum_pow_invCount, sum_pow_flagMajor]

/-- Fiberwise equidistribution of `invCount` and `flagMajor` on `SignedPerm n`: for every
`n, k : ℕ`, both statistics take the value `k` on the same number of signed permutations. -/
theorem card_filter_invCount_eq_card_filter_flagMajor (n k : ℕ) :
    (Finset.univ.filter fun w : SignedPerm n ↦ w.invCount = k).card =
      (Finset.univ.filter fun w : SignedPerm n ↦ w.flagMajor = k).card := by
  have hpoly := congrArg (fun p : Polynomial ℕ ↦ p.coeff k)
    (sum_pow_invCount_eq_sum_pow_flagMajor (Polynomial.X : Polynomial ℕ) n)
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_boole, eq_comm]
    using hpoly

/-- The initial Adin–Roichman generator `gammaGen 0` coincides with the Coxeter sign-flip
generator `flipGen 0`. -/
theorem gammaGen_zero_eq_flipGen {n : ℕ} [NeZero n] :
    gammaGen (0 : Fin n) = flipGen 0 := by
  refine eq_of_forall_signedVal fun k ↦ ?_
  rw [signedVal_flipGen]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [gammaGen_signedVal_zero, ite_eq_left rfl, Fin.val_zero]
  · rw [gammaGen_signedVal_of_gt (Fin.pos_iff_ne_zero.mpr hk), ite_eq_right hk]

/-- Recursive Coxeter factorization of Adin–Roichman generators:
`gammaGen i.succ = swapGen i * gammaGen i.castSucc`. -/
theorem gammaGen_succ_eq_swapGen_mul {n : ℕ} (i : Fin n) :
    gammaGen i.succ = swapGen (n := n + 1) i * gammaGen i.castSucc := by
  refine eq_of_forall_signedVal fun k ↦ ?_
  rw [signedVal_mul, signedVal_def (swapGen (n := n + 1) i), swapGen_sign,
    swapGen_perm_castSucc]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [gammaGen_signedVal_zero, gammaGen_sign]
    simp only [Fin.val_zero, decide_true, ↓reduceIte, gammaGen_perm_zero, Equiv.swap_apply_left,
      Fin.val_succ]; omega
  · have hkpos : 0 < k := Fin.pos_iff_ne_zero.mpr hk0
    have hkval : 0 < k.val := hkpos
    rw [gammaGen_sign, decide_eq_false hkval.ne', ite_eq_right Bool.false_ne_true, one_mul]
    rcases lt_trichotomy k i.succ with hlt | rfl | hgt
    · have hle_cast : k ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hkm1_lt : k - 1 < i.castSucc := by
        rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero hk0, Fin.val_castSucc]
        have : k.val ≤ i.val := hle_cast; omega
      rw [gammaGen_signedVal_of_pos_le hkval hlt.le, gammaGen_perm_of_pos_le hkpos hle_cast,
        Equiv.swap_apply_of_ne_of_ne hkm1_lt.ne (hkm1_lt.trans Fin.castSucc_lt_succ).ne,
        Fin.val_sub_one_of_ne_zero hk0]; omega
    · have hlt_cast : i.castSucc < i.succ := Fin.castSucc_lt_succ
      rw [gammaGen_signedVal_of_pos_le hkval le_rfl, gammaGen_perm_of_gt hlt_cast,
        Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_succ]; omega
    · have hlt_cast : i.castSucc < k := Fin.castSucc_lt_succ.trans hgt
      rw [gammaGen_signedVal_of_gt hgt, gammaGen_perm_of_gt hlt_cast,
        Equiv.swap_apply_of_ne_of_ne hlt_cast.ne' hgt.ne']

/-- When every coordinate of `w : SignedPerm n` is positive, `w.invCount` agrees with the
symmetric-group inversion count `PaperLib.Equiv.Perm.invCount w.perm`. -/
theorem invCount_eq_perm_invCount_of_forall_not_isNegative {n : ℕ} {w : SignedPerm n}
    (h : ∀ k : Fin n, ¬ w.IsNegative k) :
    w.invCount = PaperLib.Equiv.Perm.invCount w.perm := by
  rw [← sum_invEntry_eq_invCount, PaperLib.Equiv.Perm.invCount_eq_card_filter]
  have hterm : ∀ i : Fin n, w.invEntry i =
      (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card :=
    fun i ↦ invEntry_eq_of_not_isNegative (h i.rev)
  simp_rw [hterm]
  rw [Fintype.sum_equiv (Fin.revPerm : Fin n ≃ Fin n)
    (fun i ↦ (Finset.univ.filter fun j : Fin n ↦ j < i.rev ∧ w.perm i.rev < w.perm j).card)
    (fun p : Fin n ↦ (Finset.univ.filter fun j : Fin n ↦ j < p ∧ w.perm p < w.perm j).card)
    fun _ ↦ rfl]
  simp only [Finset.card_filter]; rw [Fintype.sum_prod_type_right]

end GeneratingFunctionAndFlagMajor

section Backward

variable {n : ℕ}

/-- The backward signed permutation $\overleftarrow{w}$ obtained by reversing the positions of
`w : SignedPerm n`: $\overleftarrow{w}(k) = w(n - 1 - k)$. -/
def backward {n : ℕ} (w : SignedPerm n) : SignedPerm n :=
  ⟨w.perm * Fin.revPerm, w.sign ∘ Fin.revPerm⟩

lemma backward_def (w : SignedPerm n) :
    w.backward = ⟨w.perm * Fin.revPerm, w.sign ∘ Fin.revPerm⟩ := rfl

@[simp, grind =] lemma backward_perm (w : SignedPerm n) :
    w.backward.perm = w.perm * Fin.revPerm := rfl

@[simp, grind =] lemma backward_sign (w : SignedPerm n) (k : Fin n) :
    w.backward.sign k = w.sign k.rev := rfl

@[simp, grind =] lemma signedVal_backward (w : SignedPerm n) (k : Fin n) :
    w.backward.signedVal k = w.signedVal k.rev := by
  rw [signedVal_def, signedVal_def, backward_sign, backward_perm, Equiv.Perm.mul_apply,
    Fin.revPerm_apply]

/-- Reversing a signed permutation twice recovers the original signed permutation. -/
@[simp, grind =] theorem backward_backward (w : SignedPerm n) : w.backward.backward = w :=
  SignedPerm.ext (Equiv.Perm.ext fun k ↦ by simp) (funext fun k ↦ by simp)

/-- Complementarity identity for `w.invCount` and `w.backward.invCount`:
`w.invCount + w.backward.invCount = n.choose 2 + 2 * ∑_{w.IsNegative k} |w.signedVal k|`. -/
theorem invCount_add_invCount_backward (w : SignedPerm n) :
    w.invCount + w.backward.invCount =
      n.choose 2 +
        2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ w.IsNegative k), (w.signedVal k).natAbs := by
  rw [invCount_eq_card_inversions_add_sum_natAbs w,
    invCount_eq_card_inversions_add_sum_natAbs w.backward]
  have heta : (Finset.univ.filter w.IsNegative) =
      Finset.univ.filter (fun k : Fin n ↦ w.IsNegative k) := rfl
  rw [heta]
  have hneg : ∑ k ∈ Finset.univ.filter w.backward.IsNegative, (w.backward.signedVal k).natAbs =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ w.IsNegative k), (w.signedVal k).natAbs :=
    Finset.sum_bij (fun k _ ↦ k.rev)
      (fun k hk ↦ by simpa [isNegative_iff] using hk)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun k hk ↦ ⟨k.rev, by simpa [isNegative_iff] using hk, Fin.rev_rev k⟩)
      (fun k _ ↦ by rw [signedVal_backward])
  have hback_card :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.backward.signedVal p.2 < w.backward.signedVal p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.1 < w.signedVal p.2).card :=
    Finset.card_bij (fun p _ ↦ (p.2.rev, p.1.rev))
      (fun ⟨a, b⟩ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedVal_backward,
          Fin.rev_lt_rev] at hp ⊢; exact hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ he ↦ by
        simp only [Prod.mk.injEq] at he
        exact Prod.ext (Fin.rev_injective he.2) (Fin.rev_injective he.1))
      (fun ⟨a, b⟩ hq ↦ ⟨(b.rev, a.rev), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, signedVal_backward,
          Fin.rev_lt_rev, Fin.rev_rev] at hq ⊢; exact hq, by simp⟩)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
    (fun p ↦ w.signedVal p.2 < w.signedVal p.1)
  have h2 : ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).filter
      fun p ↦ ¬ w.signedVal p.2 < w.signedVal p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ w.signedVal p.1 < w.signedVal p.2 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    refine and_congr_right fun hab ↦
      ⟨fun hle ↦ lt_of_le_of_ne hle fun he ↦ ?_, fun hlt ↦ hlt.le⟩
    have hnat := congrArg Int.natAbs he
    simp only [natAbs_signedVal] at hnat
    exact hab.ne (w.perm.injective (Fin.ext (Nat.succ.inj hnat)))
  rw [Finset.filter_filter, h2, Fintype.card_product_filter_lt, Fintype.card_fin] at hpart
  rw [hback_card, hneg]
  omega

end Backward

section InsertLast

variable {n : ℕ}

/-- Underlying permutation on `Fin (n + 1)` of `insertLast w j neg`, sending `Fin.last n ↦ j`
and `k.castSucc ↦ j.succAbove (w.perm k)`. -/
def insertLastPerm {n : ℕ} (w : SignedPerm n) (j : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases j (fun k ↦ j.succAbove (w.perm k))
  invFun y :=
    if h : y = j then Fin.last n
    else (w.perm.symm (if hlt : y < j then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by
        have hy := y.isLt; have : y.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
        have : j.val ≤ y.val := not_lt.mp hlt; omega⟩)).castSucc
  left_inv := Fin.lastCases (by simp) fun k ↦ by
    dsimp only; rw [Fin.lastCases_castSucc, dite_eq_right (Fin.succAbove_ne j (w.perm k))]
    congr 1; by_cases hlt : j.succAbove (w.perm k) < j
    · rw [dite_eq_left hlt]
      have hsa := Fin.succAbove_of_castSucc_lt j (w.perm k) ((Fin.succAbove_lt_iff j _).mp hlt)
      exact (congrArg w.perm.symm (Fin.ext (by simp [hsa]))).trans (Equiv.symm_apply_apply _ _)
    · rw [dite_eq_right hlt]
      have hsa := Fin.succAbove_of_le_castSucc j (w.perm k)
        (not_lt.mp ((Fin.succAbove_lt_iff j (w.perm k)).not.mp hlt))
      exact (congrArg w.perm.symm (Fin.ext (by simp [hsa]))).trans (Equiv.symm_apply_apply _ _)
  right_inv y := by
    dsimp only; by_cases hy : y = j
    · simp [hy]
    · rw [dite_eq_right hy, Fin.lastCases_castSucc, Equiv.apply_symm_apply]
      by_cases hlt : y < j
      · rw [dite_eq_left hlt,
          Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr (by dsimp; exact hlt))]; rfl
      · rw [dite_eq_right hlt]
        have : y.val ≠ j.val := fun hv ↦ hy (Fin.ext hv)
        have : j.val < y.val := lt_of_le_of_ne (not_lt.mp hlt) this.symm
        rw [Fin.succAbove_of_le_castSucc j _ (Fin.le_def.mpr (by dsimp; omega))]
        ext; dsimp; omega

@[simp, grind =] lemma insertLastPerm_last (w : SignedPerm n) (j : Fin (n + 1)) :
    insertLastPerm w j (Fin.last n) = j := by
  change Fin.lastCases j (fun k ↦ j.succAbove (w.perm k)) (Fin.last n) = j; simp

@[simp, grind =] lemma insertLastPerm_castSucc (w : SignedPerm n) (j : Fin (n + 1)) (k : Fin n) :
    insertLastPerm w j k.castSucc = j.succAbove (w.perm k) := by
  change Fin.lastCases j (fun k ↦ j.succAbove (w.perm k)) k.castSucc = j.succAbove (w.perm k); simp

/-- Inserting `±(j + 1)` at the last coordinate `Fin.last n` of `w : SignedPerm n`, while
embedding the remaining values `Fin n` order-preservingly into `Fin (n + 1) \ {j}` via
`j.succAbove`. -/
def insertLast {n : ℕ} (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool) :
    SignedPerm (n + 1) where
  perm := insertLastPerm w j
  sign := Fin.lastCases neg w.sign

lemma insertLast_def (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool) :
    insertLast w j neg = ⟨insertLastPerm w j, Fin.lastCases neg w.sign⟩ := rfl

@[simp, grind =] lemma insertLast_perm_last (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool) :
    (insertLast w j neg).perm (Fin.last n) = j := by rw [insertLast_def]; simp

@[simp, grind =] lemma insertLast_perm_castSucc (w : SignedPerm n) (j : Fin (n + 1))
    (neg : Bool) (k : Fin n) :
    (insertLast w j neg).perm k.castSucc = j.succAbove (w.perm k) := by rw [insertLast_def]; simp

@[simp, grind =] lemma insertLast_sign_last (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool) :
    (insertLast w j neg).sign (Fin.last n) = neg := by rw [insertLast_def]; simp

@[simp, grind =] lemma insertLast_sign_castSucc (w : SignedPerm n) (j : Fin (n + 1))
    (neg : Bool) (k : Fin n) :
    (insertLast w j neg).sign k.castSucc = w.sign k := by rw [insertLast_def]; simp

@[simp, grind =] lemma insertLast_signedVal_last (w : SignedPerm n) (j : Fin (n + 1))
    (neg : Bool) :
    (insertLast w j neg).signedVal (Fin.last n) =
      (if neg then (-1 : ℤ) else 1) * ((j.val : ℤ) + 1) := by
  rw [signedVal_def, insertLast_sign_last, insertLast_perm_last]

/-- Signed value of `insertLast w j neg` at a castSucc coordinate `k.castSucc`. -/
theorem insertLast_signedVal_castSucc (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool)
    (k : Fin n) :
    (insertLast w j neg).signedVal k.castSucc =
      (if w.sign k then (-1 : ℤ) else 1) * (((j.succAbove (w.perm k)).val : ℤ) + 1) := by
  rw [signedVal_def, insertLast_sign_castSucc, insertLast_perm_castSucc]

private lemma insertLast_injective (n : ℕ) :
    Function.Injective (fun p : SignedPerm n × Fin (n + 1) × Bool ↦
      insertLast p.1 p.2.1 p.2.2) := by
  rintro ⟨w₁, j₁, neg₁⟩ ⟨w₂, j₂, neg₂⟩ h
  have hj : j₁ = j₂ := by
    simpa only [insertLast_perm_last] using
      congrArg (fun u : SignedPerm (n + 1) ↦ u.perm (Fin.last n)) h
  have hneg : neg₁ = neg₂ := by
    simpa only [insertLast_sign_last] using
      congrArg (fun u : SignedPerm (n + 1) ↦ u.sign (Fin.last n)) h
  subst hj hneg
  refine Prod.ext (SignedPerm.ext (Equiv.Perm.ext fun k ↦ ?_) (funext fun k ↦ ?_)) rfl
  · exact Fin.succAbove_right_injective
      (by simpa only [insertLast_perm_castSucc] using
        congrArg (fun u : SignedPerm (n + 1) ↦ u.perm k.castSucc) h)
  · simpa only [insertLast_sign_castSucc] using
      congrArg (fun u : SignedPerm (n + 1) ↦ u.sign k.castSucc) h

/-- Canonical bijection `SignedPerm n × Fin (n + 1) × Bool ≃ SignedPerm (n + 1)` decomposing a
signed permutation by its last coordinate `Fin.last n`. -/
noncomputable def insertLastEquiv (n : ℕ) :
    SignedPerm n × Fin (n + 1) × Bool ≃ SignedPerm (n + 1) :=
  Equiv.ofBijective
    (fun p : SignedPerm n × Fin (n + 1) × Bool ↦ insertLast p.1 p.2.1 p.2.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨insertLast_injective n, ?_⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      SignedPerm.card_eq, SignedPerm.card_eq, Nat.factorial_succ, pow_succ]; ring

@[simp, grind =] lemma insertLastEquiv_apply (n : ℕ) (w : SignedPerm n) (j : Fin (n + 1))
    (neg : Bool) : insertLastEquiv n (w, j, neg) = insertLast w j neg := rfl

@[simp] lemma insertLastEquiv_symm_insertLast (n : ℕ) (w : SignedPerm n) (j : Fin (n + 1))
    (neg : Bool) : (insertLastEquiv n).symm (insertLast w j neg) = (w, j, neg) :=
  (insertLastEquiv n).symm_apply_apply (w, j, neg)

private lemma card_filter_insertLast_castSucc (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool)
    (k : Fin n) (R : Fin (n + 1) → Fin (n + 1) → Prop) [DecidableRel R]
    (hR : ∀ a b : Fin n, R (j.succAbove a) (j.succAbove b) ↔ R a.castSucc b.castSucc) :
    (Finset.univ.filter fun a : Fin (n + 1) ↦
      a < k.castSucc ∧ R ((insertLast w j neg).perm a)
        ((insertLast w j neg).perm k.castSucc)).card =
      (Finset.univ.filter fun a : Fin n ↦
        a < k ∧ R (w.perm a).castSucc (w.perm k).castSucc).card :=
  (Finset.card_bij (fun a _ ↦ a.castSucc)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨Fin.castSucc_lt_castSucc_iff.mpr ha.1,
        by simpa only [insertLast_perm_castSucc, hR] using ha.2⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha.1.ne_top
      simp only [insertLast_perm_castSucc, hR] at ha
      exact ⟨a', Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mp ha.1, ha.2⟩, rfl⟩)).symm

private lemma invAtPos_insertLast_castSucc (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool)
    (k : Fin n) : (insertLast w j neg).invAtPos k.castSucc = w.invAtPos k := by
  rw [invAtPos_eq, invAtPos_eq, insertLast_sign_castSucc]
  have hlt_bij := card_filter_insertLast_castSucc w j neg k (· < ·)
    (fun a b ↦ Fin.succAbove_lt_succAbove_iff.trans Fin.castSucc_lt_castSucc_iff.symm)
  have hgt_bij := card_filter_insertLast_castSucc w j neg k (fun x y ↦ y < x)
    (fun a b ↦ Fin.succAbove_lt_succAbove_iff.trans Fin.castSucc_lt_castSucc_iff.symm)
  simp only [Fin.castSucc_lt_castSucc_iff] at hlt_bij hgt_bij
  rw [hlt_bij, hgt_bij]

private lemma invAtPos_insertLast_last (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool) :
    (insertLast w j neg).invAtPos (Fin.last n) =
      if neg then (n + 1) + j.val else n - j.val := by
  let u := insertLast w j neg
  change u.invAtPos (Fin.last n) = _
  rw [invAtPos_eq, insertLast_sign_last]
  have hlt_card :
      (Finset.univ.filter fun a : Fin (n + 1) ↦
        a < Fin.last n ∧ u.perm a < u.perm (Fin.last n)).card = j.val := by
    have hbij :
        (Finset.univ.filter fun a : Fin (n + 1) ↦
          a < Fin.last n ∧ u.perm a < u.perm (Fin.last n)).card =
          (Finset.univ.filter fun y : Fin n ↦ j.succAbove y < j).card :=
      (Finset.card_bij (fun y _ ↦ (w.perm.symm y).castSucc)
        (fun y hy ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact ⟨Fin.castSucc_lt_last _, by simpa [u] using hy⟩)
        (fun _ _ _ _ h ↦ w.perm.symm.injective (Fin.castSucc_injective n h))
        (fun a ha ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha.1.ne_top
          exact ⟨w.perm a', by simpa [u] using ha.2, by simp⟩)).symm
    have hfilt : (Finset.univ.filter fun y : Fin n ↦ j.succAbove y < j) =
        Finset.univ.filter fun y : Fin n ↦ y.val < j.val := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAbove_lt_iff]; rfl
    rw [hbij, hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ j.isLt)]
  have hp := card_lt_perm_add_card_gt_perm u (Fin.last n)
  rw [Fin.val_last, hlt_card] at hp
  have hjle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  cases neg <;> simp <;> omega

/-- Inversion count shift under last-coordinate insertion `insertLast`:
`(insertLast w j neg).invCount = (if neg then (n + 1) + j.val else n - j.val) + w.invCount`. -/
theorem invCount_insertLast (w : SignedPerm n) (j : Fin (n + 1)) (neg : Bool) :
    (insertLast w j neg).invCount =
      (if neg then (n + 1) + j.val else n - j.val) + w.invCount := by
  rw [← sum_invAtPos_eq_invCount (insertLast w j neg), Fin.sum_univ_castSucc,
    invAtPos_insertLast_last]
  simp_rw [invAtPos_insertLast_castSucc]
  rw [sum_invAtPos_eq_invCount, add_comm]

end InsertLast

end SignedPerm

namespace Nat

section MahonianB

/-- The type-$B$ Mahonian number $i_B(n, k)$, counting signed permutations `w : SignedPerm n`
with `w.invCount = k`. -/
def mahonianB (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : SignedPerm n ↦ w.invCount = k).card

/-- Definitional expansion of `Nat.mahonianB`. -/
theorem mahonianB_def (n k : ℕ) :
    mahonianB n k =
      (Finset.univ.filter fun w : SignedPerm n ↦ w.invCount = k).card := rfl

/-- Balls-in-boxes interpretation of `Nat.mahonianB n k`: it counts tuples
`t : SignedPerm.BoundedInvTable n` (with entry `i` in `[0, 2 * (n - i) - 1]`) summing to `k`. -/
theorem mahonianB_eq_card_boundedInvTable (n k : ℕ) :
    mahonianB n k =
      (Finset.univ.filter fun t : SignedPerm.BoundedInvTable n ↦
        (∑ i : Fin n, (t i).val) = k).card := by
  rw [mahonianB_def]
  refine Finset.card_equiv (SignedPerm.invTableEquiv n) fun w ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SignedPerm.sum_invTableEquiv_eq_invCount]

/-- Characterization of `Nat.mahonianB` in terms of `SignedPerm.flagMajor`. -/
theorem mahonianB_eq_card_filter_flagMajor (n k : ℕ) :
    mahonianB n k =
      (Finset.univ.filter fun w : SignedPerm n ↦ w.flagMajor = k).card := by
  rw [mahonianB_def, SignedPerm.card_filter_invCount_eq_card_filter_flagMajor]

/-- For every `n : ℕ`, `mahonianB n 0 = 1` (attained uniquely at the identity `1`). -/
theorem mahonianB_zero_right (n : ℕ) : mahonianB n 0 = 1 := by
  have heq : (Finset.univ.filter fun w : SignedPerm n ↦ w.invCount = 0) = {1} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      SignedPerm.invCount_eq_zero_iff]
  rw [mahonianB_def, heq, Finset.card_singleton]

/-- Base evaluation `mahonianB 0 0 = 1`. -/
@[simp, grind =] theorem mahonianB_zero_zero : mahonianB 0 0 = 1 :=
  mahonianB_zero_right 0

/-- Boundary vanishing `mahonianB 0 (k + 1) = 0`. -/
@[simp, grind =] theorem mahonianB_zero_succ (k : ℕ) : mahonianB 0 (k + 1) = 0 := by
  rw [mahonianB_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _
  have hw : w = 1 := SignedPerm.ext (Equiv.Perm.ext fun i ↦ i.elim0) (funext fun i ↦ i.elim0)
  simp [hw]

/-- For every `n : ℕ`, `mahonianB n (n ^ 2) = 1` (attained uniquely at `longestElement n`). -/
theorem mahonianB_sq (n : ℕ) : mahonianB n (n ^ 2) = 1 := by
  have heq : (Finset.univ.filter fun w : SignedPerm n ↦ w.invCount = n ^ 2) =
      {SignedPerm.longestElement n} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨SignedPerm.eq_longestElement_of_invCount_eq_sq,
      fun h ↦ h ▸ SignedPerm.invCount_longestElement n⟩
  rw [mahonianB_def, heq, Finset.card_singleton]

/-- Vanishing of `mahonianB n k` whenever `n ^ 2 < k`. -/
theorem mahonianB_eq_zero_of_lt {n k : ℕ} (hk : n ^ 2 < k) : mahonianB n k = 0 := by
  rw [mahonianB_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun w _ hw ↦ by have hle := w.invCount_le_sq; omega

private lemma exists_tuple_sum_eq :
    ∀ (n : ℕ) (M : Fin n → ℕ) (k : ℕ), k ≤ ∑ i : Fin n, M i →
      ∃ t : ∀ i : Fin n, Fin (M i + 1), (∑ i : Fin n, (t i).val) = k := by
  intro n; induction n with
  | zero =>
    intro M k hk; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hk
    obtain rfl : k = 0 := by omega
    exact ⟨fun i ↦ i.elim0, by simp⟩
  | succ n ih =>
    intro M k hk; rw [Fin.sum_univ_succ] at hk
    by_cases hk0 : k ≤ M 0
    · refine ⟨Fin.cons ⟨k, Nat.lt_succ_of_le hk0⟩ fun _ ↦ 0, ?_⟩; rw [Fin.sum_univ_succ]; simp
    · obtain ⟨t', ht'⟩ := ih (fun i ↦ M i.succ) (k - M 0) (by omega)
      refine ⟨Fin.cons ⟨M 0, Nat.lt_succ_self _⟩ t', ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, ht']; omega

private lemma sum_two_mul_sub_one_eq_sq (n : ℕ) :
    (∑ i : Fin n, (2 * (n - i.val) - 1)) = n ^ 2 := by
  have hrev : (∑ i : Fin n, (2 * (n - i.val) - 1)) = ∑ j : Fin n, (2 * j.val + 1) :=
    (Fintype.sum_equiv (Fin.revPerm : Fin n ≃ Fin n) _ _ fun i ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; have hi := i.isLt; omega).symm
  refine hrev.trans ?_; clear hrev
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [ih]; ring

/-- Every integer `k ≤ n ^ 2` is realized as `w.invCount` for some `w : SignedPerm n`. -/
theorem _root_.SignedPerm.exists_invCount_eq {n k : ℕ} (hk : k ≤ n ^ 2) :
    ∃ w : SignedPerm n, w.invCount = k := by
  let M : Fin n → ℕ := fun i ↦ 2 * (n - i.val) - 1
  obtain ⟨t, ht⟩ := exists_tuple_sum_eq n M k (by simpa [M, sum_two_mul_sub_one_eq_sq] using hk)
  let t' : SignedPerm.BoundedInvTable n := fun i ↦ ⟨(t i).val, by
    have hi := i.isLt; have hlt := (t i).isLt; dsimp [M] at hlt; omega⟩
  refine ⟨(SignedPerm.invTableEquiv n).symm t', ?_⟩
  rw [← SignedPerm.sum_invTableEquiv_eq_invCount, Equiv.apply_symm_apply]; exact ht

/-- Positivity of `mahonianB n k` throughout its support `0 ≤ k ≤ n ^ 2`. -/
theorem mahonianB_pos_of_le_sq {n k : ℕ} (hk : k ≤ n ^ 2) : 0 < mahonianB n k := by
  obtain ⟨w, hw⟩ := SignedPerm.exists_invCount_eq hk
  exact mahonianB_def n k ▸ Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩

/-- Palindromic symmetry of type-$B$ Mahonian numbers: for $k \le n^2$,
$i_B(n, n^2 - k) = i_B(n, k)$. -/
theorem mahonianB_sub {n k : ℕ} (hk : k ≤ n ^ 2) :
    mahonianB n (n ^ 2 - k) = mahonianB n k := by
  rw [mahonianB_def, mahonianB_def]
  refine Finset.card_bij (fun w _ ↦ SignedPerm.longestElement n * w)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hw).2; rw [SignedPerm.invCount_longestElement_mul]; omega⟩)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun u hu ↦ ⟨SignedPerm.longestElement n * u,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hu).2; rw [SignedPerm.invCount_longestElement_mul]; omega⟩,
      by rw [← mul_assoc, SignedPerm.longestElement_mul_self, one_mul]⟩)

/-- Base evaluation `mahonianB 1 0 = 1`. -/
theorem mahonianB_one_zero : mahonianB 1 0 = 1 := mahonianB_zero_right 1

/-- Base evaluation `mahonianB 1 1 = 1`. -/
theorem mahonianB_one_one : mahonianB 1 1 = 1 := by simpa using mahonianB_sq 1

/-- Generating polynomial of type-$B$ Mahonian numbers over any commutative semiring `R`:
$\sum_{k = 0}^{n^2} i_B(n, k) q^k = \prod_{i = 1}^n \sum_{j = 0}^{2i - 1} q^j$. -/
theorem sum_mahonianB_mul_pow_eq_prod {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n ^ 2 + 1), (mahonianB n k : R) * q ^ k) =
      ∏ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (2 * i), q ^ j := by
  rw [← SignedPerm.sum_pow_invCount q n, ← Finset.sum_fiberwise_of_maps_to
    (fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (SignedPerm.invCount_le_sq w)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ w ∈ Finset.univ.filter (fun w : SignedPerm n ↦ w.invCount = k),
      q ^ w.invCount = q ^ k := fun _ hw ↦ by rw [(Finset.mem_filter.mp hw).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mahonianB_def]

/-- Row-sum identity for type-$B$ Mahonian numbers:
$\sum_{k = 0}^{n^2} i_B(n, k) = 2^n n!$. -/
theorem sum_mahonianB_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n ^ 2 + 1), mahonianB n k = 2 ^ n * n.factorial := by
  have h := sum_mahonianB_mul_pow_eq_prod (1 : ℕ) n
  simp only [Nat.cast_id, one_pow, mul_one, Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  refine h.trans ?_; clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, Nat.factorial_succ, pow_succ]; ring

private def insertShift (n : ℕ) (j : Fin (n + 1)) (neg : Bool) : Fin (2 * (n + 1)) :=
  ⟨if neg then (n + 1) + j.val else n - j.val, by have hj := j.isLt; cases neg <;> simp <;> omega⟩

private lemma insertShift_injective (n : ℕ) :
    Function.Injective (Function.uncurry (insertShift n)) := by
  intro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
  have hv : (if b₁ then (n + 1) + j₁.val else n - j₁.val) =
      if b₂ then (n + 1) + j₂.val else n - j₂.val := by
    simpa [insertShift] using congrArg Fin.val h
  rw [Prod.mk.injEq]
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

private noncomputable def insertShiftEquiv (n : ℕ) :
    Fin (n + 1) × Bool ≃ Fin (2 * (n + 1)) :=
  Equiv.ofBijective (Function.uncurry (insertShift n)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨insertShift_injective n, by simp [mul_comm]⟩

/-- Step recurrence for type-$B$ Mahonian numbers:
$i_B(n + 1, k) = \sum_{\substack{0 \le j < 2(n + 1) \\ j \le k}} i_B(n, k - j)$. -/
theorem mahonianB_succ_rec (n k : ℕ) :
    mahonianB (n + 1) k =
      ∑ j ∈ Finset.range (2 * (n + 1)) with j ≤ k, mahonianB n (k - j) := by
  rw [mahonianB_def, Finset.card_filter, ← (SignedPerm.insertLastEquiv n).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [show ∀ (w : SignedPerm n) (x : Fin (n + 1) × Bool),
      SignedPerm.insertLastEquiv n (w, x) = SignedPerm.insertLast w x.1 x.2 from fun _ _ ↦ rfl,
    SignedPerm.invCount_insertLast]
  have hreidx :
      (∑ x : Fin (n + 1) × Bool, ∑ w : SignedPerm n,
        if (if x.2 then (n + 1) + x.1.val else n - x.1.val) + w.invCount = k then (1 : ℕ) else 0) =
      ∑ r : Fin (2 * (n + 1)), ∑ w : SignedPerm n,
        if r.val + w.invCount = k then 1 else 0 :=
    Fintype.sum_equiv (insertShiftEquiv n) _ _ fun ⟨_, _⟩ ↦ rfl
  have hrow : ∀ r : Fin (2 * (n + 1)),
      (∑ w : SignedPerm n, if r.val + w.invCount = k then (1 : ℕ) else 0) =
        if r.val ≤ k then mahonianB n (k - r.val) else 0 := fun r ↦ by
    by_cases hr : r.val ≤ k
    · rw [ite_eq_left hr, mahonianB_def, Finset.card_filter]
      exact Finset.sum_congr rfl fun w _ ↦ by
        simp [show (r.val + w.invCount = k) ↔ (w.invCount = k - r.val) by omega]
    · rw [ite_eq_right hr]; exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right (by omega)
  rw [hreidx]; simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ k then mahonianB n (k - j) else 0),
    ← Finset.sum_filter]

/-- Longitudinal interval recurrence for type-$B$ Mahonian numbers: for $1 \le n$,
$i_B(n, k) = \sum_{j = k + 1 - 2n}^{\min(k, (n - 1)^2)} i_B(n - 1, j)$. -/
theorem mahonianB_Icc_rec {n k : ℕ} (hn : 1 ≤ n) :
    mahonianB n k =
      ∑ j ∈ Finset.Icc (k + 1 - 2 * n) (min k ((n - 1) ^ 2)), mahonianB (n - 1) j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, mahonianB_succ_rec]
  have hbij : (∑ j ∈ Finset.range (2 * (m + 1)) with j ≤ k, mahonianB m (k - j)) =
      ∑ j ∈ Finset.Icc (k + 1 - 2 * (m + 1)) k, mahonianB m j :=
    Finset.sum_bij (fun r _ ↦ k - r)
      (fun r hr ↦ by rw [Finset.mem_filter, Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
      (fun _ hr₁ _ hr₂ h ↦ by rw [Finset.mem_filter] at hr₁ hr₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨k - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  by_cases hle : k + 1 - 2 * (m + 1) ≤ min k (m ^ 2)
  · have hsub : Finset.Icc (k + 1 - 2 * (m + 1)) (min k (m ^ 2)) ⊆
        Finset.Icc (k + 1 - 2 * (m + 1)) k := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj ⊢; exact ⟨hj.1, hj.2.trans (min_le_left _ _)⟩
    refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hj hnot
    exact mahonianB_eq_zero_of_lt (by by_contra h; exact hnot ⟨hj.1, le_min hj.2 (not_lt.mp h)⟩)
  · have hm_lt : m ^ 2 < k + 1 - 2 * (m + 1) := by
      rcases min_lt_iff.mp (not_le.mp hle) with h | h <;> [omega; exact h]
    rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    exact Finset.sum_eq_zero fun j hj ↦
      mahonianB_eq_zero_of_lt (by rw [Finset.mem_Icc] at hj; omega)

/-- Integer-cutoff form of the longitudinal type-$B$ Mahonian recurrence: for $1 \le n$,
$i_B(n, k) = \sum_{j = \max(0, k - 2n + 1)}^{\min(k, (n - 1)^2)} i_B(n - 1, j)$. -/
theorem mahonianB_Icc_rec_int {n k : ℕ} (hn : 1 ≤ n) :
    mahonianB n k =
      ∑ j ∈ Finset.Icc (Int.toNat (max 0 ((k : ℤ) - 2 * n + 1))) (min k ((n - 1) ^ 2)),
        mahonianB (n - 1) j := by
  rw [show Int.toNat (max 0 ((k : ℤ) - 2 * n + 1)) = k + 1 - 2 * n by omega]
  exact mahonianB_Icc_rec hn

end MahonianB

section TotalSignedPermInversions

/-- The total type-$B$ inversion sum $\mathcal{B}_n = \sum_{w \in B_n} \mathrm{inv}_B(w)$ across
all signed permutations in `SignedPerm n`. -/
def totalSignedPermInversions (n : ℕ) : ℕ :=
  ∑ w : SignedPerm n, w.invCount

/-- Definitional expansion of `Nat.totalSignedPermInversions`. -/
theorem totalSignedPermInversions_def (n : ℕ) :
    totalSignedPermInversions n = ∑ w : SignedPerm n, w.invCount := rfl

/-- Total signed-permutation inversions at `n = 0`: `totalSignedPermInversions 0 = 0`. -/
@[simp, grind =] theorem totalSignedPermInversions_zero :
    totalSignedPermInversions 0 = 0 := by
  have hall : ∀ w : SignedPerm 0, w = 1 :=
    fun w ↦ SignedPerm.ext (Equiv.Perm.ext fun i ↦ i.elim0) (funext fun i ↦ i.elim0)
  simp [totalSignedPermInversions_def, hall]

/-- Total signed-permutation inversions at `n = 1`: `totalSignedPermInversions 1 = 1`. -/
@[simp, grind =] theorem totalSignedPermInversions_one :
    totalSignedPermInversions 1 = 1 := by
  rw [totalSignedPermInversions_def]
  have hne : (1 : SignedPerm 1) ≠ SignedPerm.longestElement 1 := fun h ↦ by
    have hs := congrArg (fun w : SignedPerm 1 ↦ w.sign 0) h
    simp [SignedPerm.longestElement_sign] at hs
  have huniv : (Finset.univ : Finset (SignedPerm 1)) = {1, SignedPerm.longestElement 1} := by
    ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hs : w.sign 0 = true
    · exact Or.inr (SignedPerm.ext (Equiv.Perm.ext fun k ↦ Subsingleton.elim _ _)
        (funext fun k ↦ by rw [Subsingleton.elim k 0, hs, SignedPerm.longestElement_sign]))
    · exact Or.inl (SignedPerm.ext (Equiv.Perm.ext fun k ↦ Subsingleton.elim _ _)
        (funext fun k ↦ by
          rw [Subsingleton.elim k 0, Bool.eq_false_iff.mpr hs, SignedPerm.one_sign]))
  rw [huniv, Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
    SignedPerm.invCount_one 1, SignedPerm.invCount_longestElement 1]
  norm_num

private lemma card_sign_true_at {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    (∑ ε : Fin n → Bool, if ε k then (1 : ℕ) else 0) = 2 ^ (n - 1) := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun ε ↦ Function.update ε k (!(ε k)), fun ε ↦ Function.update ε k (!(ε k)),
      fun ε ↦ by ext i; by_cases hi : i = k <;> simp [Function.update, hi],
      fun ε ↦ by ext i; by_cases hi : i = k <;> simp [Function.update, hi]⟩
  have hsum : (∑ ε : Fin n → Bool, ((if ε k then (1 : ℕ) else 0) + if !ε k then 1 else 0)) =
      2 ^ n := by
    calc (∑ ε : Fin n → Bool, ((if ε k then (1 : ℕ) else 0) + if !ε k then 1 else 0))
        = ∑ _ε : Fin n → Bool, (1 : ℕ) :=
          Finset.sum_congr rfl fun ε _ ↦ by cases ε k <;> simp
      _ = 2 ^ n := by simp
  have hsplit : (∑ ε : Fin n → Bool, if ε k then (1 : ℕ) else 0) +
      (∑ ε : Fin n → Bool, if !ε k then (1 : ℕ) else 0) = 2 ^ n := by
    rw [← Finset.sum_add_distrib, hsum]
  have heq : (∑ ε : Fin n → Bool, if !ε k then (1 : ℕ) else 0) =
      ∑ ε : Fin n → Bool, if ε k then (1 : ℕ) else 0 :=
    Fintype.sum_equiv flip _ _ fun ε ↦ by simp [flip, Function.update]
  rw [heq, ← two_mul, show 2 ^ n = 2 * 2 ^ (n - 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_comm]] at hsplit
  omega

private lemma two_mul_sum_fin_succ (n : ℕ) :
    2 * ∑ y : Fin n, (y.val + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [mul_add, ih]; ring

/-- Closed-form formula for the total type-$B$ inversion sum: for $1 \le n$,
$\mathcal{B}_n = 2^{n - 1} n^2 n!$. -/
theorem totalSignedPermInversions_eq {n : ℕ} (hn : 1 ≤ n) :
    totalSignedPermInversions n = 2 ^ (n - 1) * n ^ 2 * n.factorial := by
  let backEquiv : SignedPerm n ≃ SignedPerm n :=
    ⟨SignedPerm.backward, SignedPerm.backward,
      SignedPerm.backward_backward, SignedPerm.backward_backward⟩
  have hback : totalSignedPermInversions n = ∑ w : SignedPerm n, w.backward.invCount :=
    (Fintype.sum_equiv backEquiv _ _ fun _ ↦ rfl).symm
  have hneg_sum :
      (∑ w : SignedPerm n,
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ w.IsNegative k), (w.signedVal k).natAbs) =
      2 ^ (n - 1) * n.factorial * ∑ y : Fin n, (y.val + 1) := by
    have hrewrite :
        (∑ w : SignedPerm n,
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ w.IsNegative k), (w.signedVal k).natAbs) =
        ∑ w : SignedPerm n, ∑ k : Fin n, if w.sign k then (w.perm k).val + 1 else 0 :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext k; simp [SignedPerm.isNegative_iff])
          fun k _ ↦ SignedPerm.natAbs_signedVal w k
    rw [hrewrite, Finset.sum_comm]
    have hinner : ∀ k : Fin n,
        (∑ w : SignedPerm n, if w.sign k then (w.perm k).val + 1 else 0) =
          2 ^ (n - 1) * ∑ σ : Equiv.Perm (Fin n), ((σ k).val + 1) := fun k ↦ by
      rw [← (SignedPerm.equivProd n).symm.sum_comp, Fintype.sum_prod_type]
      simp only [SignedPerm.equivProd_symm_apply]
      calc (∑ σ : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool, if ε k then (σ k).val + 1 else 0)
          = ∑ σ : Equiv.Perm (Fin n),
              ((σ k).val + 1) * ∑ ε : Fin n → Bool, (if ε k then 1 else 0) :=
            Finset.sum_congr rfl fun σ _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ε _ ↦ by split_ifs <;> simp
        _ = 2 ^ (n - 1) * ∑ σ : Equiv.Perm (Fin n), ((σ k).val + 1) := by
            simp_rw [card_sign_true_at hn k, ← Finset.sum_mul, mul_comm]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [fun σ : Equiv.Perm (Fin n) ↦
        (Fintype.sum_equiv σ _ (fun y : Fin n ↦ y.val + 1) fun _ ↦ rfl),
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    ring
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_comm]
  have hdouble : 2 * totalSignedPermInversions n = 2 * (2 ^ (n - 1) * n ^ 2 * n.factorial) := by
    calc 2 * totalSignedPermInversions n
        = ∑ w : SignedPerm n, (w.invCount + w.backward.invCount) := by
          rw [two_mul]; nth_rw 1 [totalSignedPermInversions_def]; rw [hback, Finset.sum_add_distrib]
      _ = ∑ w : SignedPerm n, (n.choose 2 +
            2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ w.IsNegative k),
              (w.signedVal k).natAbs) :=
          Finset.sum_congr rfl fun w _ ↦ SignedPerm.invCount_add_invCount_backward w
      _ = 2 ^ (n - 1) * n.factorial * (2 * n.choose 2 + 2 * ∑ y : Fin n, (y.val + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, SignedPerm.card_eq,
            smul_eq_mul, ← Finset.mul_sum, hneg_sum, h2pow]; ring
      _ = 2 ^ (n - 1) * n.factorial * (n * (n - 1) + n * (n + 1)) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd,
            two_mul_sum_fin_succ n]
      _ = 2 * (2 ^ (n - 1) * n ^ 2 * n.factorial) := by
          have hsq : n * (n - 1) + n * (n + 1) = 2 * n ^ 2 := by zify [hn]; ring
          rw [hsq]; ring
  omega

/-- Step recurrence for the total type-$B$ inversion sum: for $1 \le n$,
$\mathcal{B}_{n + 1} = 2^n (n + 1)! (2(n + 1) - 1) + 2(n + 1) \mathcal{B}_n$. -/
theorem totalSignedPermInversions_succ_rec {n : ℕ} (hn : 1 ≤ n) :
    totalSignedPermInversions (n + 1) =
      2 ^ n * (n + 1).factorial * (2 * (n + 1) - 1) +
        2 * (n + 1) * totalSignedPermInversions n := by
  rw [totalSignedPermInversions_eq (Nat.le_succ_of_le hn), totalSignedPermInversions_eq hn,
    show n.succ - 1 = n from rfl, show n.succ = n + 1 from rfl,
    show 2 ^ n = 2 * 2 ^ (n - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_comm],
    Nat.factorial_succ, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
  ring

/-- Moment expansion of `Nat.totalSignedPermInversions` in terms of `Nat.mahonianB`:
$\mathcal{B}_n = \sum_{k = 0}^{n^2} k \cdot i_B(n, k)$. -/
theorem totalSignedPermInversions_eq_sum_mahonianB (n : ℕ) :
    totalSignedPermInversions n = ∑ k ∈ Finset.range (n ^ 2 + 1), k * mahonianB n k := by
  rw [totalSignedPermInversions_def, ← Finset.sum_fiberwise_of_maps_to
    (fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (SignedPerm.invCount_le_sq w)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ w ∈ Finset.univ.filter (fun w : SignedPerm n ↦ w.invCount = k),
      w.invCount = k := fun _ hw ↦ (Finset.mem_filter.mp hw).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, mahonianB_def]

end TotalSignedPermInversions

section Witnesses

/-- Concrete `SignedPerm 2` Mahonian and total-inversion witnesses: `mahonianB 2 2 = 2` and
`totalSignedPermInversions 2 = 16`. -/
theorem mahonianB_finTwo_witness :
    mahonianB 2 2 = 2 ∧ totalSignedPermInversions 2 = 16 := by
  refine ⟨?_, by rw [totalSignedPermInversions_eq (by decide)]; norm_num⟩
  rw [mahonianB_Icc_rec (n := 2) (k := 2) (by decide)]
  rw [show Finset.Icc (2 + 1 - 2 * 2) (min 2 ((2 - 1) ^ 2)) = {0, 1} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, mahonianB_one_zero, mahonianB_one_one]

/-- Concrete `SignedPerm 3` Mahonian and total-inversion witnesses: `mahonianB 3 4 = 8` and
`totalSignedPermInversions 3 = 216`. -/
theorem mahonianB_finThree_witness :
    mahonianB 3 4 = 8 ∧ totalSignedPermInversions 3 = 216 := by
  refine ⟨?_, ?_⟩
  · have hm21 : mahonianB 2 1 = 2 := by
      rw [mahonianB_Icc_rec (n := 2) (k := 1) (by decide)]
      have hIcc : Finset.Icc (1 + 1 - 2 * 2) (min 1 ((2 - 1) ^ 2)) = {0, 1} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton,
        mahonianB_one_zero, mahonianB_one_one]
    have hm23 : mahonianB 2 3 = 2 := by
      have h := mahonianB_sub (n := 2) (k := 1) (by decide)
      rw [show 2 ^ 2 - 1 = 3 by decide, hm21] at h; exact h.symm
    rw [mahonianB_Icc_rec (n := 3) (k := 4) (by decide)]
    have hIcc : Finset.Icc (4 + 1 - 2 * 3) (min 4 ((3 - 1) ^ 2)) = {0, 1, 2, 3, 4} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      mahonianB_zero_right 2, hm21, mahonianB_finTwo_witness.1, hm23,
      show mahonianB 2 4 = 1 by simpa using mahonianB_sq 2]
    norm_num
  · rw [totalSignedPermInversions_eq (by decide)]; decide

end Witnesses

end Nat

namespace SignedPerm

section InversionWitnesses

/-- Concrete `SignedPerm 2` inversion-table and backward-permutation witness on
`w = flipGen 0 * swapGen 0`: `w.invEntry 0 = 2`, `w.invEntry 1 = 0`, `w.invCount = 2`, and
`w.backward.invCount = 1`. -/
theorem invEntry_backward_witness_finTwo :
    let w : SignedPerm 2 := flipGen 0 * swapGen 0
    w.invEntry 0 = 2 ∧ w.invEntry 1 = 0 ∧ w.invCount = 2 ∧ w.backward.invCount = 1 := by
  decide

/-- Concrete `SignedPerm 3` insertion witness: inserting `-2` at `Fin.last 2` into
`flipGen 0 * swapGen 0` yields `invCount = (2 + 1 + 1) + 2 = 6`. -/
theorem insertLast_witness_finThree :
    (insertLast (flipGen (0 : Fin 2) * swapGen 0) 1 true).invCount = 6 := by
  rw [invCount_insertLast, invCount_flipGen_mul_swapGen_finTwo]
  decide

end InversionWitnesses

end SignedPerm
