module

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.Combinatorics.SignedPermutation.Coxeter

import TauCeti.GroupTheory.Perm.Basic

/-!
# Double-Alphabet Representation and Word Inversions for Signed Permutations

This module develops the centrosymmetric double-alphabet representation
`SignedPerm.toPermDouble n : SignedPerm n →* Equiv.Perm (Fin (2 * n))` on the signed alphabet
`{-n, ..., -1, +1, ..., +n} ≃ Fin (2 * n)`, together with type-$B$ reflections, double-alphabet
word inversions, descent and length characterizations, and the longest element bridge for
`SignedPerm.coxeterSystem n`.

## Main declarations

* `SignedPerm.posIdx`, `SignedPerm.negIdx`, `SignedPerm.posIdx_def`, `SignedPerm.negIdx_def`,
  `SignedPerm.val_posIdx`, `SignedPerm.val_negIdx`, `SignedPerm.rev_posIdx`,
  `SignedPerm.rev_negIdx`, `SignedPerm.negIdx_lt_posIdx`, `SignedPerm.posIdx_ne_negIdx`,
  `SignedPerm.negIdx_ne_posIdx`, `SignedPerm.posIdx_lt_posIdx_iff`,
  `SignedPerm.negIdx_lt_negIdx_iff`, `SignedPerm.posIdx_inj`, `SignedPerm.negIdx_inj`,
  `SignedPerm.posIdx_injective`, `SignedPerm.negIdx_injective`, `SignedPerm.rev_ne_self`,
  `SignedPerm.eq_posIdx_or_negIdx`: double-alphabet indices `posIdx` (`+(j + 1)`) and `negIdx`
  (`-(j + 1)`) in `Fin (2 * n)` and their order/involution identities under `Fin.rev`.
* `SignedPerm.toPermDouble`, `SignedPerm.toPermDouble_posIdx`, `SignedPerm.toPermDouble_negIdx`,
  `SignedPerm.toPermDouble_rev`, `SignedPerm.toPermDouble_injective`, `SignedPerm.ofPermDouble`,
  `SignedPerm.ofPermDouble_def`, `SignedPerm.toPermDouble_ofPermDouble`,
  `SignedPerm.ofPermDouble_toPermDouble`, `SignedPerm.mem_range_toPermDouble_iff`,
  `SignedPerm.toPermDouble_posIdx_lt_iff`, `SignedPerm.val_toPermDouble_posIdx_lt_iff`,
  `SignedPerm.toPermDouble_coxeterSimple`: centrosymmetric embedding into
  `Equiv.Perm (Fin (2 * n))`, inverse construction on `Fin.rev`-commuting permutations, and
  compatibility with `signedVal` and `coxeterSimple`.
* `SignedPerm.typeBReflection`, `SignedPerm.typeBReflection_def`,
  `SignedPerm.toPermDouble_typeBReflection_of_eq_rev`,
  `SignedPerm.toPermDouble_typeBReflection_of_ne_rev`, `SignedPerm.typeBReflection_mul_self`,
  `SignedPerm.typeBReflection_rev_eq`, `SignedPerm.typeBReflection_eq_iff`,
  `SignedPerm.isReflection_typeBReflection`, `SignedPerm.isReflection_iff_exists_typeBReflection`:
  type-$B$ reflections parameterized by pairs `a < b` in `Fin (2 * n)`.
* `SignedPerm.wordInvs`, `SignedPerm.wordInvs_def`, `SignedPerm.mem_wordInvs`,
  `SignedPerm.wordInvs_one`, `SignedPerm.typeBReflection_mem_leftInversions_iff`,
  `SignedPerm.bipartition_iff_wordInvs`: double-alphabet word inversion sets, left reflection
  inversions of `SignedPerm.coxeterSystem n`, and bipartition equivalence.
* `SignedPerm.isRightDescent_coxeterSystem_last_iff_toPermDouble`,
  `SignedPerm.isRightDescent_coxeterSystem_last_iff_signedVal`,
  `SignedPerm.isRightDescent_coxeterSystem_last_iff`,
  `SignedPerm.isRightDescent_coxeterSystem_lt_iff`,
  `SignedPerm.isRightDescent_coxeterSystem_lt_iff_signedVal`,
  `SignedPerm.isLeftDescent_coxeterSystem_last_iff_toPermDouble`,
  `SignedPerm.isLeftDescent_coxeterSystem_last_iff`,
  `SignedPerm.isLeftDescent_coxeterSystem_lt_iff`,
  `SignedPerm.coxeterSystem_length_eq_card_doubleAlphabet`,
  `SignedPerm.toPermDouble_longestElement`, `SignedPerm.toPermDouble_mul_longestElement`,
  `SignedPerm.isLongest_longestElement`, `SignedPerm.coxeterSystem_longestElement_eq`: descent,
  length, and longest-element bridges for `SignedPerm.coxeterSystem n`.
* `SignedPerm.exists_doubleAlphabet_witness_finTwo`,
  `SignedPerm.exists_doubleAlphabet_witness_finThree`: concrete double-alphabet witnesses on
  `SignedPerm 2` and `SignedPerm 3`.
-/

public section

namespace SignedPerm

/-! ### Double-alphabet indices and centrosymmetric embedding -/

section DoubleAlphabetEmbedding

variable {n : ℕ}

/-- Canonical positive-letter index in `Fin (2 * n)` representing `+(j + 1)` for `j : Fin n`. -/
def posIdx (j : Fin n) : Fin (2 * n) := ⟨n + j.val, by omega⟩

/-- Canonical negative-letter index in `Fin (2 * n)` representing `-(j + 1)` for `j : Fin n`. -/
def negIdx (j : Fin n) : Fin (2 * n) := ⟨n - 1 - j.val, by omega⟩

/-- Definitional unfolding of `SignedPerm.posIdx`. -/
lemma posIdx_def (j : Fin n) : (posIdx j : Fin (2 * n)) = ⟨n + j.val, by omega⟩ := (rfl)

/-- Definitional unfolding of `SignedPerm.negIdx`. -/
lemma negIdx_def (j : Fin n) : (negIdx j : Fin (2 * n)) = ⟨n - 1 - j.val, by omega⟩ := (rfl)

@[simp, grind =] lemma val_posIdx (j : Fin n) : (posIdx j).val = n + j.val := (rfl)

@[simp, grind =] lemma val_negIdx (j : Fin n) : (negIdx j).val = n - 1 - j.val := (rfl)

@[simp, grind =] lemma rev_posIdx (j : Fin n) : Fin.rev (posIdx j) = negIdx j :=
  Fin.ext (by simp only [Fin.val_rev, val_posIdx, val_negIdx]; omega)

@[simp, grind =] lemma rev_negIdx (j : Fin n) : Fin.rev (negIdx j) = posIdx j :=
  Fin.ext (by simp only [Fin.val_rev, val_negIdx, val_posIdx]; omega)

/-- Every negative index lies strictly below every positive index. -/
@[simp] theorem negIdx_lt_posIdx (j k : Fin n) : negIdx j < posIdx k := by
  rw [Fin.lt_def, val_negIdx, val_posIdx]; omega

/-- Every positive index is distinct from every negative index. -/
@[simp] theorem posIdx_ne_negIdx (j k : Fin n) : posIdx j ≠ negIdx k := (negIdx_lt_posIdx k j).ne'

/-- Every negative index is distinct from every positive index. -/
@[simp] theorem negIdx_ne_posIdx (j k : Fin n) : negIdx j ≠ posIdx k := (negIdx_lt_posIdx j k).ne

@[simp] lemma posIdx_lt_posIdx_iff {j k : Fin n} : posIdx j < posIdx k ↔ j < k := by
  simp only [Fin.lt_def, val_posIdx]; omega

@[simp] lemma negIdx_lt_negIdx_iff {j k : Fin n} : negIdx j < negIdx k ↔ k < j := by
  simp only [Fin.lt_def, val_negIdx]; omega

@[simp] lemma posIdx_inj {j k : Fin n} : posIdx j = posIdx k ↔ j = k := by
  simp only [Fin.ext_iff, val_posIdx]; omega

@[simp] lemma negIdx_inj {j k : Fin n} : negIdx j = negIdx k ↔ j = k := by
  simp only [Fin.ext_iff, val_negIdx]; omega

/-- Injectivity of `SignedPerm.posIdx`. -/
lemma posIdx_injective (n : ℕ) : Function.Injective (posIdx (n := n)) :=
  fun _ _ h ↦ posIdx_inj.mp h

/-- Injectivity of `SignedPerm.negIdx`. -/
lemma negIdx_injective (n : ℕ) : Function.Injective (negIdx (n := n)) :=
  fun _ _ h ↦ negIdx_inj.mp h

/-- Order reversal `Fin.rev` on `Fin (2 * n)` has no fixed points. -/
@[simp] theorem rev_ne_self (x : Fin (2 * n)) : Fin.rev x ≠ x := by
  intro h; have hv := congrArg Fin.val h; rw [Fin.val_rev] at hv; omega

private def absIdx (x : Fin (2 * n)) : Fin n :=
  if _h : x.val < n then ⟨n - 1 - x.val, by omega⟩ else ⟨x.val - n, by omega⟩

@[simp] private lemma absIdx_posIdx (j : Fin n) : absIdx (posIdx j) = j := by
  have h : ¬ n + j.val < n := by omega
  exact Fin.ext (by simp only [absIdx, val_posIdx, h, ↓reduceDIte]; omega)

@[simp] private lemma absIdx_negIdx (j : Fin n) : absIdx (negIdx j) = j := by
  have hj := j.isLt; have h : n - 1 - j.val < n := by omega
  exact Fin.ext (by simp only [absIdx, val_negIdx, h, ↓reduceDIte]; omega)

@[simp] private lemma absIdx_rev (x : Fin (2 * n)) : absIdx (Fin.rev x) = absIdx x := by
  apply Fin.ext; simp only [absIdx, Fin.val_rev]; split_ifs <;> dsimp only <;> omega

/-- Every element of `Fin (2 * n)` is either `posIdx j` (when `n ≤ x.val`) or `negIdx j` (when
`x.val < n`). -/
theorem eq_posIdx_or_negIdx (x : Fin (2 * n)) :
    (∃ j : Fin n, x = posIdx j) ∨ (∃ j : Fin n, x = negIdx j) := by
  by_cases hx : x.val < n
  · exact Or.inr ⟨⟨n - 1 - x.val, by omega⟩, Fin.ext (by rw [val_negIdx]; dsimp; omega)⟩
  · exact Or.inl ⟨⟨x.val - n, by omega⟩, Fin.ext (by rw [val_posIdx]; dsimp; omega)⟩

private lemma absIdx_eq_iff {x y : Fin (2 * n)} : absIdx x = absIdx y ↔ x = y ∨ x = Fin.rev y := by
  rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases eq_posIdx_or_negIdx y with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp

private lemma absIdx_posIdx_or_negIdx (x : Fin (2 * n)) :
    (if x.val < n then negIdx (absIdx x) else posIdx (absIdx x)) = x := by
  rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h : ¬ (posIdx j).val < n := by rw [val_posIdx]; omega
    simp only [h, ↓reduceIte, absIdx_posIdx]
  · have h : (negIdx j).val < n := by rw [val_negIdx]; omega
    simp only [h, ↓reduceIte, absIdx_negIdx]

private lemma posIdx_absIdx_eq (z : Fin (2 * n)) :
    posIdx (absIdx z) = z ∨ posIdx (absIdx z) = Fin.rev z := by
  rcases eq_posIdx_or_negIdx z with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp

private def toPermDoubleFun (w : SignedPerm n) (x : Fin (2 * n)) : Fin (2 * n) :=
  let j := absIdx x
  if x.val < n then (if w.sign j then posIdx (w.perm j) else negIdx (w.perm j))
  else (if w.sign j then negIdx (w.perm j) else posIdx (w.perm j))

private lemma toPermDoubleFun_posIdx (w : SignedPerm n) (j : Fin n) :
    toPermDoubleFun w (posIdx j) = if w.sign j then negIdx (w.perm j) else posIdx (w.perm j) := by
  have hlt : ¬ (posIdx j).val < n := by rw [val_posIdx]; omega
  simp only [toPermDoubleFun, hlt, ↓reduceIte, absIdx_posIdx]

private lemma toPermDoubleFun_negIdx (w : SignedPerm n) (j : Fin n) :
    toPermDoubleFun w (negIdx j) = if w.sign j then posIdx (w.perm j) else negIdx (w.perm j) := by
  have hlt : (negIdx j).val < n := by rw [val_negIdx]; omega
  simp only [toPermDoubleFun, hlt, ↓reduceIte, absIdx_negIdx]

private lemma toPermDoubleFun_mul (a b : SignedPerm n) (x : Fin (2 * n)) :
    toPermDoubleFun (a * b) x = toPermDoubleFun a (toPermDoubleFun b x) := by
  rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    cases ha : a.sign (b.perm j) <;> cases hb : b.sign j <;>
    simp [toPermDoubleFun_posIdx, toPermDoubleFun_negIdx, ha, hb]

private lemma toPermDoubleFun_one (x : Fin (2 * n)) : toPermDoubleFun (1 : SignedPerm n) x = x := by
  rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [toPermDoubleFun_posIdx, toPermDoubleFun_negIdx]

/-- Canonical embedding of `SignedPerm n` as centrosymmetric permutations of `Fin (2 * n)`
commuting with `Fin.rev`. -/
def toPermDouble (n : ℕ) : SignedPerm n →* Equiv.Perm (Fin (2 * n)) where
  toFun w :=
    { toFun := toPermDoubleFun w
      invFun := toPermDoubleFun w⁻¹
      left_inv x := by rw [← toPermDoubleFun_mul, inv_mul_cancel, toPermDoubleFun_one]
      right_inv x := by rw [← toPermDoubleFun_mul, mul_inv_cancel, toPermDoubleFun_one] }
  map_one' := Equiv.Perm.ext toPermDoubleFun_one
  map_mul' a b := Equiv.Perm.ext (toPermDoubleFun_mul a b)

@[simp, grind =] lemma toPermDouble_posIdx (w : SignedPerm n) (j : Fin n) :
    toPermDouble n w (posIdx j) = if w.sign j then negIdx (w.perm j) else posIdx (w.perm j) :=
  toPermDoubleFun_posIdx w j

@[simp, grind =] lemma toPermDouble_negIdx (w : SignedPerm n) (j : Fin n) :
    toPermDouble n w (negIdx j) = if w.sign j then posIdx (w.perm j) else negIdx (w.perm j) :=
  toPermDoubleFun_negIdx w j

/-- Every permutation in the image of `toPermDouble n` commutes with `Fin.rev`. -/
@[simp] theorem toPermDouble_rev (w : SignedPerm n) (x : Fin (2 * n)) :
    toPermDouble n w (Fin.rev x) = Fin.rev (toPermDouble n w x) := by
  rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> cases hs : w.sign j <;> simp [hs]

/-- The double-alphabet embedding `toPermDouble n` is injective. -/
theorem toPermDouble_injective (n : ℕ) : Function.Injective (toPermDouble n) := by
  intro a b hab
  refine SignedPerm.ext (Equiv.Perm.ext fun j ↦ ?_) (funext fun j ↦ ?_)
  · have hj := congrArg (fun σ : Equiv.Perm (Fin (2 * n)) ↦ absIdx (σ (posIdx j))) hab
    rw [toPermDouble_posIdx, toPermDouble_posIdx] at hj
    cases ha : a.sign j <;> cases hb : b.sign j <;> simp_all
  · have hj := congrArg (fun σ : Equiv.Perm (Fin (2 * n)) ↦ decide ((σ (posIdx j)).val < n)) hab
    have hdec : ∀ w : SignedPerm n, decide ((toPermDouble n w (posIdx j)).val < n) = w.sign j :=
      fun w ↦ by
        have := j.pos
        cases hs : w.sign j <;> simp only [toPermDouble_posIdx, hs, Bool.false_eq_true, ↓reduceIte]
        · exact decide_eq_false (by rw [val_posIdx]; omega)
        · exact decide_eq_true (by rw [val_negIdx]; omega)
    simpa only [hdec] using hj

private lemma rev_symm_of_rev {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : ∀ x, σ (Fin.rev x) = Fin.rev (σ x)) (x : Fin (2 * n)) :
    σ.symm (Fin.rev x) = Fin.rev (σ.symm x) :=
  σ.injective (by rw [Equiv.apply_symm_apply, hσ, Equiv.apply_symm_apply])

/-- Explicit inverse to `toPermDouble n` for any centrosymmetric permutation `σ` of
`Fin (2 * n)`. -/
def ofPermDouble (σ : Equiv.Perm (Fin (2 * n)))
    (hσ : ∀ x, σ (Fin.rev x) = Fin.rev (σ x)) : SignedPerm n where
  perm :=
    { toFun := fun j ↦ absIdx (σ (posIdx j))
      invFun := fun k ↦ absIdx (σ.symm (posIdx k))
      left_inv := fun j ↦ by
        dsimp only; rcases posIdx_absIdx_eq (σ (posIdx j)) with hm | hm
        · rw [hm, Equiv.symm_apply_apply, absIdx_posIdx]
        · rw [hm, rev_symm_of_rev hσ, Equiv.symm_apply_apply, absIdx_rev, absIdx_posIdx]
      right_inv := fun k ↦ by
        dsimp only; rcases posIdx_absIdx_eq (σ.symm (posIdx k)) with hm | hm
        · rw [hm, Equiv.apply_symm_apply, absIdx_posIdx]
        · rw [hm, hσ, Equiv.apply_symm_apply, absIdx_rev, absIdx_posIdx] }
  sign := fun j ↦ decide ((σ (posIdx j)).val < n)

/-- Definitional sign formula for `SignedPerm.ofPermDouble`. -/
lemma ofPermDouble_def (σ : Equiv.Perm (Fin (2 * n))) (hσ : ∀ x, σ (Fin.rev x) = Fin.rev (σ x)) :
    (ofPermDouble σ hσ).sign = fun j ↦ decide ((σ (posIdx j)).val < n) := (rfl)

/-- Applying `toPermDouble n` after `ofPermDouble` recovers `σ`. -/
@[simp] theorem toPermDouble_ofPermDouble (σ : Equiv.Perm (Fin (2 * n)))
    (hσ : ∀ x, σ (Fin.rev x) = Fin.rev (σ x)) : toPermDouble n (ofPermDouble σ hσ) = σ := by
  ext x
  have hpos : ∀ j : Fin n, toPermDouble n (ofPermDouble σ hσ) (posIdx j) = σ (posIdx j) := by
    intro j; rw [toPermDouble_posIdx]
    change (if decide ((σ (posIdx j)).val < n) then negIdx (absIdx (σ (posIdx j)))
      else posIdx (absIdx (σ (posIdx j)))) = σ (posIdx j)
    simpa only [decide_eq_true_eq] using absIdx_posIdx_or_negIdx (σ (posIdx j))
  rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact congrArg Fin.val (hpos j)
  · rw [← rev_posIdx j, toPermDouble_rev, hpos j, hσ]

/-- Applying `ofPermDouble` after `toPermDouble n` recovers `w`. -/
@[simp] theorem ofPermDouble_toPermDouble (w : SignedPerm n) :
    ofPermDouble (toPermDouble n w) (toPermDouble_rev w) = w :=
  toPermDouble_injective n (toPermDouble_ofPermDouble _ _)

/-- A permutation of `Fin (2 * n)` lies in the range of `toPermDouble n` if and only if it
commutes with `Fin.rev`. -/
theorem mem_range_toPermDouble_iff {σ : Equiv.Perm (Fin (2 * n))} :
    σ ∈ (toPermDouble n).range ↔ ∀ x, σ (Fin.rev x) = Fin.rev (σ x) :=
  ⟨fun ⟨w, hw⟩ x ↦ hw ▸ toPermDouble_rev w x,
   fun hσ ↦ ⟨ofPermDouble σ hσ, toPermDouble_ofPermDouble σ hσ⟩⟩

/-- Order compatibility of `toPermDouble n w` on positive indices with `w.signedVal`. -/
theorem toPermDouble_posIdx_lt_iff (w : SignedPerm n) (j k : Fin n) :
    toPermDouble n w (posIdx j) < toPermDouble n w (posIdx k) ↔ w.signedVal j < w.signedVal k := by
  rw [toPermDouble_posIdx, toPermDouble_posIdx, signedVal_def, signedVal_def]
  have := (w.perm j).isLt; have := (w.perm k).isLt
  cases w.sign j <;> cases w.sign k <;>
    simp only [Bool.false_eq_true, ↓reduceIte, val_posIdx, val_negIdx, one_mul, neg_one_mul,
      Fin.lt_def] <;> omega

/-- A positive index `posIdx j` maps below `n` under `toPermDouble n w` if and only if
`w.signedVal j < 0`. -/
theorem val_toPermDouble_posIdx_lt_iff (w : SignedPerm n) (j : Fin n) :
    (toPermDouble n w (posIdx j)).val < n ↔ w.signedVal j < 0 := by
  rw [toPermDouble_posIdx, signedVal_def]
  cases w.sign j <;>
    simp only [Bool.false_eq_true, ↓reduceIte, val_posIdx, val_negIdx, one_mul, neg_one_mul] <;>
    omega

private lemma posIdx_lt_rev_iff (y : Fin (2 * n)) : y < Fin.rev y ↔ y.val < n := by
  rw [Fin.lt_def, Fin.val_rev]; omega

private lemma toPermDouble_flipGen_zero (m : ℕ) :
    toPermDouble (m + 1) (flipGen 0) = Equiv.swap (negIdx (0 : Fin (m + 1))) (posIdx 0) := by
  ext x
  rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> by_cases hj : j = 0
  · subst hj; simp
  · simp [hj, Equiv.swap_apply_of_ne_of_ne (posIdx_ne_negIdx _ _) (posIdx_inj.ne.mpr hj)]
  · subst hj; simp
  · simp [hj, Equiv.swap_apply_of_ne_of_ne (negIdx_inj.ne.mpr hj) (negIdx_ne_posIdx _ _)]

private lemma toPermDouble_swapGen (r : Fin (n - 1)) :
    toPermDouble n (swapGen r) =
      Equiv.swap (negIdx ⟨r.val, by omega⟩) (negIdx ⟨r.val + 1, by omega⟩) *
        Equiv.swap (posIdx ⟨r.val, by omega⟩) (posIdx ⟨r.val + 1, by omega⟩) := by
  ext x
  set r₀ : Fin n := ⟨r.val, by omega⟩; set r₁ : Fin n := ⟨r.val + 1, by omega⟩
  rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [toPermDouble_posIdx, swapGen_sign, Bool.false_eq_true, ↓reduceIte, swapGen_perm,
      Equiv.Perm.mul_apply]
    have hsw : Equiv.swap (posIdx r₀) (posIdx r₁) (posIdx j) = posIdx (Equiv.swap r₀ r₁ j) := by
      simp only [Equiv.swap_apply_def, posIdx_inj]; split_ifs <;> rfl
    rw [hsw, Equiv.swap_apply_of_ne_of_ne (posIdx_ne_negIdx _ _) (posIdx_ne_negIdx _ _)]
  · simp only [toPermDouble_negIdx, swapGen_sign, Bool.false_eq_true, ↓reduceIte, swapGen_perm,
      Equiv.Perm.mul_apply]
    have hsw : Equiv.swap (negIdx r₀) (negIdx r₁) (negIdx j) = negIdx (Equiv.swap r₀ r₁ j) := by
      simp only [Equiv.swap_apply_def, negIdx_inj]; split_ifs <;> rfl
    rw [Equiv.swap_apply_of_ne_of_ne (negIdx_ne_posIdx _ _) (negIdx_ne_posIdx _ _), hsw]

private def genPairFst (i : Fin n) : Fin (2 * n) :=
  if _h : i.val = n - 1 then negIdx ⟨0, by omega⟩ else posIdx ⟨n - 2 - i.val, by omega⟩

private def genPairSnd (i : Fin n) : Fin (2 * n) :=
  if _h : i.val = n - 1 then posIdx ⟨0, by omega⟩ else posIdx ⟨n - 1 - i.val, by omega⟩

private lemma genPairFst_last {i : Fin n} (hi : i.val = n - 1) :
    genPairFst i = negIdx ⟨0, by omega⟩ := by simp only [genPairFst, hi, ↓reduceDIte]

private lemma genPairSnd_last {i : Fin n} (hi : i.val = n - 1) :
    genPairSnd i = posIdx ⟨0, by omega⟩ := by simp only [genPairSnd, hi, ↓reduceDIte]

private lemma genPairFst_lt {i : Fin n} (hi : i.val < n - 1) :
    genPairFst i = posIdx ⟨n - 2 - i.val, by omega⟩ := by
  have hne : i.val ≠ n - 1 := by omega
  simp only [genPairFst, hne, ↓reduceDIte]

private lemma genPairSnd_lt {i : Fin n} (hi : i.val < n - 1) :
    genPairSnd i = posIdx ⟨n - 1 - i.val, by omega⟩ := by
  have hne : i.val ≠ n - 1 := by omega
  simp only [genPairSnd, hne, ↓reduceDIte]

private lemma genPairFst_lt_genPairSnd (i : Fin n) : genPairFst i < genPairSnd i := by
  by_cases hi : i.val = n - 1
  · rw [genPairFst_last hi, genPairSnd_last hi]; exact negIdx_lt_posIdx _ _
  · rw [genPairFst_lt (by omega), genPairSnd_lt (by omega), posIdx_lt_posIdx_iff, Fin.lt_def]
    dsimp only; omega

private lemma coxeterSimple_last_val {i : Fin n} (hi : i.val = n - 1) :
    coxeterSimple i = flipGen ⟨0, i.pos⟩ := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hil : i = Fin.last m := Fin.ext (by simpa using hi)
    rw [hil, coxeterSimple_last]; rfl

private lemma coxeterSimple_lt_val {i : Fin n} (hi : i.val < n - 1) :
    coxeterSimple i = swapGen ⟨n - 2 - i.val, by omega⟩ := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let j : Fin m := ⟨i.val, by omega⟩
    have hic : i = j.castSucc := Fin.ext rfl
    conv_lhs => rw [hic, coxeterSimple_castSucc]
    congr 1; apply Fin.ext; dsimp [j]; omega

/-- Double-alphabet action of the simple reflection `SignedPerm.coxeterSimple i`. -/
theorem toPermDouble_coxeterSimple (i : Fin n) :
    toPermDouble n (coxeterSimple i) =
      if _h : i.val = n - 1 then
        Equiv.swap (negIdx ⟨0, i.pos⟩) (posIdx ⟨0, i.pos⟩)
      else
        Equiv.swap (negIdx ⟨n - 2 - i.val, by omega⟩) (negIdx ⟨n - 1 - i.val, by omega⟩) *
          Equiv.swap (posIdx ⟨n - 2 - i.val, by omega⟩) (posIdx ⟨n - 1 - i.val, by omega⟩) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    by_cases hi : i.val = m
    · have hi' : i.val = (m + 1) - 1 := hi
      simp only [hi', ↓reduceDIte]
      rw [coxeterSimple_last_val hi']
      exact toPermDouble_flipGen_zero m
    · have hi' : i.val ≠ (m + 1) - 1 := hi
      have hi_lt : i.val < m := by omega
      simp only [hi', ↓reduceDIte]
      let r : Fin m := ⟨(m + 1) - 2 - i.val, by omega⟩
      have hfst : ∀ hlt, (⟨r.val, hlt⟩ : Fin (m + 1)) = ⟨(m + 1) - 2 - i.val, by omega⟩ :=
        fun _ ↦ rfl
      have hsnd : ∀ hlt, (⟨r.val + 1, hlt⟩ : Fin (m + 1)) = ⟨(m + 1) - 1 - i.val, by omega⟩ :=
        fun _ ↦ Fin.ext (by dsimp [r]; omega)
      rw [coxeterSimple_lt_val (by omega), toPermDouble_swapGen, hfst, hsnd]

private lemma toPermDouble_coxeterSimple_apply_genPair (i : Fin n) :
    toPermDouble n (coxeterSimple i) (genPairFst i) = genPairSnd i ∧
      toPermDouble n (coxeterSimple i) (genPairSnd i) = genPairFst i := by
  rw [toPermDouble_coxeterSimple]
  by_cases hi : i.val = n - 1
  · simp only [hi, ↓reduceDIte]
    rw [genPairFst_last hi, genPairSnd_last hi]
    exact ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _⟩
  · have hi_lt : i.val < n - 1 := by omega
    simp only [hi, ↓reduceDIte]
    rw [genPairFst_lt hi_lt, genPairSnd_lt hi_lt]
    simp only [Equiv.Perm.mul_apply]
    exact ⟨by rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (posIdx_ne_negIdx _ _) (posIdx_ne_negIdx _ _)],
      by rw [Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (posIdx_ne_negIdx _ _) (posIdx_ne_negIdx _ _)]⟩

end DoubleAlphabetEmbedding

/-! ### Type-`B` reflections and double-alphabet word inversions -/

section TypeBReflectionsAndInvs

variable {n : ℕ}

private lemma rev_swap_apply (u v z : Fin (2 * n)) :
    Fin.rev (Equiv.swap u v z) = Equiv.swap (Fin.rev u) (Fin.rev v) (Fin.rev z) := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]; split_ifs <;> simp_all

private lemma nodup_pair_rev {a b : Fin (2 * n)} (hab : a < b) (h : b ≠ Fin.rev a) :
    [a, b, Fin.rev a, Fin.rev b].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
    not_or, not_false_eq_true]
  exact ⟨⟨hab.ne, (rev_ne_self a).symm, fun heq ↦ h (Fin.rev_eq_iff.mpr heq).symm⟩,
    ⟨h, (rev_ne_self b).symm⟩, Fin.rev_injective.ne hab.ne⟩

private lemma typeBReflection_rev_comm {a b : Fin (2 * n)} (hab : a < b) (x : Fin (2 * n)) :
    (if b = Fin.rev a then Equiv.swap a (Fin.rev a)
      else Equiv.swap a b * Equiv.swap (Fin.rev a) (Fin.rev b)) (Fin.rev x) =
    Fin.rev ((if b = Fin.rev a then Equiv.swap a (Fin.rev a)
      else Equiv.swap a b * Equiv.swap (Fin.rev a) (Fin.rev b)) x) := by
  split_ifs with h
  · rw [rev_swap_apply, Fin.rev_rev, Equiv.swap_comm]
  · simp only [Equiv.Perm.mul_apply, rev_swap_apply, Fin.rev_rev]
    exact DFunLike.congr_fun
      (Equiv.Perm.disjoint_swap_swap (nodup_pair_rev hab h)).commute.eq (Fin.rev x)

/-- The type-`B` reflection of `SignedPerm n` corresponding to a pair `a < b` in `Fin (2 * n)`:
acts on `Fin (2 * n)` as `Equiv.swap a (Fin.rev a)` when `b = Fin.rev a` (a sign change), and as
`Equiv.swap a b * Equiv.swap (Fin.rev a) (Fin.rev b)` when `b ≠ Fin.rev a`. -/
def typeBReflection {n : ℕ} (a b : Fin (2 * n)) (hab : a < b) : SignedPerm n :=
  ofPermDouble (if b = Fin.rev a then Equiv.swap a (Fin.rev a)
    else Equiv.swap a b * Equiv.swap (Fin.rev a) (Fin.rev b)) (typeBReflection_rev_comm hab)

/-- Definitional unfolding of `SignedPerm.typeBReflection`. -/
lemma typeBReflection_def {a b : Fin (2 * n)} (hab : a < b)
    (hσ : ∀ x, (if b = Fin.rev a then Equiv.swap a (Fin.rev a)
        else Equiv.swap a b * Equiv.swap (Fin.rev a) (Fin.rev b)) (Fin.rev x) =
      Fin.rev ((if b = Fin.rev a then Equiv.swap a (Fin.rev a)
        else Equiv.swap a b * Equiv.swap (Fin.rev a) (Fin.rev b)) x)) :
    typeBReflection a b hab =
      ofPermDouble (if b = Fin.rev a then Equiv.swap a (Fin.rev a)
        else Equiv.swap a b * Equiv.swap (Fin.rev a) (Fin.rev b)) hσ :=
  (rfl)

@[simp] lemma toPermDouble_typeBReflection_of_eq_rev {a b : Fin (2 * n)} (hab : a < b)
    (h : b = Fin.rev a) : toPermDouble n (typeBReflection a b hab) = Equiv.swap a b := by
  rw [typeBReflection_def hab (typeBReflection_rev_comm hab), toPermDouble_ofPermDouble]
  simp only [h, ↓reduceIte]

@[simp] lemma toPermDouble_typeBReflection_of_ne_rev {a b : Fin (2 * n)} (hab : a < b)
    (h : b ≠ Fin.rev a) :
    toPermDouble n (typeBReflection a b hab) =
      Equiv.swap a b * Equiv.swap (Fin.rev a) (Fin.rev b) := by
  rw [typeBReflection_def hab (typeBReflection_rev_comm hab), toPermDouble_ofPermDouble]
  simp only [h, ↓reduceIte]

/-- Every `typeBReflection` is an involution. -/
@[simp] theorem typeBReflection_mul_self {a b : Fin (2 * n)} (hab : a < b) :
    typeBReflection a b hab * typeBReflection a b hab = 1 := by
  apply toPermDouble_injective n; rw [map_mul, map_one]
  by_cases h : b = Fin.rev a
  · rw [toPermDouble_typeBReflection_of_eq_rev hab h, Equiv.swap_mul_self]
  · rw [toPermDouble_typeBReflection_of_ne_rev hab h]
    have hcomm := (Equiv.Perm.disjoint_swap_swap (nodup_pair_rev hab h)).commute.eq
    rw [mul_assoc, ← mul_assoc (Equiv.swap (Fin.rev a) (Fin.rev b)), ← hcomm,
      mul_assoc, Equiv.swap_mul_self, mul_one, Equiv.swap_mul_self]

private lemma toPermDouble_typeBReflection_apply_left {a b : Fin (2 * n)} (hab : a < b) :
    toPermDouble n (typeBReflection a b hab) a = b := by
  by_cases h : b = Fin.rev a
  · rw [toPermDouble_typeBReflection_of_eq_rev hab h, Equiv.swap_apply_left]
  · rw [toPermDouble_typeBReflection_of_ne_rev hab h, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (rev_ne_self a).symm (fun heq ↦ h (Fin.rev_eq_iff.mpr heq).symm),
      Equiv.swap_apply_left]

private lemma toPermDouble_typeBReflection_apply_right {a b : Fin (2 * n)} (hab : a < b) :
    toPermDouble n (typeBReflection a b hab) b = a := by
  by_cases h : b = Fin.rev a
  · rw [toPermDouble_typeBReflection_of_eq_rev hab h, Equiv.swap_apply_right]
  · rw [toPermDouble_typeBReflection_of_ne_rev hab h, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne h (rev_ne_self b).symm, Equiv.swap_apply_right]

/-- Reversing both endpoints under `Fin.rev` defines the same type-`B` reflection. -/
theorem typeBReflection_rev_eq {a b : Fin (2 * n)} (hab : a < b) :
    typeBReflection (Fin.rev b) (Fin.rev a) (Fin.rev_lt_rev.mpr hab) =
      typeBReflection a b hab := by
  apply toPermDouble_injective n
  by_cases h : b = Fin.rev a
  · have h' : Fin.rev a = Fin.rev (Fin.rev b) := by rw [Fin.rev_rev, h]
    rw [toPermDouble_typeBReflection_of_eq_rev hab h,
      toPermDouble_typeBReflection_of_eq_rev (Fin.rev_lt_rev.mpr hab) h', h, Fin.rev_rev,
      Equiv.swap_comm]
  · have h' : Fin.rev a ≠ Fin.rev (Fin.rev b) := by
      rw [Fin.rev_rev]; exact fun heq ↦ h heq.symm
    rw [toPermDouble_typeBReflection_of_ne_rev hab h,
      toPermDouble_typeBReflection_of_ne_rev (Fin.rev_lt_rev.mpr hab) h',
      Fin.rev_rev, Fin.rev_rev, Equiv.swap_comm (Fin.rev b) (Fin.rev a), Equiv.swap_comm b a]
    exact (Equiv.Perm.disjoint_swap_swap (nodup_pair_rev hab h)).commute.eq.symm

private lemma coxeterSimple_eq_typeBReflection_genPair (i : Fin n) :
    coxeterSimple i =
      typeBReflection (genPairFst i) (genPairSnd i) (genPairFst_lt_genPairSnd i) := by
  apply toPermDouble_injective n
  rw [toPermDouble_coxeterSimple]
  by_cases hi : i.val = n - 1
  · have hrev : genPairSnd i = Fin.rev (genPairFst i) := by
      rw [genPairFst_last hi, genPairSnd_last hi, rev_negIdx]
    simp only [hi, ↓reduceDIte]
    rw [toPermDouble_typeBReflection_of_eq_rev (genPairFst_lt_genPairSnd i) hrev,
      genPairFst_last hi, genPairSnd_last hi]
  · have hi' : i.val < n - 1 := by omega
    have hne : genPairSnd i ≠ Fin.rev (genPairFst i) := by
      rw [genPairFst_lt hi', genPairSnd_lt hi', rev_posIdx]; exact posIdx_ne_negIdx _ _
    have hcomm := (Equiv.Perm.disjoint_swap_swap
      (nodup_pair_rev (genPairFst_lt_genPairSnd i) hne)).commute.eq
    simp only [hi, ↓reduceDIte]
    rw [toPermDouble_typeBReflection_of_ne_rev (genPairFst_lt_genPairSnd i) hne, hcomm,
      genPairFst_lt hi', genPairSnd_lt hi', rev_posIdx, rev_posIdx]

private lemma conj_typeBReflection (w : SignedPerm n) {x y u v : Fin (2 * n)}
    (hxy : x < y) (huv : u < v)
    (hor : (u = toPermDouble n w x ∧ v = toPermDouble n w y) ∨
      (u = toPermDouble n w y ∧ v = toPermDouble n w x)) :
    w * typeBReflection x y hxy * w⁻¹ = typeBReflection u v huv := by
  apply toPermDouble_injective n; rw [map_mul, map_mul, map_inv]
  by_cases hr : y = Fin.rev x
  · have hr' : v = Fin.rev u := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rw [hr, toPermDouble_rev];
        rw [hr, toPermDouble_rev, Fin.rev_rev]]
    rw [toPermDouble_typeBReflection_of_eq_rev hxy hr,
      toPermDouble_typeBReflection_of_eq_rev huv hr', Equiv.mul_swap_eq_swap_mul, mul_assoc,
      mul_inv_cancel, mul_one]
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Equiv.swap_comm _ _]
  · have hr' : v ≠ Fin.rev u := fun h ↦ hr <| (toPermDouble n w).injective <| by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [toPermDouble_rev]
      · rw [toPermDouble_rev]; exact Fin.rev_eq_iff.mp h.symm
    rw [toPermDouble_typeBReflection_of_ne_rev hxy hr,
      toPermDouble_typeBReflection_of_ne_rev huv hr', ← mul_assoc (toPermDouble n w),
      Equiv.mul_swap_eq_swap_mul (toPermDouble n w), mul_assoc _ (toPermDouble n w),
      Equiv.mul_swap_eq_swap_mul (toPermDouble n w), toPermDouble_rev, toPermDouble_rev]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Equiv.swap_comm (toPermDouble n w x) (toPermDouble n w y),
        Equiv.swap_comm (Fin.rev (toPermDouble n w x)) (Fin.rev (toPermDouble n w y))]

/-- Equality criterion for type-`B` reflections: two pairs `a₁ < b₁` and `a₂ < b₂` define the same
reflection if and only if they coincide or are antipodal reverses `(Fin.rev b₂, Fin.rev a₂)`. -/
theorem typeBReflection_eq_iff {a₁ b₁ a₂ b₂ : Fin (2 * n)} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    typeBReflection a₁ b₁ h₁ = typeBReflection a₂ b₂ h₂ ↔
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = Fin.rev b₂ ∧ b₁ = Fin.rev a₂) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have h_app : ∀ z, toPermDouble n (typeBReflection a₁ b₁ h₁) z =
        toPermDouble n (typeBReflection a₂ b₂ h₂) z :=
      fun z ↦ congrArg (fun w ↦ toPermDouble n w z) heq
    have hne : toPermDouble n (typeBReflection a₂ b₂ h₂) a₁ ≠ a₁ := by
      rw [← h_app, toPermDouble_typeBReflection_apply_left]; exact h₁.ne'
    have ha : a₁ = a₂ ∨ a₁ = b₂ ∨ a₁ = Fin.rev a₂ ∨ a₁ = Fin.rev b₂ := by
      by_cases hr2 : b₂ = Fin.rev a₂
      · rw [toPermDouble_typeBReflection_of_eq_rev h₂ hr2, Equiv.swap_apply_def] at hne
        split_ifs at hne <;> tauto
      · rw [toPermDouble_typeBReflection_of_ne_rev h₂ hr2, Equiv.Perm.mul_apply,
          Equiv.swap_apply_def, Equiv.swap_apply_def] at hne
        split_ifs at hne <;> tauto
    rcases ha with rfl | rfl | rfl | rfl
    · have hb := h_app a₁
      rw [toPermDouble_typeBReflection_apply_left, toPermDouble_typeBReflection_apply_left] at hb
      exact Or.inl ⟨rfl, hb⟩
    · have hb := h_app a₁
      rw [toPermDouble_typeBReflection_apply_left, toPermDouble_typeBReflection_apply_right] at hb
      exact absurd (h₁.trans (hb ▸ h₂)) (lt_irrefl _)
    · have hb := h_app (Fin.rev a₂)
      rw [toPermDouble_typeBReflection_apply_left, toPermDouble_rev,
        toPermDouble_typeBReflection_apply_left] at hb
      exact absurd (hb ▸ h₁) (not_lt_of_gt (Fin.rev_lt_rev.mpr h₂))
    · have hb := h_app (Fin.rev b₂)
      rw [toPermDouble_typeBReflection_apply_left, toPermDouble_rev,
        toPermDouble_typeBReflection_apply_right] at hb
      exact Or.inr ⟨rfl, hb⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact typeBReflection_rev_eq h₂]

/-- Every `typeBReflection a b hab` is a reflection of `SignedPerm.coxeterSystem n`. -/
theorem isReflection_typeBReflection {a b : Fin (2 * n)} (hab : a < b) :
    (coxeterSystem n).IsReflection (typeBReflection a b hab) := by
  by_cases hrev : b = Fin.rev a
  · have ha_lt : a.val < n := (posIdx_lt_rev_iff a).mp (hrev ▸ hab)
    let j : Fin n := absIdx a; have hn : 0 < n := j.pos
    have hj_neg : negIdx j = a := by
      have := absIdx_posIdx_or_negIdx a; simp only [ha_lt, ↓reduceIte] at this; exact this
    have hj_pos : posIdx j = b := by rw [hrev, ← hj_neg, rev_negIdx]
    let w : SignedPerm n := ⟨Equiv.swap ⟨0, hn⟩ j, fun _ ↦ false⟩
    refine ⟨w, ⟨n - 1, by omega⟩, ?_⟩
    rw [coxeterSystem_simple, coxeterSimple_eq_typeBReflection_genPair]
    exact (conj_typeBReflection w (genPairFst_lt_genPairSnd _) hab (Or.inl ⟨
      by rw [genPairFst_last (i := (⟨n - 1, by omega⟩ : Fin n)) rfl, toPermDouble_negIdx]
         simp [w, hj_neg],
      by rw [genPairSnd_last (i := (⟨n - 1, by omega⟩ : Fin n)) rfl, toPermDouble_posIdx]
         simp [w, hj_pos]⟩)).symm
  · let j : Fin n := absIdx a; let k : Fin n := absIdx b
    have hjk : j ≠ k := fun heq ↦ (absIdx_eq_iff.mp heq).elim hab.ne
      fun heqr ↦ hrev (Fin.rev_eq_iff.mpr heqr).symm
    have hn2 : 2 ≤ n := by by_contra hlt; exact hjk (Fin.ext (by omega))
    obtain ⟨π, -, hπ0, hπ1⟩ := TauCeti.exists_pair_perm_fixed (s := (∅ : Set (Fin n)))
      (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩) hjk
      (by simp) (by simp) (by simp) (by simp)
    let w : SignedPerm n := ⟨π, fun x ↦
      if x.val = 0 then decide (a.val < n) else if x.val = 1 then decide (b.val < n) else false⟩
    have hw0 : toPermDouble n w (posIdx ⟨0, by omega⟩) = a := by
      rw [toPermDouble_posIdx]; simp only [w, ite_true, hπ0, decide_eq_true_eq]
      exact absIdx_posIdx_or_negIdx a
    have hw1 : toPermDouble n w (posIdx ⟨1, by omega⟩) = b := by
      rw [toPermDouble_posIdx]
      simp only [w, (by dsimp; omega : (⟨1, by omega⟩ : Fin n).val ≠ 0), ↓reduceIte, hπ1,
        decide_eq_true_eq]
      exact absIdx_posIdx_or_negIdx b
    refine ⟨w, ⟨n - 2, by omega⟩, ?_⟩
    rw [coxeterSystem_simple, coxeterSimple_eq_typeBReflection_genPair]
    have hi_lt : (⟨n - 2, by omega⟩ : Fin n).val < n - 1 := by dsimp; omega
    refine (conj_typeBReflection w (genPairFst_lt_genPairSnd _) hab (Or.inl ⟨?_, ?_⟩)).symm
    · rw [genPairFst_lt hi_lt, show (⟨n - 2 - (n - 2), by omega⟩ : Fin n) = ⟨0, by omega⟩ from
        Fin.ext (by dsimp; omega), hw0]
    · rw [genPairSnd_lt hi_lt, show (⟨n - 1 - (n - 2), by omega⟩ : Fin n) = ⟨1, by omega⟩ from
        Fin.ext (by dsimp; omega), hw1]

/-- Characterization of reflections in `SignedPerm.coxeterSystem n` as the elements
`typeBReflection a b hab` (`a < b`). -/
theorem isReflection_iff_exists_typeBReflection {t : SignedPerm n} :
    (coxeterSystem n).IsReflection t ↔
      ∃ (a b : Fin (2 * n)) (hab : a < b), t = typeBReflection a b hab := by
  refine ⟨?_, fun ⟨a, b, hab, h⟩ ↦ h ▸ isReflection_typeBReflection hab⟩
  rintro ⟨w, i, rfl⟩; rw [coxeterSystem_simple, coxeterSimple_eq_typeBReflection_genPair]
  set a := toPermDouble n w (genPairFst i); set b := toPermDouble n w (genPairSnd i)
  rcases ((toPermDouble n w).injective.ne (genPairFst_lt_genPairSnd i).ne).lt_or_gt with hab | hba
  · exact ⟨a, b, hab, conj_typeBReflection w (genPairFst_lt_genPairSnd i) hab (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨b, a, hba, conj_typeBReflection w (genPairFst_lt_genPairSnd i) hba (Or.inr ⟨rfl, rfl⟩)⟩

/-- The double-alphabet word inversion set of `w : SignedPerm n`: pairs `a < b` in `Fin (2 * n)`
such that `(toPermDouble n w)⁻¹ b < (toPermDouble n w)⁻¹ a`. -/
def wordInvs (w : SignedPerm n) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ (toPermDouble n w)⁻¹ p.2 < (toPermDouble n w)⁻¹ p.1

/-- Definitional unfolding of `SignedPerm.wordInvs`. -/
lemma wordInvs_def (w : SignedPerm n) :
    wordInvs w = Finset.univ.filter fun p ↦
      p.1 < p.2 ∧ (toPermDouble n w)⁻¹ p.2 < (toPermDouble n w)⁻¹ p.1 := (rfl)

@[simp, grind =] lemma mem_wordInvs {w : SignedPerm n} {p : Fin (2 * n) × Fin (2 * n)} :
    p ∈ wordInvs w ↔ p.1 < p.2 ∧ (toPermDouble n w)⁻¹ p.2 < (toPermDouble n w)⁻¹ p.1 := by
  simp [wordInvs_def]

@[simp] theorem wordInvs_one (n : ℕ) : wordInvs (1 : SignedPerm n) = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_wordInvs, map_one, inv_one, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty,
    iff_false, not_and, not_lt]
  exact le_of_lt

end TypeBReflectionsAndInvs

/-! ### Descents, reflection inversions, length, and longest element bridges -/

section DescentsLengthAndLongest

variable {n : ℕ}

private lemma isRightDescent_coxeterSystem_iff_coxeterSystemRev {w : SignedPerm n} {i : Fin n} :
    (coxeterSystem n).IsRightDescent w i ↔ (coxeterSystemRev n).IsRightDescent w i.rev := by
  rw [CoxeterSystem.IsRightDescent, CoxeterSystem.IsRightDescent,
    coxeterSystem_length_eq_invCount, coxeterSystem_length_eq_invCount,
    coxeterSystemRev_length_eq_invCount, coxeterSystemRev_length_eq_invCount,
    coxeterSystem_simple, coxeterSystemRev_simple, coxeterSimple_def]

private lemma isRightDescent_iff_genPair {w : SignedPerm n} {i : Fin n} :
    (coxeterSystem n).IsRightDescent w i ↔
      toPermDouble n w (genPairSnd i) < toPermDouble n w (genPairFst i) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [isRightDescent_coxeterSystem_iff_coxeterSystemRev]
    by_cases hi : i.val = m
    · have hirev : i.rev = (0 : Fin (m + 1)) := Fin.ext (by simp [hi])
      rw [hirev, isRightDescent_coxeterSystemRev_zero_iff, isNegative_iff_signedVal_lt_zero,
        ← val_toPermDouble_posIdx_lt_iff, ← posIdx_lt_rev_iff, ← toPermDouble_rev, rev_posIdx,
        genPairFst_last hi, genPairSnd_last hi]
      rfl
    · have hi_lt : i.val < m := by omega
      let k : Fin m := ⟨m - 1 - i.val, by omega⟩
      have hirev : i.rev = k.succ := Fin.ext (by simp [k]; omega)
      rw [hirev, isRightDescent_coxeterSystemRev_succ_iff, ← toPermDouble_posIdx_lt_iff,
        genPairFst_lt hi_lt, genPairSnd_lt hi_lt]
      have hfst : k.castSucc = ⟨(m + 1) - 2 - i.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hsnd : k.succ = ⟨(m + 1) - 1 - i.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hfst, hsnd]

/-- Double-alphabet characterization of a right descent at the type-`B` node `n - 1`. -/
theorem isRightDescent_coxeterSystem_last_iff_toPermDouble {w : SignedPerm n} {i : Fin n}
    (hi : i.val = n - 1) :
    (coxeterSystem n).IsRightDescent w i ↔
      toPermDouble n w (posIdx ⟨0, i.pos⟩) < toPermDouble n w (negIdx ⟨0, i.pos⟩) := by
  rw [isRightDescent_iff_genPair, genPairFst_last hi, genPairSnd_last hi]

/-- Signed-value characterization of a right descent at the type-`B` node `n - 1`. -/
theorem isRightDescent_coxeterSystem_last_iff_signedVal {w : SignedPerm n} {i : Fin n}
    (hi : i.val = n - 1) :
    (coxeterSystem n).IsRightDescent w i ↔ w.signedVal ⟨0, i.pos⟩ < 0 := by
  rw [isRightDescent_coxeterSystem_last_iff_toPermDouble hi, ← rev_posIdx ⟨0, i.pos⟩,
    toPermDouble_rev, posIdx_lt_rev_iff, val_toPermDouble_posIdx_lt_iff]

/-- Coordinate-sign characterization of a right descent at the type-`B` node `n - 1`. -/
theorem isRightDescent_coxeterSystem_last_iff {w : SignedPerm n} {i : Fin n}
    (hi : i.val = n - 1) :
    (coxeterSystem n).IsRightDescent w i ↔ w.sign ⟨0, i.pos⟩ = true := by
  rw [isRightDescent_coxeterSystem_last_iff_signedVal hi, ← isNegative_iff_signedVal_lt_zero,
    isNegative_iff]

/-- Double-alphabet characterization of a right descent at an adjacent-transposition node
`i < n - 1`. -/
theorem isRightDescent_coxeterSystem_lt_iff {w : SignedPerm n} {i : Fin n}
    (hi : i.val < n - 1) :
    (coxeterSystem n).IsRightDescent w i ↔
      toPermDouble n w (posIdx ⟨n - 1 - i.val, by omega⟩) <
        toPermDouble n w (posIdx ⟨n - 2 - i.val, by omega⟩) := by
  rw [isRightDescent_iff_genPair, genPairFst_lt hi, genPairSnd_lt hi]

/-- Signed-value characterization of a right descent at an adjacent-transposition node
`i < n - 1`. -/
theorem isRightDescent_coxeterSystem_lt_iff_signedVal {w : SignedPerm n} {i : Fin n}
    (hi : i.val < n - 1) :
    (coxeterSystem n).IsRightDescent w i ↔
      w.signedVal ⟨n - 1 - i.val, by omega⟩ < w.signedVal ⟨n - 2 - i.val, by omega⟩ := by
  rw [isRightDescent_coxeterSystem_lt_iff hi, toPermDouble_posIdx_lt_iff]

/-- Double-alphabet characterization of a left descent at the type-`B` node `n - 1`. -/
theorem isLeftDescent_coxeterSystem_last_iff_toPermDouble {w : SignedPerm n} {i : Fin n}
    (hi : i.val = n - 1) :
    (coxeterSystem n).IsLeftDescent w i ↔
      (toPermDouble n w)⁻¹ (posIdx ⟨0, i.pos⟩) < (toPermDouble n w)⁻¹ (negIdx ⟨0, i.pos⟩) := by
  rw [← CoxeterSystem.isRightDescent_inv_iff, isRightDescent_coxeterSystem_last_iff_toPermDouble hi,
    map_inv]

/-- Coordinate-sign characterization of a left descent at the type-`B` node `n - 1`. -/
theorem isLeftDescent_coxeterSystem_last_iff {w : SignedPerm n} {i : Fin n}
    (hi : i.val = n - 1) :
    (coxeterSystem n).IsLeftDescent w i ↔ w⁻¹.sign ⟨0, i.pos⟩ = true := by
  rw [← CoxeterSystem.isRightDescent_inv_iff, isRightDescent_coxeterSystem_last_iff hi]

/-- Double-alphabet characterization of a left descent at an adjacent-transposition node
`i < n - 1`. -/
theorem isLeftDescent_coxeterSystem_lt_iff {w : SignedPerm n} {i : Fin n}
    (hi : i.val < n - 1) :
    (coxeterSystem n).IsLeftDescent w i ↔
      (toPermDouble n w)⁻¹ (posIdx ⟨n - 1 - i.val, by omega⟩) <
        (toPermDouble n w)⁻¹ (posIdx ⟨n - 2 - i.val, by omega⟩) := by
  rw [← CoxeterSystem.isRightDescent_inv_iff, isRightDescent_coxeterSystem_lt_iff hi, map_inv]

private lemma eq_of_swap_adj_lt {m : ℕ} {a b x y : Fin m} (hab : b.val = a.val + 1)
    (hxy : x < y) (h : Equiv.swap a b y < Equiv.swap a b x) : x = a ∧ y = b := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h; rw [Fin.lt_def] at hxy h
  split_ifs at h <;> simp only [Fin.ext_iff] at * <;> exact ⟨by omega, by omega⟩

private lemma eq_of_toPermDouble_coxeterSimple_lt {c : Fin n} {x y : Fin (2 * n)}
    (hxy : x < y)
    (h : toPermDouble n (coxeterSimple c) y < toPermDouble n (coxeterSimple c) x) :
    (x = genPairFst c ∧ y = genPairSnd c) ∨
      (c.val < n - 1 ∧ x = Fin.rev (genPairSnd c) ∧ y = Fin.rev (genPairFst c)) := by
  have hn : 0 < n := c.pos
  cases n with
  | zero => exact c.elim0
  | succ m =>
    rw [toPermDouble_coxeterSimple] at h
    by_cases hc : c.val = m
    · have hc' : c.val = (m + 1) - 1 := hc
      simp only [hc', ↓reduceDIte] at h
      rw [genPairFst_last hc', genPairSnd_last hc']
      exact Or.inl (eq_of_swap_adj_lt (by simp only [val_posIdx, val_negIdx]; omega) hxy h)
    · have hc_lt : c.val < (m + 1) - 1 := by omega
      simp only [hc_lt.ne, ↓reduceDIte] at h
      rw [genPairFst_lt hc_lt, genPairSnd_lt hc_lt, rev_posIdx, rev_posIdx]
      let p : Fin (m + 1) := ⟨(m + 1) - 2 - c.val, by omega⟩
      let q : Fin (m + 1) := ⟨(m + 1) - 1 - c.val, by omega⟩
      have hpq : q.val = p.val + 1 := by dsimp [p, q]; omega
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
      rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases eq_posIdx_or_negIdx y with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hp_app : ∀ z : Fin (m + 1),
            Equiv.swap (negIdx p) (negIdx q) (posIdx z) = posIdx z := fun z ↦
          Equiv.swap_apply_of_ne_of_ne (posIdx_ne_negIdx z p) (posIdx_ne_negIdx z q)
        have hsw : ∀ z : Fin (m + 1),
            Equiv.swap (posIdx p) (posIdx q) (posIdx z) = posIdx (Equiv.swap p q z) := fun z ↦ by
          simp only [Equiv.swap_apply_def, posIdx_inj]; split_ifs <;> rfl
        change Equiv.swap (negIdx p) (negIdx q) (Equiv.swap (posIdx p) (posIdx q) (posIdx k)) <
          Equiv.swap (negIdx p) (negIdx q) (Equiv.swap (posIdx p) (posIdx q) (posIdx j)) at h
        rw [hsw, hsw, hp_app, hp_app, posIdx_lt_posIdx_iff] at h
        rw [posIdx_lt_posIdx_iff] at hxy
        obtain ⟨hj, hk⟩ := eq_of_swap_adj_lt hpq hxy h
        exact Or.inl ⟨congrArg posIdx hj, congrArg posIdx hk⟩
      · exact absurd hxy (not_lt_of_gt (negIdx_lt_posIdx _ _))
      · have hlhs : Equiv.swap (negIdx p) (negIdx q)
            (Equiv.swap (posIdx p) (posIdx q) (posIdx k)) =
            posIdx (Equiv.swap p q k) := by
          rw [show Equiv.swap (posIdx p) (posIdx q) (posIdx k) = posIdx (Equiv.swap p q k) by
              simp only [Equiv.swap_apply_def, posIdx_inj]; split_ifs <;> rfl]
          exact Equiv.swap_apply_of_ne_of_ne (posIdx_ne_negIdx _ _) (posIdx_ne_negIdx _ _)
        have hrhs : Equiv.swap (negIdx p) (negIdx q)
            (Equiv.swap (posIdx p) (posIdx q) (negIdx j)) =
            negIdx (Equiv.swap p q j) := by
          rw [Equiv.swap_apply_of_ne_of_ne (negIdx_ne_posIdx _ _) (negIdx_ne_posIdx _ _)]
          simp only [Equiv.swap_apply_def, negIdx_inj]; split_ifs <;> rfl
        change Equiv.swap (negIdx p) (negIdx q) (Equiv.swap (posIdx p) (posIdx q) (posIdx k)) <
          Equiv.swap (negIdx p) (negIdx q) (Equiv.swap (posIdx p) (posIdx q) (negIdx j)) at h
        rw [hlhs, hrhs] at h
        exact absurd h (not_lt_of_gt (negIdx_lt_posIdx _ _))
      · have hsw : ∀ z : Fin (m + 1),
            Equiv.swap (negIdx p) (negIdx q) (Equiv.swap (posIdx p) (posIdx q) (negIdx z)) =
              negIdx (Equiv.swap p q z) := fun z ↦ by
          rw [Equiv.swap_apply_of_ne_of_ne (negIdx_ne_posIdx _ _) (negIdx_ne_posIdx _ _)]
          simp only [Equiv.swap_apply_def, negIdx_inj]; split_ifs <;> rfl
        change Equiv.swap (negIdx p) (negIdx q) (Equiv.swap (posIdx p) (posIdx q) (negIdx k)) <
          Equiv.swap (negIdx p) (negIdx q) (Equiv.swap (posIdx p) (posIdx q) (negIdx j)) at h
        rw [hsw, hsw, negIdx_lt_negIdx_iff] at h
        rw [negIdx_lt_negIdx_iff] at hxy
        obtain ⟨hk, hj⟩ := eq_of_swap_adj_lt hpq hxy h
        exact Or.inr ⟨hc_lt, congrArg negIdx hj, congrArg negIdx hk⟩

private lemma conj_typeBReflection_of_ne {c : Fin n} {x y : Fin (2 * n)} (hxy : x < y)
    (hne : coxeterSimple c ≠ typeBReflection x y hxy) :
    ∃ hlt : toPermDouble n (coxeterSimple c) x < toPermDouble n (coxeterSimple c) y,
      coxeterSimple c * typeBReflection x y hxy * coxeterSimple c =
        typeBReflection (toPermDouble n (coxeterSimple c) x)
          (toPermDouble n (coxeterSimple c) y) hlt := by
  have hlt : toPermDouble n (coxeterSimple c) x < toPermDouble n (coxeterSimple c) y := by
    by_contra hge
    have hlt' : toPermDouble n (coxeterSimple c) y < toPermDouble n (coxeterSimple c) x :=
      lt_of_le_of_ne (not_lt.mp hge)
        ((toPermDouble n (coxeterSimple c)).injective.ne hxy.ne.symm)
    rcases eq_of_toPermDouble_coxeterSimple_lt hxy hlt' with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact hne (coxeterSimple_eq_typeBReflection_genPair c)
    · exact hne ((coxeterSimple_eq_typeBReflection_genPair c).trans
        (typeBReflection_rev_eq (genPairFst_lt_genPairSnd c)).symm)
  exact ⟨hlt, by simpa only [coxeterSimple_inv] using
    conj_typeBReflection (coxeterSimple c) hxy hlt (Or.inl ⟨rfl, rfl⟩)⟩

private lemma wordInvs_congr_typeBReflection {w : SignedPerm n} {a b u v : Fin (2 * n)}
    (hab : a < b) (huv : u < v) (heq : typeBReflection a b hab = typeBReflection u v huv) :
    (a, b) ∈ wordInvs w ↔ (u, v) ∈ wordInvs w := by
  rcases (typeBReflection_eq_iff hab huv).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simp [mem_wordInvs, ← map_inv, toPermDouble_rev, Fin.rev_lt_rev]

private lemma mem_wordInvs_of_mem_leftInversions {w t : SignedPerm n}
    (ht : t ∈ (coxeterSystem n).leftInversions w) :
    ∀ {a b : Fin (2 * n)} (hab : a < b), t = typeBReflection a b hab → (a, b) ∈ wordInvs w := by
  obtain ⟨ω, hω, rfl⟩ := (coxeterSystem n).exists_isReduced w; revert t ht
  induction ω with
  | nil =>
    intro t ht
    rw [(coxeterSystem n).wordProd_nil, (coxeterSystem n).leftInversions_one] at ht
    exact False.elim ht
  | cons c ω' ih =>
    intro t ht a b hab htab
    have hω' : (coxeterSystem n).IsReduced ω' := by simpa using hω.drop 1
    have hndesc : ¬ (coxeterSystem n).IsLeftDescent ((coxeterSystem n).wordProd ω') c := by
      have h1 := (coxeterSystem n).isLeftDescent_iff_not_isLeftDescent_mul.mp
        hω.isLeftDescent_wordProd_cons
      rwa [(coxeterSystem n).wordProd_cons, (coxeterSystem n).simple_mul_simple_cancel_left] at h1
    have hlinv := (coxeterSystem n).leftInversions_simple_mul_of_not_isLeftDescent hndesc
    rw [← (coxeterSystem n).wordProd_cons, coxeterSystem_simple] at hlinv
    rw [hlinv, Set.mem_insert_iff, Set.mem_image] at ht
    have hndesc_v : (toPermDouble n ((coxeterSystem n).wordProd ω'))⁻¹ (genPairFst c) <
        (toPermDouble n ((coxeterSystem n).wordProd ω'))⁻¹ (genPairSnd c) := by
      have hnr : ¬ (coxeterSystem n).IsRightDescent ((coxeterSystem n).wordProd ω')⁻¹ c := by
        rwa [CoxeterSystem.isRightDescent_inv_iff]
      rw [isRightDescent_iff_genPair, map_inv] at hnr
      exact lt_of_le_of_ne (not_lt.mp hnr)
        ((toPermDouble n ((coxeterSystem n).wordProd ω'))⁻¹.injective.ne
          (genPairFst_lt_genPairSnd c).ne)
    have hswap_c := toPermDouble_coxeterSimple_apply_genPair c
    have hprod_inv : (toPermDouble n ((coxeterSystem n).wordProd (c :: ω')))⁻¹ =
        (toPermDouble n ((coxeterSystem n).wordProd ω'))⁻¹ *
          toPermDouble n (coxeterSimple c) := by
      rw [(coxeterSystem n).wordProd_cons, coxeterSystem_simple, map_mul, mul_inv_rev,
        ← map_inv (toPermDouble n) (coxeterSimple c), coxeterSimple_inv]
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · rw [wordInvs_congr_typeBReflection hab (genPairFst_lt_genPairSnd c)
        (htab.symm.trans (coxeterSimple_eq_typeBReflection_genPair c)), mem_wordInvs]
      exact ⟨genPairFst_lt_genPairSnd c, by
        rwa [hprod_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hswap_c.1, hswap_c.2]⟩
    · obtain ⟨x, y, hxy, rfl⟩ := isReflection_iff_exists_typeBReflection.mp
        ((coxeterSystem n).isReflection_of_mem_leftInversions hs)
      have hne : coxeterSimple c ≠ typeBReflection x y hxy := fun heq ↦ hndesc <| by
        rwa [← (coxeterSystem n).isLeftInversion_simple_iff_isLeftDescent,
          ← (coxeterSystem n).mem_leftInversions, coxeterSystem_simple, heq]
      obtain ⟨hlt, hconj⟩ := conj_typeBReflection_of_ne hxy hne
      have hs_inv := (mem_wordInvs.mp (ih hω' hs hxy rfl)).2
      rw [wordInvs_congr_typeBReflection hab hlt (htab.symm.trans hconj), mem_wordInvs]
      refine ⟨hlt, ?_⟩
      have hcc : ∀ z,
          toPermDouble n (coxeterSimple c) (toPermDouble n (coxeterSimple c) z) = z :=
        fun z ↦ by rw [← Equiv.Perm.mul_apply, ← map_mul, coxeterSimple_mul_self, map_one,
          Equiv.Perm.one_apply]
      rwa [hprod_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcc, hcc]

/-- Characterization of left reflection inversions of `w : SignedPerm n` via double-alphabet
word inversions `wordInvs w`. -/
theorem typeBReflection_mem_leftInversions_iff {w : SignedPerm n} {a b : Fin (2 * n)}
    (hab : a < b) :
    typeBReflection a b hab ∈ (coxeterSystem n).leftInversions w ↔ (a, b) ∈ wordInvs w := by
  refine ⟨fun ht ↦ mem_wordInvs_of_mem_leftInversions ht hab rfl, fun hmem ↦ ?_⟩
  set t := typeBReflection a b hab
  have ht_refl : (coxeterSystem n).IsReflection t := isReflection_typeBReflection hab
  rw [CoxeterSystem.mem_leftInversions, CoxeterSystem.IsLeftInversion]
  refine ⟨ht_refl, (ht_refl.length_mul_right_ne w).lt_or_gt.resolve_right fun hgt ↦ ?_⟩
  have hinv_tw : t ∈ (coxeterSystem n).leftInversions (t * w) := by
    rw [CoxeterSystem.mem_leftInversions, CoxeterSystem.IsLeftInversion, ← mul_assoc,
      ht_refl.mul_self, one_mul]
    exact ⟨ht_refl, hgt⟩
  have hmem_tw := mem_wordInvs_of_mem_leftInversions hinv_tw hab rfl
  rw [mem_wordInvs] at hmem hmem_tw
  have hinv_perm : (toPermDouble n (t * w))⁻¹ = (toPermDouble n w)⁻¹ * toPermDouble n t := by
    rw [map_mul, mul_inv_rev, ← map_inv (toPermDouble n) t,
      inv_eq_of_mul_eq_one_right (typeBReflection_mul_self hab)]
  rw [hinv_perm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    toPermDouble_typeBReflection_apply_left, toPermDouble_typeBReflection_apply_right] at hmem_tw
  exact lt_asymm hmem.2 hmem_tw.2

/-- Equivalence between reflection-inversion bipartitions in `SignedPerm.coxeterSystem n` and
bipartitions of double-alphabet word inversion sets `wordInvs`. -/
theorem bipartition_iff_wordInvs {w u v : SignedPerm n} :
    ((coxeterSystem n).leftInversions w =
        (coxeterSystem n).leftInversions u ∪ (coxeterSystem n).leftInversions v ∧
      Disjoint ((coxeterSystem n).leftInversions u) ((coxeterSystem n).leftInversions v)) ↔
    (wordInvs w = wordInvs u ∪ wordInvs v ∧ Disjoint (wordInvs u) (wordInvs v)) := by
  refine ⟨fun ⟨hun, hdisj⟩ ↦ ⟨Finset.ext fun ⟨a, b⟩ ↦ ?_,
      Finset.disjoint_left.mpr fun ⟨a, b⟩ hu hv ↦ ?_⟩,
    fun ⟨hun, hdisj⟩ ↦ ⟨Set.ext fun t ↦ ?_, Set.disjoint_left.mpr fun t hu hv ↦ ?_⟩⟩
  · by_cases hab : a < b
    · simp only [Finset.mem_union, ← typeBReflection_mem_leftInversions_iff hab, hun, Set.mem_union]
    · simp only [Finset.mem_union, mem_wordInvs, hab, false_and, or_self]
  · have hab := (mem_wordInvs.mp hu).1
    exact Set.disjoint_left.mp hdisj ((typeBReflection_mem_leftInversions_iff hab).mpr hu)
      ((typeBReflection_mem_leftInversions_iff hab).mpr hv)
  · by_cases ht : (coxeterSystem n).IsReflection t
    · obtain ⟨a, b, hab, rfl⟩ := isReflection_iff_exists_typeBReflection.mp ht
      simp only [Set.mem_union, typeBReflection_mem_leftInversions_iff, hun, Finset.mem_union]
    · simp only [Set.mem_union]
      refine ⟨fun h ↦ absurd ((coxeterSystem n).isReflection_of_mem_leftInversions h) ht, ?_⟩
      rintro (h | h) <;> exact absurd ((coxeterSystem n).isReflection_of_mem_leftInversions h) ht
  · obtain ⟨a, b, hab, rfl⟩ := isReflection_iff_exists_typeBReflection.mp
      ((coxeterSystem n).isReflection_of_mem_leftInversions hu)
    exact Finset.disjoint_left.mp hdisj ((typeBReflection_mem_leftInversions_iff hab).mp hu)
      ((typeBReflection_mem_leftInversions_iff hab).mp hv)

/-- Double-alphabet length formula for `SignedPerm.coxeterSystem n`: `(coxeterSystem n).length w`
counts double-alphabet inversions `(a, b)` of `toPermDouble n w` with `a < b` and
`a.val + b.val ≤ 2 * n - 1`. -/
theorem coxeterSystem_length_eq_card_doubleAlphabet (w : SignedPerm n) :
    (coxeterSystem n).length w =
      (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) ↦
        p.1 < p.2 ∧ toPermDouble n w p.2 < toPermDouble n w p.1 ∧
          p.1.val + p.2.val ≤ 2 * n - 1).card := by
  have hinv_card : ∀ u : SignedPerm n, (coxeterSystem n).length u =
      (Finset.univ.filter fun p : Fin (2 * n) × Fin (2 * n) ↦
        p.1 < p.2 ∧ (toPermDouble n u)⁻¹ p.2 < (toPermDouble n u)⁻¹ p.1 ∧
          p.1.val + p.2.val ≤ 2 * n - 1).card := fun u ↦ by
    rw [← (coxeterSystem n).ncard_leftInversions u, ← Set.ncard_coe_finset]; symm
    refine Set.ncard_congr (fun p hp ↦ typeBReflection p.1 p.2 (Finset.mem_filter.mp hp).2.1)
      (fun p hp ↦ ?_) (fun p₁ p₂ hp₁ hp₂ heq ↦ ?_) (fun t ht ↦ ?_)
    · have hp' := Finset.mem_filter.mp hp
      exact (typeBReflection_mem_leftInversions_iff hp'.2.1).mpr
        (mem_wordInvs.mpr ⟨hp'.2.1, hp'.2.2.1⟩)
    · have h₁ := (Finset.mem_filter.mp hp₁).2; have h₂ := (Finset.mem_filter.mp hp₂).2
      rcases (typeBReflection_eq_iff h₁.1 h₂.1).mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · have hrev2 : p₂.2 = Fin.rev p₂.1 := by
          have hv1 := h₁.2.2; have hv2 := h₂.2.2; rw [ha, hb, Fin.val_rev, Fin.val_rev] at hv1
          have := p₂.1.isLt; have := p₂.2.isLt; ext; rw [Fin.val_rev]; omega
        exact Prod.ext (by rw [ha, hrev2, Fin.rev_rev]) (by rw [hb, ← hrev2])
    · obtain ⟨a, b, hab, rfl⟩ := isReflection_iff_exists_typeBReflection.mp
        ((coxeterSystem n).isReflection_of_mem_leftInversions ht)
      have hmem := mem_wordInvs.mp ((typeBReflection_mem_leftInversions_iff hab).mp ht)
      by_cases hsum : a.val + b.val ≤ 2 * n - 1
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hmem.2, hsum⟩, rfl⟩
      · refine ⟨(Fin.rev b, Fin.rev a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.rev_lt_rev.mpr hab, ?_, ?_⟩, typeBReflection_rev_eq hab⟩
        · rw [← map_inv, toPermDouble_rev, toPermDouble_rev, Fin.rev_lt_rev]; exact hmem.2
        · rw [Fin.val_rev, Fin.val_rev]; have := a.isLt; have := b.isLt; omega
  have hlen := hinv_card w⁻¹; rw [(coxeterSystem n).length_inv] at hlen
  simpa only [map_inv, inv_inv] using hlen

/-- Under `toPermDouble n`, `longestElement n` acts as `Fin.revPerm`. -/
@[simp] theorem toPermDouble_longestElement (n : ℕ) :
    toPermDouble n (longestElement n) = Fin.revPerm := by
  ext x; rcases eq_posIdx_or_negIdx x with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp

/-- Right multiplication by `longestElement n` composes `toPermDouble n w` with `Fin.rev`. -/
theorem toPermDouble_mul_longestElement (w : SignedPerm n) (x : Fin (2 * n)) :
    toPermDouble n (w * longestElement n) x = Fin.rev (toPermDouble n w x) := by
  rw [map_mul, Equiv.Perm.mul_apply, toPermDouble_longestElement, Fin.revPerm_apply,
    toPermDouble_rev]

/-- `longestElement n` satisfies `CoxeterSystem.IsLongest` for `SignedPerm.coxeterSystem n`. -/
theorem isLongest_longestElement (n : ℕ) : (coxeterSystem n).IsLongest (longestElement n) := by
  rw [CoxeterSystem.isLongest_iff]
  intro u
  rw [← longestElement_mul_comm, coxeterSystem_length_eq_invCount,
    coxeterSystem_length_eq_invCount, coxeterSystem_length_eq_invCount,
    invCount_longestElement_mul, invCount_longestElement]
  have hle := u.invCount_le_sq
  omega

/-- The canonical longest element of `SignedPerm.coxeterSystem n` is `SignedPerm.longestElement n`.
-/
theorem coxeterSystem_longestElement_eq (n : ℕ) :
    (coxeterSystem n).longestElement = longestElement n :=
  ((coxeterSystem n).eq_longestElement_of_isLongest (isLongest_longestElement n)).symm

end DescentsLengthAndLongest

/-! ### Non-vacuity witnesses on `SignedPerm 2` and `SignedPerm 3` -/

section Witnesses

/-- Non-vacuity witness on `SignedPerm 2`: `longestElement 2` has Coxeter length `4`, is not `1`,
and `u = coxeterSimple 0 * coxeterSimple 1`, `v = coxeterSimple 1 * coxeterSimple 0` form a
nontrivial disjoint bipartition of both `wordInvs (longestElement 2)` and
`(coxeterSystem 2).leftInversions (longestElement 2)`. -/
theorem exists_doubleAlphabet_witness_finTwo :
    let cs := coxeterSystem 2
    cs.length (longestElement 2) = 4 ∧ cs.longestElement ≠ 1 ∧
      (let u := coxeterSimple (n := 2) 0 * coxeterSimple 1
       let v := coxeterSimple (n := 2) 1 * coxeterSimple 0
       (wordInvs (longestElement 2) = wordInvs u ∪ wordInvs v ∧
         Disjoint (wordInvs u) (wordInvs v)) ∧
       (cs.leftInversions (longestElement 2) = cs.leftInversions u ∪ cs.leftInversions v ∧
         Disjoint (cs.leftInversions u) (cs.leftInversions v))) := by
  have hlen : (coxeterSystem 2).length (longestElement 2) = 4 := by
    rw [coxeterSystem_length_eq_invCount]; decide
  have hw0 : (coxeterSystem 2).longestElement ≠ 1 := by
    rw [coxeterSystem_longestElement_eq]; decide
  have hwinv : wordInvs (longestElement 2) =
      wordInvs (coxeterSimple (n := 2) 0 * coxeterSimple 1) ∪
        wordInvs (coxeterSimple (n := 2) 1 * coxeterSimple 0) ∧
      Disjoint (wordInvs (coxeterSimple (n := 2) 0 * coxeterSimple 1))
        (wordInvs (coxeterSimple (n := 2) 1 * coxeterSimple 0)) := ⟨by decide, by decide⟩
  exact ⟨hlen, hw0, hwinv, bipartition_iff_wordInvs.mpr hwinv⟩

/-- Non-vacuity witness on `SignedPerm 3`: `longestElement 3` has double-alphabet inversion count
`9`, and `w = coxeterSimple 0 * coxeterSimple 1 * coxeterSimple 2` has right descent `2` and
non-descents `0`, `1`. -/
theorem exists_doubleAlphabet_witness_finThree :
    let cs := coxeterSystem 3
    cs.length (longestElement 3) = 9 ∧
      (let w := coxeterSimple (n := 3) 0 * coxeterSimple 1 * coxeterSimple 2
       cs.IsRightDescent w 2 ∧ ¬ cs.IsRightDescent w 1 ∧ ¬ cs.IsRightDescent w 0) :=
  ⟨by rw [coxeterSystem_length_eq_card_doubleAlphabet]; decide,
   by rw [isRightDescent_coxeterSystem_last_iff (i := (2 : Fin 3)) rfl]; decide,
   by rw [isRightDescent_coxeterSystem_lt_iff_signedVal (i := (1 : Fin 3)) (by decide)]; decide,
   by rw [isRightDescent_coxeterSystem_lt_iff_signedVal (i := (0 : Fin 3)) (by decide)]; decide⟩

end Witnesses

end SignedPerm
