module

public import PaperLib.Combinatorics.Words.ExtendedWord
public import Mathlib.Dynamics.SymbolicDynamics.Basic

/-!
# Non-Erasing Substitutions on Finite and Infinite Words

Foundational definitions and theorems for non-erasing substitutions (semigroup endomorphisms of
`FreeSemigroup A`) acting on finite nonempty words `FreeSemigroup A`, one-sided infinite words
`ℕ → A`, and the extended word ultrametric space `Combinatorics.WordExt A`:

1. **Substitution monoid (`Combinatorics.Substitution A`)**: semigroup endomorphisms of
   `FreeSemigroup A` under composition, the universal-property equivalence
   `Substitution.ofLetterMap : (A → FreeSemigroup A) ≃ Substitution A`, the first-letter action
   `Substitution.firstLetter`, and the non-erasing length bound
   `Substitution.length_le_length_apply`.
2. **Infinite and extended word actions (`Substitution.actInf`, `Substitution.actExt`)**:
   concatenation action on `ℕ → A` and `WordExt A`, compatibility with `PiNat.prependWord` and
   monoid multiplication, dyadic ultrametric contraction bounds
   `Substitution.dist_actExt_le_two_pow_length` and
   `Substitution.dist_actExt_le_of_firstLetter_eq`, continuity `Substitution.continuous_actExt`
   and `Substitution.continuous_actInf`, and the shared-first-letter convergence transfer
   `Combinatorics.tendsto_actExt_of_firstLetter_eq`.
3. **Prefix-free injectivity (`Substitution.IsPrefixFreeOnLetters`)**: injectivity on
   `FreeSemigroup A` (`Substitution.injective_of_prefixFree`), on `ℕ → A`
   (`Substitution.injective_actInf_of_prefixFree`), and on `WordExt A`
   (`Substitution.injective_actExt_of_prefixFree`).
4. **Fixed-letter-free substitutions and shift commutation (`Substitution.IsFixedLetterFree`)**:
   characterization of fixed finite words
   (`Substitution.exists_fixed_letter_iff_exists_fixed_word`), existence, uniqueness, and
   convergence of infinite fixed points generated from a fixed first letter
   (`Substitution.existsUnique_fixed_actInf`, `Substitution.tendsto_pow_ofLetter_fixedPoint`),
   and commutation with iterates of the unit left shift `SymbolicDynamics.FullShift.shift 1`
   (`Substitution.exists_pos_shift_iterate_actInf`, `Substitution.exists_shift_iterate_actInf`).

## Main declarations

- `Combinatorics.Substitution`, `Combinatorics.Substitution.instFunLike`,
  `Combinatorics.Substitution.instMulHomClass`, `Combinatorics.Substitution.coe_mk`,
  `Combinatorics.Substitution.hom_ext`, `Combinatorics.Substitution.instOne`,
  `Combinatorics.Substitution.instMul`, `Combinatorics.Substitution.one_apply`,
  `Combinatorics.Substitution.mul_apply`, `Combinatorics.Substitution.instMonoid`.
- `Combinatorics.Substitution.ofLetterMap`, `Combinatorics.Substitution.ofLetterMap_def`,
  `Combinatorics.Substitution.ofLetterMap_apply_of`,
  `Combinatorics.Substitution.ofLetterMap_symm_apply`,
  `Combinatorics.Substitution.firstLetter`, `Combinatorics.Substitution.firstLetter_def`,
  `Combinatorics.Substitution.firstLetter_one`, `Combinatorics.Substitution.head_apply`,
  `Combinatorics.Substitution.firstLetter_mul`,
  `Combinatorics.Substitution.length_apply_eq_sum`,
  `Combinatorics.Substitution.one_le_length_apply`,
  `Combinatorics.Substitution.length_le_length_apply`.
- `Combinatorics.Substitution.actInf`, `Combinatorics.Substitution.actInf_prependWord_of`,
  `Combinatorics.Substitution.actInf_prependWord_wordToList`,
  `Combinatorics.Substitution.actInf_one`, `Combinatorics.Substitution.actInf_mul`,
  `Combinatorics.Substitution.actInf_zero`, `Combinatorics.Substitution.actExt`,
  `Combinatorics.Substitution.actExt_def`, `Combinatorics.Substitution.actExt_finite`,
  `Combinatorics.Substitution.actExt_infinite`, `Combinatorics.Substitution.actExt_ofLetter`,
  `Combinatorics.Substitution.actExt_one`, `Combinatorics.Substitution.actExt_mul`,
  `Combinatorics.Substitution.firstLetter_actExt`.
- `Combinatorics.Substitution.dist_actExt_le_two_pow_length`,
  `Combinatorics.Substitution.dist_actExt_le_of_firstLetter_eq`,
  `Combinatorics.Substitution.continuous_actExt`,
  `Combinatorics.Substitution.continuous_actInf`,
  `Combinatorics.tendsto_actExt_of_firstLetter_eq`.
- `Combinatorics.Substitution.IsPrefixFreeOnLetters`,
  `Combinatorics.Substitution.isPrefixFreeOnLetters_def`,
  `Combinatorics.Substitution.isPrefixFreeOnLetters_iff`,
  `Combinatorics.Substitution.injective_of_prefixFree`,
  `Combinatorics.Substitution.injective_actInf_of_prefixFree`,
  `Combinatorics.Substitution.injective_actExt_of_prefixFree`.
- `Combinatorics.Substitution.IsFixedLetterFree`,
  `Combinatorics.Substitution.isFixedLetterFree_def`,
  `Combinatorics.Substitution.isFixedLetterFree_iff`,
  `Combinatorics.Substitution.apply_of_firstLetter_eq_of_length_eq`,
  `Combinatorics.Substitution.exists_fixed_letter_iff_exists_fixed_word`,
  `Combinatorics.Substitution.existsUnique_fixed_actInf`,
  `Combinatorics.Substitution.tendsto_pow_ofLetter_fixedPoint`,
  `Combinatorics.Substitution.exists_pos_shift_iterate_actInf`,
  `Combinatorics.Substitution.exists_shift_iterate_actInf`.
-/

public section

open Filter Function Set Topology

namespace Combinatorics

/-! ### 1. Substitution Monoid and Algebraic Operations -/

/-- A non-erasing substitution on an alphabet `A`, defined as a semigroup endomorphism of
`FreeSemigroup A`. -/
@[ext]
structure Substitution (A : Type*) where
  /-- Underlying semigroup homomorphism `FreeSemigroup A →ₙ* FreeSemigroup A`. -/
  toMulHom : FreeSemigroup A →ₙ* FreeSemigroup A

namespace Substitution

section Algebraic
variable {A : Type*}

private lemma one_le_length_word (w : FreeSemigroup A) : 1 ≤ w.length :=
  Nat.succ_le_succ (Nat.zero_le _)

private lemma eq_of_head_of_length_eq_one {w : FreeSemigroup A} (h : w.length = 1) :
    w = .of w.head := by
  cases w with
  | mk a t =>
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by simpa [FreeSemigroup.length] using h)
    rfl

/-- Coercion of a substitution to a function `FreeSemigroup A → FreeSemigroup A`. -/
instance instFunLike : FunLike (Substitution A) (FreeSemigroup A) (FreeSemigroup A) where
  coe f := f.toMulHom
  coe_injective _ _ h := Substitution.ext (DFunLike.coe_injective h)

/-- Substitutions are multiplicative homomorphisms on `FreeSemigroup A`. -/
instance instMulHomClass : MulHomClass (Substitution A) (FreeSemigroup A) (FreeSemigroup A) where
  map_mul f := f.toMulHom.map_mul'

@[simp] theorem coe_mk (h : FreeSemigroup A →ₙ* FreeSemigroup A) : ⇑(⟨h⟩ : Substitution A) = h :=
  rfl

/-- Two substitutions agree if they agree on every single-letter word `.of a`. -/
theorem hom_ext {f g : Substitution A} (h : ∀ a : A, f (.of a) = g (.of a)) : f = g :=
  Substitution.ext (FreeSemigroup.hom_ext (funext h))

/-- Identity substitution on `A`. -/
instance instOne : One (Substitution A) := ⟨⟨MulHom.id (FreeSemigroup A)⟩⟩

/-- Composition of substitutions `(f * g) w = f (g w)`. -/
instance instMul : Mul (Substitution A) := ⟨fun f g ↦ ⟨f.toMulHom.comp g.toMulHom⟩⟩

@[simp, grind =] theorem one_apply (w : FreeSemigroup A) : (1 : Substitution A) w = w := rfl

@[simp, grind =] theorem mul_apply (f g : Substitution A) (w : FreeSemigroup A) :
    (f * g) w = f (g w) := rfl

/-- Monoid structure on `Substitution A` under functional composition. -/
instance instMonoid : Monoid (Substitution A) where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Canonical equivalence between letter assignments `A → FreeSemigroup A` and substitutions on
`A`, given by the universal property of `FreeSemigroup A`. -/
@[expose] def ofLetterMap : (A → FreeSemigroup A) ≃ Substitution A :=
  FreeSemigroup.lift.trans
    { toFun := Substitution.mk, invFun := Substitution.toMulHom,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Definitional unfolding of `Combinatorics.Substitution.ofLetterMap`. -/
theorem ofLetterMap_def (m : A → FreeSemigroup A) : ofLetterMap m = ⟨FreeSemigroup.lift m⟩ := rfl

@[simp, grind =] theorem ofLetterMap_apply_of (m : A → FreeSemigroup A) (a : A) :
    ofLetterMap m (.of a) = m a := rfl

@[simp, grind =] theorem ofLetterMap_symm_apply (f : Substitution A) (a : A) :
    ofLetterMap.symm f a = f (.of a) := rfl

/-- First-letter action `f[a]` of a substitution `f` on `a : A`, defined as `(f (.of a)).head`. -/
@[expose] def firstLetter (f : Substitution A) (a : A) : A := (f (.of a)).head

/-- Definitional unfolding of `Combinatorics.Substitution.firstLetter`. -/
theorem firstLetter_def (f : Substitution A) (a : A) : f.firstLetter a = (f (.of a)).head := rfl

@[simp, grind =] theorem firstLetter_one (a : A) : (1 : Substitution A).firstLetter a = a := rfl

/-- The first letter of `f w` depends only on the first letter of `w`. -/
theorem head_apply (f : Substitution A) (w : FreeSemigroup A) :
    (f w).head = f.firstLetter w.head :=
  FreeSemigroup.recOnMul w (fun _ ↦ rfl) fun _ _ _ _ ↦ by
    rw [map_mul, FreeSemigroup.head_mul, FreeSemigroup.head_mul]; rfl

@[simp, grind =] theorem firstLetter_mul (f g : Substitution A) (a : A) :
    (f * g).firstLetter a = f.firstLetter (g.firstLetter a) := by
  rw [firstLetter_def, mul_apply, head_apply]; rfl

/-- Length of `f w` as the sum of `(f (.of a)).length` over the letters of `w`. -/
theorem length_apply_eq_sum (f : Substitution A) (w : FreeSemigroup A) :
    (f w).length = ((wordToList w).map fun a ↦ (f (.of a)).length).sum :=
  FreeSemigroup.recOnMul w (fun _ ↦ by simp) fun _ _ _ ih ↦ by
    rw [map_mul, FreeSemigroup.length_mul, wordToList_mul, wordToList_of, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, ih]

/-- Every substitution image `f w` has length at least `1`. -/
theorem one_le_length_apply (f : Substitution A) (w : FreeSemigroup A) : 1 ≤ (f w).length :=
  one_le_length_word (f w)

/-- Substitutions are non-erasing: `w.length ≤ (f w).length` for every finite word `w`. -/
theorem length_le_length_apply (f : Substitution A) (w : FreeSemigroup A) :
    w.length ≤ (f w).length :=
  FreeSemigroup.recOnMul w (fun a ↦ by simpa using one_le_length_word (f (.of a))) fun a _ _ ih ↦ by
    rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of]
    have := one_le_length_word (f (.of a)); omega

end Algebraic

/-! ### 2. Actions on Infinite Words and Extended Words -/

section InfiniteAction
variable {A : Type*}

private def cumLen (f : Substitution A) (x : ℕ → A) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumLen f x m + (f (.of (x m))).length

private lemma strictMono_cumLen (f : Substitution A) (x : ℕ → A) : StrictMono (f.cumLen x) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    dsimp [cumLen]; have := one_le_length_word (f (.of (x m))); omega

private lemma exists_lt_cumLen_succ (f : Substitution A) (x : ℕ → A) (k : ℕ) :
    ∃ m, k < f.cumLen x (m + 1) :=
  ⟨k, ((f.strictMono_cumLen x).id_le k).trans_lt (f.strictMono_cumLen x (Nat.lt_succ_self k))⟩

private noncomputable def blockIdx (f : Substitution A) (x : ℕ → A) (k : ℕ) : ℕ := by
  classical exact Nat.find (f.exists_lt_cumLen_succ x k)

private lemma lt_cumLen_blockIdx_succ (f : Substitution A) (x : ℕ → A) (k : ℕ) :
    k < f.cumLen x (f.blockIdx x k + 1) := by
  classical exact Nat.find_spec (f.exists_lt_cumLen_succ x k)

private lemma cumLen_blockIdx_le (f : Substitution A) (x : ℕ → A) (k : ℕ) :
    f.cumLen x (f.blockIdx x k) ≤ k := by
  rcases eq_zero_or_pos (f.blockIdx x k) with h0 | hpos
  · simp [h0, cumLen]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : m < f.blockIdx x k := by omega
    have hnot : ¬ k < f.cumLen x (m + 1) := by
      classical exact Nat.find_min (f.exists_lt_cumLen_succ x k) hlt
    rw [hm]; exact not_lt.mp hnot

private lemma blockIdx_eq_iff (f : Substitution A) (x : ℕ → A) {m k : ℕ} :
    f.blockIdx x k = m ↔ f.cumLen x m ≤ k ∧ k < f.cumLen x (m + 1) := by
  refine ⟨?_, fun ⟨hle, hlt⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨f.cumLen_blockIdx_le x k, f.lt_cumLen_blockIdx_succ x k⟩
  · have hb_le := f.cumLen_blockIdx_le x k; have hb_lt := f.lt_cumLen_blockIdx_succ x k
    rcases lt_trichotomy (f.blockIdx x k) m with h | h | h
    · have := (f.strictMono_cumLen x).monotone (show f.blockIdx x k + 1 ≤ m by omega); omega
    · exact h
    · have := (f.strictMono_cumLen x).monotone (show m + 1 ≤ f.blockIdx x k by omega); omega

private lemma sub_cumLen_blockIdx_lt (f : Substitution A) (x : ℕ → A) (k : ℕ) :
    k - f.cumLen x (f.blockIdx x k) < (wordToList (f (.of (x (f.blockIdx x k))))).length := by
  rw [length_wordToList]
  have hle := f.cumLen_blockIdx_le x k; have hlt := f.lt_cumLen_blockIdx_succ x k
  dsimp [cumLen] at hlt; omega

/-- Action of a substitution `f` on one-sided infinite words `x : ℕ → A`, sending
`x 0, x 1, ...` to the infinite concatenation `f(x 0) f(x 1) ...`. -/
noncomputable def actInf (f : Substitution A) (x : ℕ → A) (k : ℕ) : A :=
  (wordToList (f (.of (x (f.blockIdx x k)))))[k - f.cumLen x (f.blockIdx x k)]'(
    f.sub_cumLen_blockIdx_lt x k)

private lemma actInf_cumLen_add (f : Substitution A) (x : ℕ → A) {m r : ℕ}
    (hr : r < (f (.of (x m))).length) :
    f.actInf x (f.cumLen x m + r) =
      (wordToList (f (.of (x m))))[r]'(by rwa [length_wordToList]) := by
  have hb : f.blockIdx x (f.cumLen x m + r) = m :=
    (f.blockIdx_eq_iff x).mpr ⟨Nat.le_add_right _ _, by dsimp [cumLen]; omega⟩
  dsimp only [actInf]; apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hb, Nat.add_sub_cancel_left]

private lemma cumLen_prependWord_singleton (f : Substitution A) (a : A) (x : ℕ → A) (m : ℕ) :
    f.cumLen (PiNat.prependWord [a] x) (m + 1) = (f (.of a)).length + f.cumLen x m := by
  induction m with
  | zero =>
    have h0 : PiNat.prependWord [a] x 0 = a :=
      PiNat.prependWord_apply_of_lt (w := [a]) (n := 0) (by simp)
    simp [cumLen, h0]
  | succ m ih =>
    have hm : PiNat.prependWord [a] x (m + 1) = x m := by
      simpa [Nat.add_comm] using PiNat.prependWord_apply_length_add [a] x m
    change f.cumLen (PiNat.prependWord [a] x) (m + 1) +
      (f (.of (PiNat.prependWord [a] x (m + 1)))).length =
      (f (.of a)).length + (f.cumLen x m + (f (.of (x m))).length)
    rw [ih, hm, Nat.add_assoc]

/-- Substitutions commute with prepending a single letter `[a]` to an infinite word `x`. -/
theorem actInf_prependWord_of (f : Substitution A) (a : A) (x : ℕ → A) :
    f.actInf (PiNat.prependWord [a] x) =
      PiNat.prependWord (wordToList (f (.of a))) (f.actInf x) := by
  ext k; rcases lt_or_ge k (f (.of a)).length with hk | hk
  · have h0 : PiNat.prependWord [a] x 0 = a :=
      PiNat.prependWord_apply_of_lt (w := [a]) (n := 0) (by simp)
    have hlhs := f.actInf_cumLen_add (PiNat.prependWord [a] x) (m := 0) (r := k) (by rwa [h0])
    dsimp only [cumLen] at hlhs; rw [Nat.zero_add] at hlhs
    rw [hlhs, PiNat.prependWord_apply_of_lt (w := wordToList (f (.of a)))
      (by rwa [length_wordToList])]
    apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, h0]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [PiNat.prependWord_apply_of_le (w := wordToList (f (.of a)))
      (by rw [length_wordToList]; omega), length_wordToList, Nat.add_sub_cancel_left]
    let m := f.blockIdx x j; let r := j - f.cumLen x m
    have hle_j : f.cumLen x m ≤ j := f.cumLen_blockIdx_le x j
    have hlt_j : j < f.cumLen x (m + 1) := f.lt_cumLen_blockIdx_succ x j
    have hj_eq : j = f.cumLen x m + r := (Nat.add_sub_of_le hle_j).symm
    have hr_lt : r < (f (.of (x m))).length := by dsimp [cumLen] at hlt_j; omega
    have hm_apply : PiNat.prependWord [a] x (m + 1) = x m := by
      simpa [Nat.add_comm] using PiNat.prependWord_apply_length_add [a] x m
    have hidx : (f (.of a)).length + j =
        f.cumLen (PiNat.prependWord [a] x) (m + 1) + r := by
      rw [f.cumLen_prependWord_singleton a x m, hj_eq, Nat.add_assoc]
    rw [hidx, f.actInf_cumLen_add (PiNat.prependWord [a] x) (by rwa [hm_apply]), hj_eq,
      f.actInf_cumLen_add x hr_lt]
    apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hm_apply]

/-- Substitutions commute with prepending the underlying list of any finite word
`w : FreeSemigroup A` to an infinite word `x`. -/
theorem actInf_prependWord_wordToList (f : Substitution A) (w : FreeSemigroup A) (x : ℕ → A) :
    f.actInf (PiNat.prependWord (wordToList w) x) =
      PiNat.prependWord (wordToList (f w)) (f.actInf x) :=
  FreeSemigroup.recOnMul w (fun a ↦ f.actInf_prependWord_of a x) fun a u _ ih ↦ by
    change f.actInf (PiNat.prependWord ([a] ++ wordToList u) x) = _
    rw [PiNat.prependWord_append, f.actInf_prependWord_of, ih, ← PiNat.prependWord_append,
      ← wordToList_mul, ← map_mul]

private lemma eq_prependWord_singleton (x : ℕ → A) :
    x = PiNat.prependWord [x 0] (fun j ↦ x (1 + j)) :=
  (PiNat.prependWord_eq_self (w := [x 0]) (y := x) fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rfl).symm

private lemma eq_prependWord_prefix (x : ℕ → A) (n : ℕ) :
    x = PiNat.prependWord
      (wordToList (wordOfList (List.ofFn fun i : Fin (n + 1) ↦ x i) (by simp)))
      (fun j ↦ x (n + 1 + j)) := by
  symm
  have hlen : (wordToList (wordOfList (List.ofFn fun i : Fin (n + 1) ↦ x i) (by simp))).length =
      n + 1 := by simp
  simpa [hlen] using (PiNat.prependWord_eq_self
    (w := wordToList (wordOfList (List.ofFn fun i : Fin (n + 1) ↦ x i) (by simp)))
    (y := x) fun i hi ↦ by simp only [wordToList_wordOfList, List.getElem_ofFn])

@[simp, grind =] theorem actInf_one (x : ℕ → A) : (1 : Substitution A).actInf x = x := by
  ext k; let p : FreeSemigroup A := wordOfList (List.ofFn fun i : Fin (k + 1) ↦ x i) (by simp)
  have hx := eq_prependWord_prefix x k; have hk : k < (wordToList p).length := by simp [p]
  have h1 := congrFun (congrArg (1 : Substitution A).actInf hx) k
  rw [actInf_prependWord_wordToList, one_apply, PiNat.prependWord_apply_of_lt hk] at h1
  have h2 := congrFun hx k; rw [PiNat.prependWord_apply_of_lt hk] at h2
  exact h1.trans h2.symm

@[simp, grind =] theorem actInf_mul (f g : Substitution A) (x : ℕ → A) :
    (f * g).actInf x = f.actInf (g.actInf x) := by
  ext k; let p : FreeSemigroup A := wordOfList (List.ofFn fun i : Fin (k + 1) ↦ x i) (by simp)
  have hx := eq_prependWord_prefix x k
  have hlen : k < (wordToList (f (g p))).length := by
    rw [length_wordToList]; have hp : p.length = k + 1 := by simp [p]
    have := g.length_le_length_apply p; have := f.length_le_length_apply (g p); omega
  have h1 := congrFun (congrArg (f * g).actInf hx) k
  rw [actInf_prependWord_wordToList, mul_apply, PiNat.prependWord_apply_of_lt hlen] at h1
  have h2 := congrFun (congrArg (fun z ↦ f.actInf (g.actInf z)) hx) k
  rw [g.actInf_prependWord_wordToList, f.actInf_prependWord_wordToList,
    PiNat.prependWord_apply_of_lt hlen] at h2
  exact h1.trans h2.symm

@[simp, grind =] theorem actInf_zero (f : Substitution A) (x : ℕ → A) :
    f.actInf x 0 = f.firstLetter (x 0) := by
  conv_lhs => rw [eq_prependWord_singleton x]
  rw [f.actInf_prependWord_of, PiNat.prependWord_apply_of_lt (w := wordToList (f (.of (x 0))))
    (by rw [length_wordToList]; exact f.one_le_length_apply _)]; rfl

/-- Extended action of a substitution `f` on `WordExt A = A⁺ ∪ A^ℕ`. -/
@[expose] noncomputable def actExt (f : Substitution A) : WordExt A → WordExt A
  | .finite w => .finite (f w) | .infinite x => .infinite (f.actInf x)

/-- Definitional unfolding of `Combinatorics.Substitution.actExt`. -/
theorem actExt_def (f : Substitution A) (u : WordExt A) :
    f.actExt u =
      match u with | .finite w => .finite (f w) | .infinite x => .infinite (f.actInf x) := rfl

@[simp, grind =] theorem actExt_finite (f : Substitution A) (w : FreeSemigroup A) :
    f.actExt (.finite w) = .finite (f w) := rfl

@[simp, grind =] theorem actExt_infinite (f : Substitution A) (x : ℕ → A) :
    f.actExt (.infinite x) = .infinite (f.actInf x) := rfl

/-- Evaluation of `f.actExt` on a single-letter extended word `WordExt.ofLetter a`. -/
theorem actExt_ofLetter (f : Substitution A) (a : A) :
    f.actExt (.ofLetter a) = .finite (f (.of a)) := rfl

@[simp, grind =] theorem actExt_one (u : WordExt A) : (1 : Substitution A).actExt u = u := by
  cases u <;> simp

@[simp, grind =] theorem actExt_mul (f g : Substitution A) (u : WordExt A) :
    (f * g).actExt u = f.actExt (g.actExt u) := by cases u <;> simp

@[simp, grind =] theorem firstLetter_actExt (f : Substitution A) (u : WordExt A) :
    (f.actExt u).firstLetter = f.firstLetter u.firstLetter := by cases u <;> simp [head_apply]

/-! ### 3. Ultrametric Contraction and Continuity -/

private lemma coord_eq_none_of_le {u : WordExt A} {m k : ℕ} (hm : u.coord m = none)
    (hmk : m ≤ k) : u.coord k = none := by
  cases u with
  | finite w => simp only [WordExt.coord_finite,
    List.getElem?_eq_none_iff] at hm ⊢; exact hm.trans hmk
  | infinite _ => simp at hm

private lemma coord_eq_of_dist_lt {u v : WordExt A} {n : ℕ} (h : dist u v < (1 / 2 : ℝ) ^ n)
    {i : ℕ} (hi : i ≤ n) : u.coord i = v.coord i := PiNat.apply_eq_of_dist_lt h hi

private lemma firstLetter_eq_of_dist_lt_one {u v : WordExt A} (h : dist u v < 1) :
    u.firstLetter = v.firstLetter := by
  simpa using coord_eq_of_dist_lt (n := 0) (by simpa using h) le_rfl

private lemma dist_le_two_pow_of_coord_eq {u v : WordExt A} {n : ℕ}
    (h : ∀ i < n, u.coord i = v.coord i) : dist u v ≤ 1 / 2 ^ n := by
  rw [← one_div_pow, dist_comm, WordExt.dist_eq_piNat]
  exact PiNat.mem_cylinder_iff_dist_le.mp fun i hi ↦ (h i hi).symm

private lemma coord_actExt_eq_of_prefix (f : Substitution A) {p : FreeSemigroup A} {u : WordExt A}
    (hu : ∀ i < p.length, u.coord i = (WordExt.finite p).coord i) {k : ℕ}
    (hk : k < (f p).length) :
    (f.actExt u).coord k = some ((wordToList (f p))[k]'(by rwa [length_wordToList])) := by
  cases u with
  | finite w =>
    have hlen_le : p.length ≤ w.length := by
      have hp_pos := one_le_length_word p; have hlast := hu (p.length - 1) (by omega)
      simp only [WordExt.coord_finite] at hlast
      have hlt : p.length - 1 < (wordToList w).length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge),
          List.getElem?_eq_getElem (by rw [length_wordToList]; omega)] at hlast; simp at hlast
      rw [length_wordToList] at hlt; omega
    have hpref : IsWordPrefix p w := by
      rw [isWordPrefix_iff, List.prefix_iff_eq_take]
      refine List.ext_getElem (by simp [Nat.min_eq_left hlen_le]) fun i hi1 _ ↦ ?_
      rw [length_wordToList] at hi1; have hi := hu i hi1
      rw [WordExt.coord_finite, WordExt.coord_finite,
        List.getElem?_eq_getElem (by rw [length_wordToList]; omega),
        List.getElem?_eq_getElem (by rwa [length_wordToList]), Option.some.injEq] at hi
      rw [List.getElem_take, hi]
    rcases isWordPrefix_iff_eq_or_exists_mul.mp hpref with rfl | ⟨c, rfl⟩
    · simp
    · simp only [actExt_finite, WordExt.coord_finite, map_mul, wordToList_mul]
      have hk' : k < (wordToList (f p)).length := by rwa [length_wordToList]
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left hk']
  | infinite x =>
    have hx_eq : x = PiNat.prependWord (wordToList p) (fun j ↦ x (p.length + j)) := by
      symm; have hp : (wordToList p).length = p.length := length_wordToList p
      simpa [hp] using (PiNat.prependWord_eq_self (w := wordToList p) (y := x) fun i hi ↦ by
        rw [length_wordToList] at hi; have h := hu i hi
        rw [WordExt.coord_infinite, WordExt.coord_finite,
          List.getElem?_eq_getElem (by rwa [length_wordToList])] at h
        exact Option.some.inj h)
    simp only [actExt_infinite, WordExt.coord_infinite, Option.some.injEq]
    conv_lhs => rw [hx_eq]
    rw [f.actInf_prependWord_wordToList,
      PiNat.prependWord_apply_of_lt (by rwa [length_wordToList])]

/-- If `u.firstLetter = v.firstLetter`, then
`dist (f.actExt u) (f.actExt v) ≤ 1 / 2 ^ (f (.of u.firstLetter)).length`. -/
theorem dist_actExt_le_two_pow_length (f : Substitution A) {u v : WordExt A}
    (h : u.firstLetter = v.firstLetter) :
    dist (f.actExt u) (f.actExt v) ≤ 1 / 2 ^ (f (.of u.firstLetter)).length := by
  refine dist_le_two_pow_of_coord_eq fun k hk ↦ ?_
  have hu : ∀ i < (FreeSemigroup.of u.firstLetter).length,
      u.coord i = (WordExt.finite (.of u.firstLetter)).coord i := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simp
  have hv : ∀ i < (FreeSemigroup.of u.firstLetter).length,
      v.coord i = (WordExt.finite (.of u.firstLetter)).coord i := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simp [← h]
  rw [f.coord_actExt_eq_of_prefix hu hk, f.coord_actExt_eq_of_prefix hv hk]

/-- If `u.firstLetter = v.firstLetter`, then `dist (f.actExt u) (f.actExt v) ≤ dist u v`. -/
theorem dist_actExt_le_of_firstLetter_eq (f : Substitution A) {u v : WordExt A}
    (h : u.firstLetter = v.firstLetter) :
    dist (f.actExt u) (f.actExt v) ≤ dist u v := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  have hne_c : u.coord ≠ v.coord := WordExt.coord_injective.ne hne
  let n := PiNat.firstDiff u.coord v.coord
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ PiNat.apply_firstDiff_ne hne_c (by
    change u.coord n = v.coord n; rw [h0]; simp [h])
  have hnot_none : ∀ i : Fin n, (u.coord i.1).isSome := fun i ↦ by
    rw [Option.isSome_iff_ne_none]; intro hnone_u
    have hnone_v : v.coord i.1 = none := by rw [← PiNat.apply_eq_of_lt_firstDiff i.2, hnone_u]
    exact PiNat.apply_firstDiff_ne hne_c ((coord_eq_none_of_le hnone_u i.2.le).trans
      (coord_eq_none_of_le hnone_v i.2.le).symm)
  let p : FreeSemigroup A :=
    wordOfList (List.ofFn fun i : Fin n ↦ (u.coord i.1).get (hnot_none i)) (by simp [hn_pos.ne'])
  have hp_len : p.length = n := by simp [p]
  have hu_pref : ∀ i < p.length, u.coord i = (WordExt.finite p).coord i := fun i hi ↦ by
    rw [hp_len] at hi; rw [WordExt.coord_finite, wordToList_wordOfList,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn,
      Option.some_get]
  have hv_pref : ∀ i < p.length, v.coord i = (WordExt.finite p).coord i := fun i hi ↦ by
    have heq : v.coord i = u.coord i :=
      (PiNat.apply_eq_of_lt_firstDiff (by omega : i < PiNat.firstDiff u.coord v.coord)).symm
    rw [heq, hu_pref i hi]
  have hdist_le : dist (f.actExt u) (f.actExt v) ≤ 1 / 2 ^ (f p).length :=
    dist_le_two_pow_of_coord_eq fun k hk ↦ by
      rw [f.coord_actExt_eq_of_prefix hu_pref hk, f.coord_actExt_eq_of_prefix hv_pref hk]
  rw [WordExt.dist_eq_of_ne hne]; refine hdist_le.trans ?_; rw [← one_div_pow, ← one_div_pow]
  exact pow_le_pow_of_le_one (by positivity) (by norm_num)
    (by simpa [hp_len] using f.length_le_length_apply p)

/-- Extended action `f.actExt : WordExt A → WordExt A` of any substitution `f` is continuous. -/
@[fun_prop] theorem continuous_actExt (f : Substitution A) : Continuous f.actExt := by
  refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun {v} hv ↦ ?_⟩
  exact (f.dist_actExt_le_of_firstLetter_eq
    (firstLetter_eq_of_dist_lt_one (hv.trans_le (min_le_left _ _)))).trans_lt
    (hv.trans_le (min_le_right _ _))

/-- Over a discrete alphabet `A`, `f.actInf : (ℕ → A) → (ℕ → A)` is continuous. -/
@[fun_prop] theorem continuous_actInf [TopologicalSpace A] [DiscreteTopology A]
    (f : Substitution A) : Continuous f.actInf := by
  rw [WordExt.isClosedEmbedding_infinite.isEmbedding.continuous_iff]
  exact f.continuous_actExt.comp WordExt.continuous_infinite

/-! ### 4. Prefix-Free Injectivity -/

/-- Prefix-freeness on distinct letters: for `a ≠ b`, `f (.of a)` is not a prefix of `f (.of b)`. -/
@[expose] def IsPrefixFreeOnLetters (f : Substitution A) : Prop :=
  ∀ a b : A, a ≠ b → ¬ IsWordPrefix (f (.of a)) (f (.of b))

/-- Definitional unfolding of `Combinatorics.Substitution.IsPrefixFreeOnLetters`. -/
theorem isPrefixFreeOnLetters_def (f : Substitution A) :
    f.IsPrefixFreeOnLetters = ∀ a b : A, a ≠ b → ¬ IsWordPrefix (f (.of a)) (f (.of b)) := rfl

@[simp, grind =] theorem isPrefixFreeOnLetters_iff {f : Substitution A} :
    f.IsPrefixFreeOnLetters ↔ ∀ a b : A, a ≠ b → ¬ IsWordPrefix (f (.of a)) (f (.of b)) := Iff.rfl

private lemma letter_eq_of_prefix_or_prefix {f : Substitution A} (hf : f.IsPrefixFreeOnLetters)
    {a b : A} (h : wordToList (f (.of a)) <+: wordToList (f (.of b)) ∨
      wordToList (f (.of b)) <+: wordToList (f (.of a))) : a = b := by
  by_contra hab; exact h.elim (hf a b hab) (hf b a (Ne.symm hab))

/-- If `f` is prefix-free on distinct letters, then `f` is injective on `FreeSemigroup A`. -/
theorem injective_of_prefixFree {f : Substitution A} (hf : f.IsPrefixFreeOnLetters) :
    Injective f := by
  intro u; refine FreeSemigroup.recOnMul u (fun a v hv ↦ ?_) (fun a u' _ ih v hv ↦ ?_)
  · refine FreeSemigroup.recOnMul v (fun b hv ↦ ?_) (fun b v' _ _ hv ↦ ?_) hv
    · exact congrArg _ (letter_eq_of_prefix_or_prefix hf (.inl (hv ▸ List.prefix_refl _)))
    · obtain rfl : a = b := letter_eq_of_prefix_or_prefix hf
        (.inr (isWordPrefix_iff.mp (isWordPrefix_iff_eq_or_exists_mul.mpr
          (.inr ⟨f v', by rwa [← map_mul]⟩))))
      have hlen := congrArg FreeSemigroup.length hv
      rw [map_mul, FreeSemigroup.length_mul] at hlen; have := f.one_le_length_apply v'; omega
  · refine FreeSemigroup.recOnMul v (fun b hv ↦ ?_) (fun b v' _ _ hv ↦ ?_) hv
    · obtain rfl : a = b := letter_eq_of_prefix_or_prefix hf
        (.inl (isWordPrefix_iff.mp (isWordPrefix_iff_eq_or_exists_mul.mpr
          (.inr ⟨f u', by rw [← hv, map_mul]⟩))))
      have hlen := congrArg FreeSemigroup.length hv
      rw [map_mul, FreeSemigroup.length_mul] at hlen; have := f.one_le_length_apply u'; omega
    · have hlist : wordToList (f (.of a)) ++ wordToList (f u') =
          wordToList (f (.of b)) ++ wordToList (f v') := by
        simpa only [map_mul, wordToList_mul] using congrArg wordToList hv
      have hpref : wordToList (f (.of a)) <+: wordToList (f (.of b)) ∨
          wordToList (f (.of b)) <+: wordToList (f (.of a)) := by
        rcases List.append_eq_append_iff.mp hlist with ⟨t, h1, _⟩ | ⟨t, h1, _⟩
        · exact .inl ⟨t, h1.symm⟩
        · exact .inr ⟨t, h1.symm⟩
      obtain rfl : a = b := letter_eq_of_prefix_or_prefix hf hpref
      rw [ih (wordToList_injective (List.append_cancel_left hlist))]

/-- If `f` is prefix-free on distinct letters, then `f.actInf` is injective on `ℕ → A`. -/
theorem injective_actInf_of_prefixFree {f : Substitution A} (hf : f.IsPrefixFreeOnLetters) :
    Injective f.actInf := by
  have hstep : ∀ {x y : ℕ → A}, f.actInf x = f.actInf y →
      x 0 = y 0 ∧ f.actInf (fun k ↦ x (1 + k)) = f.actInf (fun k ↦ y (1 + k)) := by
    intro x y hxy
    have hprep : PiNat.prependWord (wordToList (f (.of (x 0)))) (f.actInf fun k ↦ x (1 + k)) =
        PiNat.prependWord (wordToList (f (.of (y 0)))) (f.actInf fun k ↦ y (1 + k)) :=
      calc _ = f.actInf (PiNat.prependWord [x 0] fun k ↦ x (1 + k)) :=
                (f.actInf_prependWord_of _ _).symm
        _ = f.actInf x := congrArg f.actInf (eq_prependWord_singleton x).symm
        _ = f.actInf y := hxy
        _ = f.actInf (PiNat.prependWord [y 0] fun k ↦ y (1 + k)) :=
                congrArg f.actInf (eq_prependWord_singleton y)
        _ = _ := f.actInf_prependWord_of _ _
    have hmem_x := PiNat.prependWord_mem_wordCylinder (wordToList (f (.of (x 0))))
      (f.actInf fun k ↦ x (1 + k))
    have hmem_y : PiNat.prependWord (wordToList (f (.of (x 0)))) (f.actInf fun k ↦ x (1 + k)) ∈
        PiNat.wordCylinder (wordToList (f (.of (y 0)))) := by
      rw [hprep]; exact PiNat.prependWord_mem_wordCylinder _ _
    have h0 : x 0 = y 0 :=
      letter_eq_of_prefix_or_prefix hf (PiNat.prefix_or_prefix_of_mem_wordCylinder hmem_x hmem_y)
    exact ⟨h0, PiNat.prependWord_injective _ (h0 ▸ hprep)⟩
  intro x y hxy; ext n; induction n generalizing x y with
  | zero => exact (hstep hxy).1
  | succ n ih => simpa [Nat.add_comm] using ih (hstep hxy).2

/-- If `f` is prefix-free on distinct letters, then `f.actExt` is injective on `WordExt A`. -/
theorem injective_actExt_of_prefixFree {f : Substitution A} (hf : f.IsPrefixFreeOnLetters) :
    Injective f.actExt := by
  intro u v huv; cases u with
  | finite w₁ => cases v with
    | finite w₂ =>
      simp only [actExt_finite, WordExt.finite.injEq] at huv
      exact congrArg WordExt.finite (f.injective_of_prefixFree hf huv)
    | infinite _ => nomatch huv
  | infinite x₁ => cases v with
    | finite _ => nomatch huv
    | infinite x₂ =>
      simp only [actExt_infinite, WordExt.infinite.injEq] at huv
      exact congrArg WordExt.infinite (f.injective_actInf_of_prefixFree hf huv)

/-! ### 5. Fixed-Letter-Free Substitutions and Fixed Points -/

/-- A substitution `f` is fixed-letter-free if `f (.of a) ≠ .of a` for every letter `a : A`. -/
@[expose] def IsFixedLetterFree (f : Substitution A) : Prop :=
  ∀ a : A, f (.of a) ≠ .of a

/-- Definitional unfolding of `Combinatorics.Substitution.IsFixedLetterFree`. -/
theorem isFixedLetterFree_def (f : Substitution A) :
    f.IsFixedLetterFree = ∀ a : A, f (.of a) ≠ .of a := rfl

@[simp, grind =] theorem isFixedLetterFree_iff {f : Substitution A} :
    f.IsFixedLetterFree ↔ ∀ a : A, f (.of a) ≠ .of a := Iff.rfl

/-- If `f` preserves the length and first letter of `u`, then `f` fixes `u.head`. -/
theorem apply_of_firstLetter_eq_of_length_eq (f : Substitution A) {u : FreeSemigroup A}
    (hlen : (f u).length = u.length) (hhead : (f u).head = u.head) :
    f (.of u.head) = .of u.head := by
  refine FreeSemigroup.recOnMul u (fun a hlen hhead ↦ ?_) (fun a v _ _ hlen hhead ↦ ?_) hlen hhead
  · exact (eq_of_head_of_length_eq_one hlen).trans (congrArg FreeSemigroup.of hhead)
  · rw [FreeSemigroup.head_mul] at hhead ⊢; change f (.of a) = .of a
    have hh : (f (.of a)).head = a := by
      have h1 := f.head_apply (.of a * v); rw [hhead, FreeSemigroup.head_mul] at h1; exact h1.symm
    rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul,
      FreeSemigroup.length_of] at hlen
    have h1 := f.one_le_length_apply (.of a); have h2 := f.length_le_length_apply v
    have hlen1 : (f (.of a)).length = 1 := by omega
    exact (eq_of_head_of_length_eq_one hlen1).trans (congrArg FreeSemigroup.of hh)

/-- A substitution `f` fixes a letter in `A` iff it fixes a finite word in `FreeSemigroup A`. -/
theorem exists_fixed_letter_iff_exists_fixed_word (f : Substitution A) :
    (∃ a : A, f (.of a) = .of a) ↔ ∃ w : FreeSemigroup A, f w = w :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨.of a, ha⟩, fun ⟨w, hw⟩ ↦
    ⟨w.head, f.apply_of_firstLetter_eq_of_length_eq (congrArg _ hw) (congrArg _ hw)⟩⟩

private lemma exists_mul_of_isFixedLetterFree_firstLetter_eq {f : Substitution A}
    (hf : f.IsFixedLetterFree) {a : A} (ha : f.firstLetter a = a) :
    ∃ c : FreeSemigroup A, f (.of a) = .of a * c := by
  have hgt : 1 < (f (.of a)).length := by
    rcases eq_or_lt_of_le (f.one_le_length_apply (.of a)) with heq | hlt
    · exfalso
      exact isFixedLetterFree_iff.mp hf a
        (f.apply_of_firstLetter_eq_of_length_eq (u := .of a) (by simpa using heq.symm)
          (by simpa [firstLetter_def] using ha))
    · exact hlt
  obtain ⟨v, c, hv_len, hvc⟩ := exists_eq_mul_of_lt_length zero_lt_one hgt
  have hv_head : v.head = a := by
    have hhead := congrArg FreeSemigroup.head hvc
    rw [FreeSemigroup.head_mul, ← f.firstLetter_def, ha] at hhead; exact hhead.symm
  have hv_eq : v = .of a := by
    cases v with
    | mk b t =>
      obtain rfl : t = [] :=
        List.eq_nil_of_length_eq_zero (by simpa [FreeSemigroup.length] using hv_len)
      obtain rfl : b = a := hv_head
      rfl
  exact ⟨c, hv_eq ▸ hvc⟩

private lemma pow_length_and_tendsto_of_mul_suffix {f : Substitution A} {a : A}
    {c : FreeSemigroup A} (hc : f (.of a) = .of a * c) :
    ∃ x : ℕ → A, x 0 = a ∧ f.actInf x = x ∧
      (∀ n, n + 1 ≤ ((f ^ n) (.of a)).length) ∧
      Tendsto (fun n : ℕ ↦ (f ^ n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) := by
  have hstep : ∀ n : ℕ, (f ^ (n + 1)) (.of a) = (f ^ n) (.of a) * (f ^ n) c := fun n ↦ by
    rw [pow_succ, mul_apply, hc, map_mul]
  have hlen : ∀ n : ℕ, n + 1 ≤ ((f ^ n) (.of a)).length := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hstep n, FreeSemigroup.length_mul]
      have hpos := (f ^ n).one_le_length_apply c; omega
  have hpref : ∀ {m n : ℕ}, m ≤ n → ∀ {i : ℕ}, i < ((f ^ m) (.of a)).length →
      (wordToList ((f ^ m) (.of a)))[i]? = (wordToList ((f ^ n) (.of a)))[i]? := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro _ _; rfl
    | succ n hmn ih =>
      intro i hi
      rw [ih hi, hstep n, wordToList_mul, List.getElem?_append_left]
      rw [length_wordToList]
      have hmono : ((f ^ m) (.of a)).length ≤ ((f ^ n) (.of a)).length := by
        clear hi ih
        induction n, hmn using Nat.le_induction with
        | base => exact le_rfl
        | succ k _ ihk =>
          rw [hstep k, FreeSemigroup.length_mul]; exact ihk.trans (Nat.le_add_right _ _)
      exact hi.trans_le hmono
  have hk_lt : ∀ k : ℕ, k < ((f ^ (k + 1)) (.of a)).length := fun k ↦ by
    have := hlen (k + 1); omega
  let x : ℕ → A := fun k ↦
    (wordToList ((f ^ (k + 1)) (.of a)))[k]'(by rw [length_wordToList]; exact hk_lt k)
  have hlim : Tendsto (fun n : ℕ ↦ (f ^ n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) := by
    rw [WordExt.tendsto_iff_forall_coord]; intro k
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    rw [actExt_ofLetter, WordExt.coord_finite, WordExt.coord_infinite,
      ← hpref hn (hk_lt k), List.getElem?_eq_getElem]
  have hx0 : x 0 = a := by
    have h0 : (wordToList ((f ^ 0) (.of a)))[0]? = (wordToList ((f ^ 1) (.of a)))[0]? :=
      hpref (Nat.zero_le 1) (by simp)
    rw [pow_zero, one_apply, wordToList_of, List.getElem?_cons_zero,
      List.getElem?_eq_getElem (by rw [length_wordToList]; exact hk_lt 0)] at h0
    exact Option.some.inj h0.symm
  have hfx : f.actInf x = x := by
    have hlim_shift :
        Tendsto (fun n : ℕ ↦ (f ^ (n + 1)).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hlim_act : Tendsto (fun n : ℕ ↦ (f ^ (n + 1)).actExt (.ofLetter a)) atTop
        (𝓝 (.infinite (f.actInf x))) := by
      simpa only [pow_succ', actExt_mul, Function.comp_def,
        actExt_infinite] using (f.continuous_actExt.tendsto (.infinite x)).comp hlim
    exact WordExt.infinite.inj (tendsto_nhds_unique hlim_act hlim_shift)
  exact ⟨x, hx0, hfx, hlen, hlim⟩

end InfiniteAction
end Substitution

/-- Shared-first-letter convergence transfer for `(F n).actExt (xSeq n) → .infinite x`. -/
theorem tendsto_actExt_of_firstLetter_eq {A : Type*}
    {xSeq ySeq : ℕ → WordExt A} {x : ℕ → A}
    {F : ℕ → Substitution A} (hfirst : ∀ n, (xSeq n).firstLetter = (ySeq n).firstLetter)
    (hx : Tendsto (fun n ↦ (F n).actExt (xSeq n)) atTop (𝓝 (.infinite x)))
    (hlen : Tendsto (fun n ↦ (F n (.of (xSeq n).firstLetter)).length) atTop atTop) :
    Tendsto (fun n ↦ (F n).actExt (ySeq n)) atTop (𝓝 (.infinite x)) := by
  have hdist0 :
      Tendsto (fun n ↦ dist ((F n).actExt (ySeq n)) ((F n).actExt (xSeq n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp hlen)
    dsimp only [Function.comp_def]; rw [dist_comm, one_div_pow]
    exact (F n).dist_actExt_le_two_pow_length (hfirst n)
  rw [Metric.tendsto_nhds] at hx ⊢; intro ε hε
  filter_upwards [hdist0.eventually (gt_mem_nhds (half_pos hε)), hx (ε / 2) (half_pos hε)] with n
    hd1 hd2
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd1 hd2).trans_eq (add_halves ε))

namespace Substitution
section FixedPoints
variable {A : Type*}

/-- Every fixed-letter-free substitution `f` fixing the first letter `a` (`f.firstLetter a = a`)
admits a unique infinite fixed point `x : ℕ → A` starting with `a`. -/
theorem existsUnique_fixed_actInf {f : Substitution A} (hf : f.IsFixedLetterFree)
    {a : A} (ha : f.firstLetter a = a) :
    ∃! x : ℕ → A, x 0 = a ∧ f.actInf x = x := by
  obtain ⟨c, hc⟩ := exists_mul_of_isFixedLetterFree_firstLetter_eq hf ha
  obtain ⟨x, hx0, hfx, hlen, hlim⟩ := pow_length_and_tendsto_of_mul_suffix hc
  refine ⟨x, ⟨hx0, hfx⟩, fun y ⟨hy0, hfy⟩ ↦ ?_⟩
  have hy_pow : ∀ n : ℕ, (f ^ n).actExt (.infinite y) = .infinite y := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', actExt_mul, ih, actExt_infinite, hfy]
  have hlen_top :
      Tendsto (fun n : ℕ ↦ ((f ^ n) (.of (WordExt.ofLetter a).firstLetter)).length) atTop atTop :=
    tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨K, fun n hn ↦ by
      simpa using le_trans (by omega : K ≤ n + 1) (hlen n)⟩
  have hlim_y : Tendsto (fun n : ℕ ↦ (f ^ n).actExt (.infinite y)) atTop (𝓝 (.infinite x)) :=
    tendsto_actExt_of_firstLetter_eq (fun _ ↦ by simp [hy0]) hlim hlen_top
  have hconst_y : Tendsto (fun n : ℕ ↦ (f ^ n).actExt (.infinite y)) atTop (𝓝 (.infinite y)) := by
    simpa only [hy_pow] using tendsto_const_nhds
  exact WordExt.infinite.inj (tendsto_nhds_unique hconst_y hlim_y)

/-- If `f` is fixed-letter-free and fixes `x : ℕ → A` with `x 0 = a`, then the iterates
`(f ^ n).actExt (.ofLetter a)` converge to `.infinite x`. -/
theorem tendsto_pow_ofLetter_fixedPoint {f : Substitution A}
    (hf : f.IsFixedLetterFree) {a : A} {x : ℕ → A} (hx0 : x 0 = a) (hx : f.actInf x = x) :
    Tendsto (fun n : ℕ ↦ (f ^ n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) := by
  have ha : f.firstLetter a = a := by rw [← hx0, ← f.actInf_zero, hx]
  obtain ⟨c, hc⟩ := exists_mul_of_isFixedLetterFree_firstLetter_eq hf ha
  obtain ⟨x', hx0', hfx', -, hlim⟩ := pow_length_and_tendsto_of_mul_suffix hc
  obtain ⟨_, _, huniq⟩ := f.existsUnique_fixed_actInf hf ha
  rwa [(huniq x ⟨hx0, hx⟩).trans (huniq x' ⟨hx0', hfx'⟩).symm]

/-! ### 6. Commutation with Iterates of the Unit Left Shift -/

private lemma shift_one_iterate_apply (k : ℕ) (x : ℕ → A) (n : ℕ) :
    (SymbolicDynamics.FullShift.shift 1)^[k] x n = x (k + n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', SymbolicDynamics.FullShift.shift_apply, ih]
    congr 1; omega

/-- For any substitution `h`, infinite word `y : ℕ → A`, and positive shift count `0 < k`, there
exists a positive shift count `0 < ℓ` such that `h(σ^[k] y) = σ^[ℓ] (h y)`. -/
theorem exists_pos_shift_iterate_actInf (h : Substitution A) (y : ℕ → A) {k : ℕ} (hk : 0 < k) :
    ∃ ℓ : ℕ, 0 < ℓ ∧
      h.actInf ((SymbolicDynamics.FullShift.shift 1)^[k] y) =
        (SymbolicDynamics.FullShift.shift 1)^[ℓ] (h.actInf y) := by
  let xWord : FreeSemigroup A := wordOfList (List.ofFn fun i : Fin k ↦ y i) (by simp [hk.ne'])
  let z : ℕ → A := (SymbolicDynamics.FullShift.shift 1)^[k] y
  have hy_eq : PiNat.prependWord (wordToList xWord) z = y := by
    have hlen : (wordToList xWord).length = k := by simp [xWord]
    have hz_eq : (fun n ↦ y ((wordToList xWord).length + n)) = z := by
      ext n; dsimp only [z]; rw [hlen, shift_one_iterate_apply]
    rw [← hz_eq]
    exact PiNat.prependWord_eq_self fun i hi ↦ by simp [xWord]
  have hact_eq : h.actInf y = PiNat.prependWord (wordToList (h xWord)) (h.actInf z) := by
    rw [← hy_eq, h.actInf_prependWord_wordToList]
  refine ⟨(h xWord).length, h.one_le_length_apply xWord, ?_⟩
  ext n
  rw [shift_one_iterate_apply, hact_eq, ← length_wordToList (h xWord),
    PiNat.prependWord_apply_length_add]

/-- For any substitution `h`, infinite word `y : ℕ → A`, and shift count `k : ℕ`, there exists
`ℓ : ℕ` such that `h(σ^[k] y) = σ^[ℓ] (h y)`. -/
theorem exists_shift_iterate_actInf (h : Substitution A) (y : ℕ → A) (k : ℕ) :
    ∃ ℓ : ℕ,
      h.actInf ((SymbolicDynamics.FullShift.shift 1)^[k] y) =
        (SymbolicDynamics.FullShift.shift 1)^[ℓ] (h.actInf y) := by
  rcases eq_zero_or_pos k with rfl | hk
  · exact ⟨0, by simp⟩
  · rcases h.exists_pos_shift_iterate_actInf y hk with ⟨ℓ, _, hℓ⟩
    exact ⟨ℓ, hℓ⟩

end FixedPoints

end Substitution

end Combinatorics
