module

public import PaperLib.Combinatorics.Permutation.HookFactorization.Basic
public import PaperLib.Combinatorics.Derangements.Excedance

/-!
# Permutation Hook Factorization, `lec`, and One-Line Word Equivalence

This module specializes Gessel's hook factorization, rightmost hook factors, and the Foata--Han
`lec` statistic from `List` words to finite permutations `σ : Equiv.Perm (Fin n)` via their
one-line words `List.ofFn σ`:

1. **One-line word statistic bridges**:
   `PaperLib.List.wordDesCount_ofFn_perm` identifies `PaperLib.List.wordDesCount (List.ofFn σ)`
   with `σ.descentCount` (via `Equiv.Perm.descentCount_succ_eq_card_filter`),
   `PaperLib.List.wordInvCount_ofFn_perm` identifies `(List.ofFn σ).wordInvCount` with
   `(Finset.univ.inversions σ).card`, and `PaperLib.List.pairwise_le_ofFn_perm_iff` shows
   `(List.ofFn σ).Pairwise (· ≤ ·) ↔ σ = 1`.
2. **Permutation `lec` and rightmost hook accessors**:
   `PaperLib.Equiv.Perm.lec`, `PaperLib.Equiv.Perm.rightmostHook?`, and
   `PaperLib.Equiv.Perm.rightmostHook` lift the word-level invariants to `Equiv.Perm (Fin n)`,
   proving `PaperLib.Equiv.Perm.lec_eq_zero_iff`, `PaperLib.Equiv.Perm.rightmostHook?_isSome_iff`,
   `PaperLib.Equiv.Perm.rightmostHook_one`, `PaperLib.Equiv.Perm.length_rightmostHook_one`, and
   `PaperLib.Equiv.Perm.rightmostHook_mem_hookFactorization`.
3. **One-line word bijection**:
   `PaperLib.Equiv.Perm.permEquivNodupListFin n` gives the computable equivalence between
   `Equiv.Perm (Fin n)` and `{w : List (Fin n) // w.Nodup ∧ w.length = n}`, with `@[simp]`
   evaluation laws `PaperLib.Equiv.Perm.permEquivNodupListFin_apply` and
   `PaperLib.Equiv.Perm.ofFn_permEquivNodupListFin_symm`.
4. **Concrete permutation examples**:
   unnamed examples verify `18326457` (0-indexed `[0, 7, 2, 1, 5, 3, 4, 6] : List (Fin 8)`) and
   the identity permutation on `Fin 4`.

## Main definitions

- `PaperLib.Equiv.Perm.lec`: the Foata--Han `lec` statistic on `Equiv.Perm (Fin n)`.
- `PaperLib.Equiv.Perm.rightmostHook?`: optional rightmost hook on `Equiv.Perm (Fin n)`.
- `PaperLib.Equiv.Perm.rightmostHook`: rightmost hook factor on `Equiv.Perm (Fin n)`.
- `PaperLib.Equiv.Perm.permEquivNodupListFin`: computable equivalence between `Equiv.Perm (Fin n)`
  and duplicate-free `List (Fin n)` of length `n`.

## Main results

- `PaperLib.List.wordDesCount_ofFn_perm`, `PaperLib.List.wordInvCount_ofFn_perm`,
  `PaperLib.List.pairwise_le_ofFn_perm_iff`: one-line word statistic bridges for
  `Equiv.Perm (Fin n)`.
- `PaperLib.Equiv.Perm.lec_def`, `PaperLib.Equiv.Perm.lec_eq_zero_iff`,
  `PaperLib.Equiv.Perm.lec_one`, `PaperLib.Equiv.Perm.lec_pos_iff`: properties of
  `PaperLib.Equiv.Perm.lec`.
- `PaperLib.Equiv.Perm.rightmostHook?_def`, `PaperLib.Equiv.Perm.rightmostHook?_eq_none_iff`,
  `PaperLib.Equiv.Perm.rightmostHook?_isSome_iff`, `PaperLib.Equiv.Perm.rightmostHook?_one`,
  `PaperLib.Equiv.Perm.rightmostHook?_eq_some_iff`: characterization of
  `PaperLib.Equiv.Perm.rightmostHook?`.
- `PaperLib.Equiv.Perm.rightmostHook_def`, `PaperLib.Equiv.Perm.rightmostHook_one`,
  `PaperLib.Equiv.Perm.length_rightmostHook_one`,
  `PaperLib.Equiv.Perm.rightmostHook_eq_of_rightmostHook?`,
  `PaperLib.Equiv.Perm.length_rightmostHook_pos`,
  `PaperLib.Equiv.Perm.rightmostHook_mem_hookFactorization`,
  `PaperLib.Equiv.Perm.rightmostHook_isHook`, `PaperLib.Equiv.Perm.rightmostHook_nodup`: properties
  of `PaperLib.Equiv.Perm.rightmostHook`.
- `PaperLib.Equiv.Perm.permEquivNodupListFin_apply`,
  `PaperLib.Equiv.Perm.permEquivNodupListFin_symm_apply`,
  `PaperLib.Equiv.Perm.ofFn_permEquivNodupListFin_symm`: evaluation laws for
  `PaperLib.Equiv.Perm.permEquivNodupListFin`.

## References

- Dominique Foata, *On the Netto inversion number of a sequence*, Proceedings of the American
  Mathematical Society, 1968, DOI: `10.1090/s0002-9939-1968-0223256-9`.
- Dominique Foata and Marcel-Paul Schützenberger, *Major Index and Inversion Number of
  Permutations*, Mathematische Nachrichten, 1978, DOI: `10.1002/mana.19780830111`.
- Denis Chebikin, *Variations on Descents and Inversions in Permutations*, The Electronic Journal
  of Combinatorics, 2008, DOI: `10.37236/856`.
- Richard P. Stanley, *Enumerative Combinatorics*, Cambridge Studies in Advanced Mathematics,
  Cambridge University Press, 2011, DOI: `10.1017/cbo9781139058520`.
- Miklós Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC, 2022,
  DOI: `10.1201/9780429274107`.
-/

public section

namespace PaperLib.List

open _root_.List

section PermWordBridges

/-- The adjacent word descent count of the one-line word `List.ofFn σ` equals `σ.descentCount`. -/
@[simp, grind =]
theorem wordDesCount_ofFn_perm {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) :
    wordDesCount (_root_.List.ofFn σ) = σ.descentCount := by
  cases n with
  | zero => simp
  | succ m =>
    rw [wordDesCount_eq_card_filter, _root_.Equiv.Perm.descentCount_succ_eq_card_filter]
    let e : Fin ((_root_.List.ofFn σ).length - 1) ≃ Fin m := finCongr (by simp)
    have hget (k : ℕ) (hk : k < (_root_.List.ofFn σ).length) :
        (_root_.List.ofFn σ)[k] = σ ⟨k, (_root_.List.length_ofFn (f := σ)) ▸ hk⟩ := by
      rw [← _root_.List.get_eq_getElem (l := _root_.List.ofFn σ) (i := ⟨k, hk⟩),
        _root_.List.get_ofFn]
      rfl
    refine Finset.card_equiv e fun i ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget]
    rfl

/-- The word inversion count of the one-line word `List.ofFn σ` equals
`(Finset.univ.inversions σ).card`. -/
@[simp, grind =]
theorem wordInvCount_ofFn_perm {n : ℕ} (σ : _root_.Equiv.Perm (Fin n)) :
    (_root_.List.ofFn σ).wordInvCount = (Finset.univ.inversions σ).card := by
  rw [_root_.List.wordInvCount_def]
  let e : Fin (_root_.List.ofFn σ).length ≃ Fin n := finCongr (_root_.List.length_ofFn)
  refine Finset.card_equiv (_root_.Equiv.prodCongr e e) fun ⟨i, j⟩ ↦ ?_
  simp only [_root_.List.mem_wordInversions, Finset.mem_inversions, Finset.mem_univ, true_and,
    _root_.Equiv.prodCongr_apply, Prod.map_apply, _root_.List.get_ofFn]
  rfl

/-- The one-line word `List.ofFn σ` is weakly increasing if and only if `σ = 1`. -/
@[grind =]
theorem pairwise_le_ofFn_perm_iff {n : ℕ} {σ : _root_.Equiv.Perm (Fin n)} :
    (_root_.List.ofFn σ).Pairwise (· ≤ ·) ↔ σ = 1 := by
  constructor
  · intro h
    rw [← _root_.List.stdPerm_eq_one_iff, _root_.List.stdPerm_ofFn_perm] at h
    let e : Fin (_root_.List.ofFn σ).length ≃ Fin n := finCongr (_root_.List.length_ofFn)
    change e.symm.permCongr σ = 1 at h
    ext1 i
    have hi := DFunLike.congr_fun h (e.symm i)
    simpa [_root_.Equiv.permCongr_apply] using congrArg e hi
  · rintro rfl
    exact _root_.List.pairwise_ofFn.mpr fun _ _ hij ↦ hij.le

end PermWordBridges

end PaperLib.List

namespace PaperLib.Equiv.Perm

open _root_.Equiv.Perm

section PermHookStatistics

variable {n : ℕ}

/-- The Foata--Han `lec` statistic of a permutation `σ : Equiv.Perm (Fin n)`, defined as the
`lec` statistic of its one-line word `List.ofFn σ`. -/
def lec (σ : _root_.Equiv.Perm (Fin n)) : ℕ := PaperLib.List.lec (List.ofFn σ)

theorem lec_def (σ : _root_.Equiv.Perm (Fin n)) :
    lec σ = PaperLib.List.lec (List.ofFn σ) := by rfl

/-- Optional rightmost hook factor of a permutation `σ : Equiv.Perm (Fin n)`. -/
def rightmostHook? (σ : _root_.Equiv.Perm (Fin n)) : Option (List (Fin n)) :=
  PaperLib.List.rightmostHook? (List.ofFn σ)

theorem rightmostHook?_def (σ : _root_.Equiv.Perm (Fin n)) :
    rightmostHook? σ = PaperLib.List.rightmostHook? (List.ofFn σ) := by rfl

/-- Rightmost hook factor of a permutation `σ : Equiv.Perm (Fin n)` (returning the entire
one-line word `List.finRange n` when `σ = 1`). -/
def rightmostHook (σ : _root_.Equiv.Perm (Fin n)) : List (Fin n) :=
  PaperLib.List.rightmostHookFactor (List.ofFn σ)

theorem rightmostHook_def (σ : _root_.Equiv.Perm (Fin n)) :
    rightmostHook σ = PaperLib.List.rightmostHookFactor (List.ofFn σ) := by rfl

@[simp, grind =]
theorem lec_eq_zero_iff {σ : _root_.Equiv.Perm (Fin n)} : lec σ = 0 ↔ σ = 1 := by
  rw [lec_def, PaperLib.List.lec_eq_zero_iff, PaperLib.List.pairwise_le_ofFn_perm_iff]

@[simp, grind =]
theorem lec_one (n : ℕ) : lec (1 : _root_.Equiv.Perm (Fin n)) = 0 :=
  lec_eq_zero_iff.mpr rfl

/-- A permutation has strictly positive `lec` if and only if it is not the identity. -/
theorem lec_pos_iff {σ : _root_.Equiv.Perm (Fin n)} : 0 < lec σ ↔ σ ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, lec_eq_zero_iff]

@[simp, grind =]
theorem rightmostHook?_eq_none_iff {σ : _root_.Equiv.Perm (Fin n)} :
    rightmostHook? σ = none ↔ σ = 1 := by
  rw [rightmostHook?_def, PaperLib.List.rightmostHook?_eq_none_iff,
    PaperLib.List.pairwise_le_ofFn_perm_iff]

@[simp, grind =]
theorem rightmostHook?_one (n : ℕ) : rightmostHook? (1 : _root_.Equiv.Perm (Fin n)) = none :=
  rightmostHook?_eq_none_iff.mpr rfl

@[simp, grind =]
theorem rightmostHook?_isSome_iff {σ : _root_.Equiv.Perm (Fin n)} :
    (rightmostHook? σ).isSome ↔ σ ≠ 1 := by
  rw [rightmostHook?_def, PaperLib.List.rightmostHook?_isSome_iff,
    PaperLib.List.pairwise_le_ofFn_perm_iff]

/-- Complete characterization of `rightmostHook? σ = some hk`. -/
theorem rightmostHook?_eq_some_iff {σ : _root_.Equiv.Perm (Fin n)} {hk : List (Fin n)} :
    rightmostHook? σ = some hk ↔
      ∃ pref, pref ++ hk = List.ofFn σ ∧ PaperLib.List.IsHook hk := by
  rw [rightmostHook?_def, PaperLib.List.rightmostHook?_eq_some_iff]

@[simp, grind =]
theorem rightmostHook_one (n : ℕ) :
    rightmostHook (1 : _root_.Equiv.Perm (Fin n)) = List.finRange n := by
  rw [rightmostHook_def, PaperLib.List.rightmostHookFactor_of_pairwise
    (PaperLib.List.pairwise_le_ofFn_perm_iff.mpr rfl)]
  refine List.ext_getElem (by simp) fun i hi _ ↦ by simp

@[grind =]
theorem length_rightmostHook_one (n : ℕ) :
    (rightmostHook (1 : _root_.Equiv.Perm (Fin n))).length = n := by
  rw [rightmostHook_one, List.length_finRange]

/-- Whenever `rightmostHook? σ = some hk`, `rightmostHook σ` equals `hk`. -/
theorem rightmostHook_eq_of_rightmostHook? {σ : _root_.Equiv.Perm (Fin n)} {hk : List (Fin n)}
    (h : rightmostHook? σ = some hk) : rightmostHook σ = hk :=
  PaperLib.List.rightmostHookFactor_eq_of_rightmostHook? (by rwa [rightmostHook?_def] at h)

/-- On any non-empty domain `0 < n`, `rightmostHook σ` has strictly positive length. -/
theorem length_rightmostHook_pos (hn : 0 < n) (σ : _root_.Equiv.Perm (Fin n)) :
    0 < (rightmostHook σ).length := by
  rw [rightmostHook_def]
  refine PaperLib.List.length_rightmostHookFactor_pos ?_
  intro h0
  have hlen : (List.ofFn σ).length = 0 := by rw [h0, List.length_nil]
  rw [List.length_ofFn] at hlen
  omega

/-- For every non-identity permutation `σ ≠ 1`, `rightmostHook σ` appears in the hook factor list
`(PaperLib.List.hookFactorization (List.ofFn σ)).2`. -/
theorem rightmostHook_mem_hookFactorization {σ : _root_.Equiv.Perm (Fin n)} (h : σ ≠ 1) :
    rightmostHook σ ∈ (PaperLib.List.hookFactorization (List.ofFn σ)).2 := by
  rw [rightmostHook_def]
  exact PaperLib.List.rightmostHookFactor_mem_hookFactorization
    (mt PaperLib.List.pairwise_le_ofFn_perm_iff.mp h)

/-- For every non-identity permutation `σ ≠ 1`, `rightmostHook σ` is a hook. -/
theorem rightmostHook_isHook {σ : _root_.Equiv.Perm (Fin n)} (h : σ ≠ 1) :
    PaperLib.List.IsHook (rightmostHook σ) :=
  PaperLib.List.hookFactorization_snd_isHook (List.ofFn σ) _
    (rightmostHook_mem_hookFactorization h)

/-- For every permutation `σ : Equiv.Perm (Fin n)`, `rightmostHook σ` is duplicate-free. -/
theorem rightmostHook_nodup (σ : _root_.Equiv.Perm (Fin n)) : (rightmostHook σ).Nodup := by
  rw [rightmostHook_def]
  exact PaperLib.List.rightmostHookFactor_nodup (List.nodup_ofFn.mpr σ.injective)

end PermHookStatistics

section OneLineWordBijection

/-- Computable equivalence between permutations `Equiv.Perm (Fin n)` and duplicate-free lists of
length `n` over `Fin n`, sending `σ` to its one-line word `List.ofFn σ`. -/
def permEquivNodupListFin (n : ℕ) :
    _root_.Equiv.Perm (Fin n) ≃ {w : List (Fin n) // w.Nodup ∧ w.length = n} where
  toFun σ := ⟨List.ofFn σ, List.nodup_ofFn.mpr σ.injective, List.length_ofFn⟩
  invFun w :=
    have hmem : ∀ v : Fin n, v ∈ w.1 := fun v ↦ by
      have hcard : w.1.toFinset.card = (Finset.univ : Finset (Fin n)).card := by
        rw [List.toFinset_card_of_nodup w.2.1, w.2.2, Finset.card_univ, Fintype.card_fin]
      rw [← List.mem_toFinset, Finset.eq_univ_of_card w.1.toFinset hcard]
      exact Finset.mem_univ v
    { toFun := fun i ↦ w.1[i.val]'(i.isLt.trans_eq w.2.2.symm)
      invFun := fun v ↦ ⟨w.1.idxOf v, (List.idxOf_lt_length_iff.mpr (hmem v)).trans_eq w.2.2⟩
      left_inv := fun i ↦ Fin.ext (w.2.1.idxOf_getElem i.val (i.isLt.trans_eq w.2.2.symm))
      right_inv := fun v ↦ List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem v)) }
  left_inv σ := by
    ext i
    simp
  right_inv w := Subtype.ext <| List.ext_getElem (by simp [w.2.2]) fun i hi _ ↦ by simp

@[simp, grind =]
theorem permEquivNodupListFin_apply (n : ℕ) (σ : _root_.Equiv.Perm (Fin n)) :
    (permEquivNodupListFin n σ).1 = List.ofFn σ := by rfl

@[simp, grind =]
theorem permEquivNodupListFin_symm_apply (n : ℕ)
    (w : {w : List (Fin n) // w.Nodup ∧ w.length = n}) (i : Fin n) :
    (permEquivNodupListFin n).symm w i = w.1[i.val]'(i.isLt.trans_eq w.2.2.symm) := by rfl

@[simp, grind =]
theorem ofFn_permEquivNodupListFin_symm (n : ℕ)
    (w : {w : List (Fin n) // w.Nodup ∧ w.length = n}) :
    List.ofFn ((permEquivNodupListFin n).symm w) = w.1 :=
  congrArg Subtype.val ((permEquivNodupListFin n).apply_symm_apply w)

end OneLineWordBijection

section ConcreteExamples

/- Concrete example for the 0-indexed `Fin 8` permutation `18326457` (one-line word
`[0, 7, 2, 1, 5, 3, 4, 6]`): `σ ≠ 1`, `σ.descentCount = 3`, `(Finset.univ.inversions σ).card = 9`,
`lec σ = 3`, `rightmostHook? σ = some [5, 3, 4, 6]`, and `rightmostHook σ = [5, 3, 4, 6]`. -/
example :
    let σ : _root_.Equiv.Perm (Fin 8) :=
      (permEquivNodupListFin 8).symm ⟨[0, 7, 2, 1, 5, 3, 4, 6], by decide, rfl⟩
    List.ofFn σ = [0, 7, 2, 1, 5, 3, 4, 6] ∧
      σ ≠ 1 ∧
      σ.descentCount = 3 ∧
      (Finset.univ.inversions σ).card = 9 ∧
      lec σ = 3 ∧
      rightmostHook? σ = some [5, 3, 4, 6] ∧
      rightmostHook σ = [5, 3, 4, 6] ∧
      rightmostHook σ ∈ (PaperLib.List.hookFactorization (List.ofFn σ)).2 := by
  intro σ
  have hword : List.ofFn σ = [0, 7, 2, 1, 5, 3, 4, 6] :=
    ofFn_permEquivNodupListFin_symm 8 _
  have hne : σ ≠ 1 := by
    intro h1
    have h0 := congrArg (fun τ : _root_.Equiv.Perm (Fin 8) ↦ τ 1) h1
    simp only [σ, permEquivNodupListFin_symm_apply, one_apply] at h0
    revert h0; decide
  have hdes : σ.descentCount = 3 := by
    rw [← PaperLib.List.wordDesCount_ofFn_perm, hword,
      PaperLib.List.wordDesCount_eq_card_filter]
    decide
  have hinv : (Finset.univ.inversions σ).card = 9 := by
    rw [← PaperLib.List.wordInvCount_ofFn_perm, hword]
    simp only [List.wordInvCount_cons, List.wordInvCount_nil, List.countP_cons, List.countP_nil]
    decide
  have hhook1 : PaperLib.List.IsHook ([2, 1] : List (Fin 8)) := by
    rw [PaperLib.List.isHook_cons_cons]
    decide
  have hhook2 : PaperLib.List.IsHook ([5, 3, 4, 6] : List (Fin 8)) := by
    rw [PaperLib.List.isHook_cons_cons]
    decide
  have hhf : PaperLib.List.hookFactorization ([0, 7, 2, 1, 5, 3, 4, 6] : List (Fin 8)) =
      ([0, 7], [[2, 1], [5, 3, 4, 6]]) := by
    refine (PaperLib.List.eq_hookFactorization_of_spec ?_ ?_ ?_).symm
    · decide
    · intro hk hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> assumption
    · rfl
  have hlec : lec σ = 3 := by
    rw [lec_def, hword, PaperLib.List.lec_def, hhf]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.wordInvCount_cons, List.wordInvCount_nil, List.countP_cons, List.countP_nil]
    decide
  have hrq : rightmostHook? σ = some [5, 3, 4, 6] := by
    rw [rightmostHook?_def, hword]
    exact PaperLib.List.rightmostHook?_append_isHook [0, 7, 2, 1] hhook2
  have hrf : rightmostHook σ = [5, 3, 4, 6] := rightmostHook_eq_of_rightmostHook? hrq
  have hmem : rightmostHook σ ∈ (PaperLib.List.hookFactorization (List.ofFn σ)).2 :=
    rightmostHook_mem_hookFactorization hne
  exact ⟨hword, hne, hdes, hinv, hlec, hrq, hrf, hmem⟩

/- Identity permutation example on `Fin 4`: `lec = 0`, `rightmostHook? = none`,
`rightmostHook = [0, 1, 2, 3]`, and `rightmostHook.length = 4`. -/
example :
    lec (1 : _root_.Equiv.Perm (Fin 4)) = 0 ∧
      rightmostHook? (1 : _root_.Equiv.Perm (Fin 4)) = none ∧
      rightmostHook (1 : _root_.Equiv.Perm (Fin 4)) = [0, 1, 2, 3] ∧
      (rightmostHook (1 : _root_.Equiv.Perm (Fin 4))).length = 4 := by
  refine ⟨lec_one 4, rightmostHook?_one 4, ?_, length_rightmostHook_one 4⟩
  rw [rightmostHook_one]
  decide

end ConcreteExamples

end PaperLib.Equiv.Perm
