module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.MapSurgery
public import PaperLib.GroupTheory.SmallCancellation.FreeProduct

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Free-Product Letter Words, Subdivisions, and Map Surgery Primitives

Defines non-identity factor letters (`Monoid.CoprodI.Letter`) over an indexed free product
`Monoid.CoprodI H`, reduced and cyclically reduced letter lists, single-factor relation words
(`Monoid.CoprodI.IsFactorWord`), block subdivisions of cyclically reduced relators
(`Monoid.CoprodI.IsSubdivisionOf`), products of relator conjugates (`Monoid.CoprodI.IsProdConj`),
and face-word formulas under edge deletion and spur deletion on combinatorial maps.

## Main declarations

* `Monoid.CoprodI.Letter`, `Monoid.CoprodI.invLetter`, `Monoid.CoprodI.evalLetter`,
  `Monoid.CoprodI.evalLetters`, `Monoid.CoprodI.invLetters`, `Monoid.CoprodI.wordToLetters`:
  non-identity factor letters and their evaluation in `Monoid.CoprodI H`.
* `Monoid.CoprodI.IsFactorWord`, `Monoid.CoprodI.IsSubdivisionOf`: single-factor relation words
  and block subdivisions of cyclically reduced relators.
* `Monoid.CoprodI.IsProdConj`, `Monoid.CoprodI.exists_isProdConj_of_mem_normalClosure`: products of
  conjugates of relators.
* `Monoid.CoprodI.rawArcWord`, `Monoid.CoprodI.rawFaceWord`,
  `Monoid.CoprodI.deleteEdge_merged_faceWord`, `Monoid.CoprodI.deleteSpur_core_fp`: arc/face word
  primitives and combinatorial map surgery formulas.
-/

@[expose] public section

namespace Monoid.CoprodI

open Group

section Letters

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- A non-identity factor letter in the free product `Monoid.CoprodI H`. -/
abbrev Letter (H : I → Type*) [∀ i, Group (H i)] := Σ i : I, {g : H i // g ≠ 1}

/-- Formal inverse of a non-identity factor letter. -/
def invLetter (a : Letter H) : Letter H :=
  ⟨a.1, ⟨a.2.1⁻¹, inv_ne_one.mpr a.2.2⟩⟩

/-- Definitional unfolding of `Monoid.CoprodI.invLetter`. -/
theorem invLetter_def (a : Letter H) :
    invLetter a = ⟨a.1, ⟨a.2.1⁻¹, inv_ne_one.mpr a.2.2⟩⟩ := rfl

/-- `invLetter` is an involution. -/
@[simp] theorem invLetter_invLetter (a : Letter H) : invLetter (invLetter a) = a := by
  rcases a with ⟨i, ⟨g, hg⟩⟩
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (inv_inv g)))

/-- `invLetter` preserves the factor index. -/
@[simp] theorem invLetter_fst (a : Letter H) : (invLetter a).1 = a.1 := rfl

/-- Evaluate a `Letter H` in `Monoid.CoprodI H`. -/
def evalLetter (a : Letter H) : CoprodI H :=
  of a.2.1

/-- Definitional unfolding of `Monoid.CoprodI.evalLetter`. -/
theorem evalLetter_def (a : Letter H) : evalLetter a = of a.2.1 := rfl

/-- Evaluating `invLetter a` yields `(evalLetter a)⁻¹`. -/
@[simp] theorem evalLetter_invLetter (a : Letter H) :
    evalLetter (invLetter a) = (evalLetter a)⁻¹ :=
  map_inv (of (i := a.1)) a.2.1

/-- `evalLetter a` is never `1`. -/
theorem evalLetter_ne_one (a : Letter H) : evalLetter a ≠ 1 := fun h ↦
  a.2.2 (of_injective a.1 (by simpa [evalLetter] using h))

/-- Two letters multiply to `1` iff the second is the formal inverse of the first. -/
theorem evalLetter_mul_eq_one_iff {a b : Letter H} :
    evalLetter a * evalLetter b = 1 ↔ b = invLetter a := by
  constructor
  · intro h
    rcases a with ⟨i, ⟨g, hg⟩⟩; rcases b with ⟨j, ⟨k, hk⟩⟩
    rcases (of_mul_of_eq_one_iff hg hk).mp h with ⟨rfl, hgk⟩
    have hkeq : k = g⁻¹ := eq_inv_of_mul_eq_one_right hgk
    subst hkeq; rfl
  · rintro rfl; simp

/-- Evaluate a list of non-identity factor letters in `Monoid.CoprodI H`. -/
def evalLetters (L : List (Letter H)) : CoprodI H :=
  (L.map evalLetter).prod

/-- Definitional unfolding of `Monoid.CoprodI.evalLetters`. -/
theorem evalLetters_def (L : List (Letter H)) : evalLetters L = (L.map evalLetter).prod := rfl

/-- Empty letter list evaluates to `1`. -/
@[simp] theorem evalLetters_nil : evalLetters ([] : List (Letter H)) = 1 := rfl

/-- Single-letter list evaluates to `evalLetter`. -/
theorem evalLetters_singleton (a : Letter H) : evalLetters [a] = evalLetter a := by
  simp [evalLetters]

/-- `evalLetters` on `cons`. -/
@[simp] theorem evalLetters_cons (a : Letter H) (L : List (Letter H)) :
    evalLetters (a :: L) = evalLetter a * evalLetters L := by
  simp [evalLetters]

/-- `evalLetters` turns concatenation into multiplication. -/
@[simp] theorem evalLetters_append (L₁ L₂ : List (Letter H)) :
    evalLetters (L₁ ++ L₂) = evalLetters L₁ * evalLetters L₂ := by
  simp [evalLetters]

/-- `evalLetters` on `List.flatten`. -/
@[simp] theorem evalLetters_flatten (B : List (List (Letter H))) :
    evalLetters B.flatten = (B.map evalLetters).prod := by
  induction B with
  | nil => rfl
  | cons x t ih => simp [ih]

/-- Formal inverse of a list of factor letters. -/
def invLetters (L : List (Letter H)) : List (Letter H) :=
  (L.map invLetter).reverse

/-- Definitional unfolding of `Monoid.CoprodI.invLetters`. -/
theorem invLetters_def (L : List (Letter H)) : invLetters L = (L.map invLetter).reverse := rfl

/-- `invLetters` on the empty list. -/
@[simp] theorem invLetters_nil : invLetters ([] : List (Letter H)) = [] := rfl

/-- `invLetters` on a singleton list. -/
theorem invLetters_singleton (a : Letter H) : invLetters [a] = [invLetter a] := rfl

/-- `invLetters` on `cons`. -/
@[simp] theorem invLetters_cons (a : Letter H) (L : List (Letter H)) :
    invLetters (a :: L) = invLetters L ++ [invLetter a] := by
  simp [invLetters]

/-- Length of `invLetters L`. -/
@[simp] theorem invLetters_length (L : List (Letter H)) : (invLetters L).length = L.length := by
  simp [invLetters]

/-- Indexing into `invLetters L`. -/
theorem invLetters_getElem (L : List (Letter H)) {i : ℕ} (hi : i < (invLetters L).length) :
    (invLetters L)[i] =
      invLetter (L[L.length - 1 - i]'(by rw [invLetters_length] at hi; omega)) := by
  simp [invLetters]

/-- `invLetters` reverses concatenation. -/
@[simp] theorem invLetters_append (L₁ L₂ : List (Letter H)) :
    invLetters (L₁ ++ L₂) = invLetters L₂ ++ invLetters L₁ := by
  simp [invLetters]

/-- `invLetters` is an involution. -/
@[simp] theorem invLetters_invLetters (L : List (Letter H)) : invLetters (invLetters L) = L := by
  simp [invLetters, List.map_reverse, Function.comp_def]

/-- Evaluating `invLetters L` yields `(evalLetters L)⁻¹`. -/
@[simp] theorem evalLetters_invLetters (L : List (Letter H)) :
    evalLetters (invLetters L) = (evalLetters L)⁻¹ := by
  induction L with
  | nil => simp [invLetters, evalLetters]
  | cons a t ih =>
    simp only [invLetters_cons, evalLetters_append, evalLetters_cons, evalLetters_nil, mul_one,
      evalLetter_invLetter, ih, mul_inv_rev]

/-- Word length of `evalLetters L` is at most `L.length`. -/
theorem wordLen_evalLetters_le (L : List (Letter H)) : wordLen (evalLetters L) ≤ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [evalLetters_cons, List.length_cons]
    have h1 := wordLen_mul_le (evalLetter a) (evalLetters t)
    have h2 : wordLen (evalLetter a) = 1 := wordLen_of_ne_one a.2.2
    omega

/-- A list whose letters all lie in the same factor `i` evaluates to `of g` for some `g : H i`. -/
theorem evalLetters_mem_factor {L : List (Letter H)} {i : I} (h : ∀ a ∈ L, a.1 = i) :
    ∃ g : H i, evalLetters L = of g := by
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons a t ih =>
    have ha : a.1 = i := h a (by simp)
    rcases ih (fun b hb ↦ h b (by simp [hb])) with ⟨g, hg⟩
    rcases a with ⟨j, ⟨x, _⟩⟩; dsimp only at ha; subst ha
    exact ⟨x * g, by simp [evalLetter, hg, map_mul]⟩

/-- A list whose letters all lie in a single factor has `wordLen (evalLetters L) ≤ 1`. -/
theorem wordLen_evalLetters_le_one_of_same_factor {L : List (Letter H)} {i : I}
    (h : ∀ a ∈ L, a.1 = i) : wordLen (evalLetters L) ≤ 1 := by
  obtain ⟨g, hg⟩ := evalLetters_mem_factor h
  exact hg ▸ wordLen_le_one_iff.mpr (Or.inr ⟨i, g, rfl⟩)

/-- Convert a reduced `Word H` into a list of `Letter H` with no adjacent same-factor entries. -/
def wordToLetters (wd : Word H) : List (Letter H) :=
  wd.toList.pmap (fun l hl ↦ ⟨l.1, ⟨l.2, hl⟩⟩) wd.ne_one

/-- Length of `wordToLetters wd` equals `wd.toList.length`. -/
@[simp] theorem wordToLetters_length (wd : Word H) :
    (wordToLetters wd).length = wd.toList.length := by
  simp [wordToLetters]

/-- Mapping `wordToLetters wd` back to `Σ i, H i` recovers `wd.toList`. -/
private lemma wordToLetters_map (wd : Word H) :
    (wordToLetters wd).map (fun a : Letter H ↦ (⟨a.1, a.2.1⟩ : Σ i, H i)) = wd.toList := by
  have haux : ∀ (l : List (Σ i, H i)) (hl : ∀ x ∈ l, x.2 ≠ 1),
      (l.pmap (fun x hx ↦ (⟨x.1, ⟨x.2, hx⟩⟩ : Letter H)) hl).map
        (fun a : Letter H ↦ (⟨a.1, a.2.1⟩ : Σ i, H i)) = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hl; simp only [List.pmap_cons, List.map_cons]
      exact congrArg (a :: ·) (ih _)
  exact haux wd.toList wd.ne_one

/-- The forgetful map `Letter H → Σ i, H i` is injective. -/
private lemma coe_sigma_inj :
    Function.Injective (fun a : Letter H ↦ (⟨a.1, a.2.1⟩ : Σ i, H i)) := by
  rintro ⟨i, ⟨g, hg⟩⟩ ⟨j, ⟨k, hk⟩⟩ h
  cases h; rfl

/-- Evaluating `wordToLetters wd` recovers `wd.prod`. -/
@[simp] theorem evalLetters_wordToLetters (wd : Word H) :
    evalLetters (wordToLetters wd) = wd.prod := by
  rw [evalLetters_def, Word.prod, ← wordToLetters_map wd, List.map_map]; rfl

/-- A list of `Letter H` is reduced if no two adjacent entries lie in the same factor. -/
def IsReducedLetters (L : List (Letter H)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < L.length), L[i].1 ≠ L[i + 1].1

/-- Definitional unfolding of `Monoid.CoprodI.IsReducedLetters`. -/
theorem isReducedLetters_def (L : List (Letter H)) :
    IsReducedLetters L = ∀ (i : ℕ) (h : i + 1 < L.length), L[i].1 ≠ L[i + 1].1 := rfl

/-- `IsReducedLetters L` is equivalent to `L.IsChain (fun a b ↦ a.1 ≠ b.1)`. -/
theorem isReducedLetters_iff_isChain {L : List (Letter H)} :
    IsReducedLetters L ↔ L.IsChain (fun a b ↦ a.1 ≠ b.1) := by
  rw [isReducedLetters_def, List.isChain_iff_getElem]

/-- `wordToLetters wd` is reduced. -/
theorem isReducedLetters_wordToLetters (wd : Word H) :
    IsReducedLetters (wordToLetters wd) := by
  intro i hi
  have hi' : i + 1 < wd.toList.length := by simpa using hi
  simpa [wordToLetters, List.getElem_pmap] using List.isChain_iff_getElem.mp wd.chain_ne i hi'

/-- Formal inversion preserves `IsReducedLetters`. -/
theorem isReducedLetters_invLetters {L : List (Letter H)} (h : IsReducedLetters L) :
    IsReducedLetters (invLetters L) := by
  intro i hi
  rw [invLetters_length] at hi
  simp only [invLetters, List.getElem_reverse, List.getElem_map, List.length_map, invLetter_fst]
  have hj : L.length - 1 - (i + 1) + 1 < L.length := by omega
  have hne := h (L.length - 1 - (i + 1)) hj
  have hidx : L[L.length - 1 - i]'(by omega) = L[L.length - 1 - (i + 1) + 1]'hj := by
    congr 1; omega
  rw [hidx]; exact hne.symm

/-- If `IsReducedLetters L`, then `(toWord (evalLetters L)).toList` matches `L`. -/
theorem toWord_evalLetters_of_isReduced {L : List (Letter H)} (h : IsReducedLetters L) :
    (toWord (evalLetters L)).toList = L.map (fun a ↦ ⟨a.1, a.2.1⟩) := by
  let wd : Word H :=
    { toList := L.map fun a ↦ ⟨a.1, a.2.1⟩
      ne_one := fun l hl ↦ by rcases List.mem_map.mp hl with ⟨a, _, rfl⟩; exact a.2.2
      chain_ne := List.isChain_map_of_isChain (fun a : Letter H ↦ (⟨a.1, a.2.1⟩ : Σ i, H i))
        (fun _ _ hne ↦ hne) (isReducedLetters_iff_isChain.mp h) }
  have hprod : wd.prod = evalLetters L := by
    simp only [wd, Word.prod, evalLetters, List.map_map]; rfl
  rw [← hprod, toWord_prod]

/-- If `IsReducedLetters L`, then `wordLen (evalLetters L) = L.length`. -/
theorem wordLen_evalLetters_of_isReduced {L : List (Letter H)} (h : IsReducedLetters L) :
    wordLen (evalLetters L) = L.length := by
  rw [wordLen_def, toWord_evalLetters_of_isReduced h, List.length_map]

/-- If `IsReducedLetters L`, then `wordToLetters (toWord (evalLetters L)) = L`. -/
theorem wordToLetters_toWord_evalLetters {L : List (Letter H)} (h : IsReducedLetters L) :
    wordToLetters (toWord (evalLetters L)) = L := by
  apply List.map_injective_iff.mpr coe_sigma_inj
  rw [wordToLetters_map, toWord_evalLetters_of_isReduced h]

/-- `wordToLetters` commutes with formal inversion. -/
theorem wordToLetters_inv (w : CoprodI H) :
    wordToLetters (toWord w⁻¹) = invLetters (wordToLetters (toWord w)) := by
  have hev : evalLetters (invLetters (wordToLetters (toWord w))) = w⁻¹ := by
    rw [evalLetters_invLetters, evalLetters_wordToLetters, prod_toWord]
  rw [← hev]
  exact wordToLetters_toWord_evalLetters
    (isReducedLetters_invLetters (isReducedLetters_wordToLetters _))

/-- A list of `Letter H` is cyclically reduced if adjacent letters (including wrap-around when
`L.length ≥ 2`) lie in distinct factors. -/
def IsCyclicallyReducedLetters (L : List (Letter H)) : Prop :=
  IsReducedLetters L ∧ ∀ (h : 2 ≤ L.length), L[0].1 ≠ L[L.length - 1].1

/-- `wordToLetters (toWord w)` is cyclically reduced when `IsCyclicallyReduced w`. -/
theorem isCyclicallyReducedLetters_wordToLetters {w : CoprodI H} (hcr : IsCyclicallyReduced w) :
    IsCyclicallyReducedLetters (wordToLetters (toWord w)) := by
  refine ⟨isReducedLetters_wordToLetters _, fun hlen ↦ ?_⟩
  rw [wordToLetters_length] at hlen
  rcases hcr with hle | hne
  · rw [wordLen_def] at hle; omega
  · have hpos : 0 < (toWord w).toList.length := by omega
    have h0 : (toWord w).toList[0] ∈ (toWord w).toList.head? := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]; rfl
    have hl : (toWord w).toList[(toWord w).toList.length - 1] ∈ (toWord w).toList.getLast? := by
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hpos),
        List.getLast_eq_getElem]; rfl
    simpa [wordToLetters, List.getElem_pmap] using hne _ h0 _ hl

/-- Cyclic rotation of a list by `k` steps. -/
def rotList {α : Type*} (k : ℕ) (L : List α) : List α :=
  L.drop (k % L.length) ++ L.take (k % L.length)

/-- Length of `rotList k L` equals `L.length`. -/
@[simp] theorem rotList_length {α : Type*} (k : ℕ) (L : List α) :
    (rotList k L).length = L.length := by
  by_cases h0 : L.length = 0
  · have : L = [] := List.eq_nil_of_length_eq_zero h0; subst this; simp [rotList]
  · have hlt : k % L.length < L.length := Nat.mod_lt k (Nat.pos_of_ne_zero h0)
    simp [rotList]; omega

/-- Indexing into `rotList k L`. -/
theorem rotList_getElem {α : Type*} (k : ℕ) (L : List α) {i : ℕ} (hi : i < (rotList k L).length) :
    (rotList k L)[i] = L[(k + i) % L.length]'(Nat.mod_lt _ (by
      rw [rotList_length] at hi; omega)) := by
  have hi' : i < L.length := by rwa [rotList_length] at hi
  have hpos : 0 < L.length := by omega
  set r := k % L.length
  have hr : r < L.length := Nat.mod_lt k hpos
  have hlen_rt : (L.drop r ++ L.take r).length = L.length := by
    rw [List.length_append, List.length_drop, List.length_take]; omega
  change (L.drop r ++ L.take r)[i]'(by omega) = _
  by_cases hlt : i < (L.drop r).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    have hsum : r + i < L.length := by simp at hlt; omega
    congr 1; rw [← Nat.mod_add_mod k L.length i, Nat.mod_eq_of_lt hsum]
  · rw [List.getElem_append_right (by omega), List.getElem_take]
    have hlen_d : (L.drop r).length = L.length - r := by simp
    have hge : L.length ≤ r + i := by omega
    congr 1
    rw [← Nat.mod_add_mod k L.length i, Nat.mod_eq_sub_mod hge,
      Nat.mod_eq_of_lt (by omega), hlen_d]; omega

/-- Composing cyclic rotations adds shift amounts. -/
theorem rotList_rotList {α : Type*} (a b : ℕ) (L : List α) :
    rotList a (rotList b L) = rotList (b + a) L := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    rw [rotList_getElem, rotList_getElem, rotList_getElem]
    congr 1; rw [rotList_length, Nat.add_mod_mod, Nat.add_assoc]

/-- Evaluating `rotList k L` yields a conjugate of `evalLetters L`. -/
theorem evalLetters_rotList (k : ℕ) (L : List (Letter H)) :
    ∃ u : CoprodI H, evalLetters (rotList k L) = u * evalLetters L * u⁻¹ := by
  let u := evalLetters (L.take (k % L.length))
  refine ⟨u⁻¹, ?_⟩
  have hsplit : L = L.take (k % L.length) ++ L.drop (k % L.length) :=
    (List.take_append_drop _ _).symm
  have hev : evalLetters L = u * evalLetters (L.drop (k % L.length)) := by
    conv_lhs => rw [hsplit]; rw [evalLetters_append]
  dsimp only [rotList]
  rw [evalLetters_append, hev]; dsimp only [u]; group

/-- Deleting an adjacent cancelling pair from a letter list preserves `evalLetters`. -/
theorem evalLetters_take_drop_cancel {L : List (Letter H)} {i : ℕ}
    (hi : i + 1 < L.length) (hcancel : L[i + 1] = invLetter L[i]) :
    evalLetters (L.take i ++ L.drop (i + 2)) = evalLetters L := by
  have hsplit : L = L.take i ++ [L[i], L[i + 1]] ++ L.drop (i + 2) := by
    have h1 : L.take i ++ L.drop i = L := List.take_append_drop i L
    have h2 : L.drop i = L[i] :: L[i + 1] :: L.drop (i + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
    rw [h2] at h1; exact h1.symm.trans (by simp [List.append_assoc])
  conv_rhs => rw [hsplit]
  simp [hcancel]

end Letters

section FactorAndSubdivision

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- A single-factor relation word: all letters lie in the same factor `H i` and their product
evaluates to `1`. -/
def IsFactorWord (W : List (Letter H)) : Prop :=
  ∃ i : I, (∀ a ∈ W, a.1 = i) ∧ evalLetters W = 1

/-- Definitional unfolding of `Monoid.CoprodI.IsFactorWord`. -/
theorem isFactorWord_def (W : List (Letter H)) :
    IsFactorWord W = ∃ i : I, (∀ a ∈ W, a.1 = i) ∧ evalLetters W = 1 := rfl

/-- `IsFactorWord` is invariant under cyclic rotations. -/
theorem IsFactorWord.rotList {W : List (Letter H)} (h : IsFactorWord W) (k : ℕ) :
    IsFactorWord (rotList k W) := by
  rcases h with ⟨i, hfac, hev⟩
  refine ⟨i, fun a ha ↦ ?_, ?_⟩
  · rcases List.mem_append.mp ha with h1 | h2
    · exact hfac a (List.mem_of_mem_drop h1)
    · exact hfac a (List.mem_of_mem_take h2)
  · obtain ⟨u, hu⟩ := evalLetters_rotList k W
    rw [hu, hev]; group

/-- No single-letter list satisfies `IsFactorWord`. -/
theorem IsFactorWord.length_ne_one {W : List (Letter H)} (h : IsFactorWord W) :
    W.length ≠ 1 := by
  intro h1
  rcases W with _ | ⟨a, _ | ⟨_, _⟩⟩
  · simp at h1
  · exact evalLetter_ne_one a (by simpa using h.choose_spec.2)
  · simp at h1

/-- Merging two `IsFactorWord` lists along a cancelling edge `[a] ++ U₁` and
`[invLetter a] ++ U₂` yields an `IsFactorWord` list `U₁ ++ U₂`. -/
theorem IsFactorWord.merge {a : Letter H} {U₁ U₂ : List (Letter H)}
    (h₁ : IsFactorWord (a :: U₁)) (h₂ : IsFactorWord (invLetter a :: U₂)) :
    IsFactorWord (U₁ ++ U₂) := by
  rcases h₁ with ⟨i₁, hf₁, hev₁⟩; rcases h₂ with ⟨i₂, hf₂, hev₂⟩
  have hi : i₁ = i₂ := (hf₁ a (by simp)).symm.trans (hf₂ (invLetter a) (by simp))
  subst hi
  refine ⟨i₁, fun x hx ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hf₁ x (by simp [hx])
    · exact hf₂ x (by simp [hx])
  · rw [evalLetters_cons] at hev₁ hev₂; rw [evalLetter_invLetter] at hev₂
    have hU₁ : evalLetters U₁ = (evalLetter a)⁻¹ := eq_inv_of_mul_eq_one_right hev₁
    have hU₂ : evalLetters U₂ = evalLetter a := by simpa using eq_inv_of_mul_eq_one_right hev₂
    rw [evalLetters_append, hU₁, hU₂, inv_mul_cancel]

/-- Deleting an adjacent cancelling pair from an `IsFactorWord` preserves `IsFactorWord`. -/
theorem IsFactorWord.delete_cancel {W : List (Letter H)} (h : IsFactorWord W) {i : ℕ}
    (hi : i + 1 < W.length) (hcancel : W[i + 1] = invLetter W[i]) :
    IsFactorWord (W.take i ++ W.drop (i + 2)) := by
  rcases h with ⟨j, hfac, hev⟩
  refine ⟨j, fun a ha ↦ ?_, (evalLetters_take_drop_cancel hi hcancel).trans hev⟩
  rcases List.mem_append.mp ha with h1 | h2
  · exact hfac a (List.mem_of_mem_take h1)
  · exact hfac a (List.mem_of_mem_drop h2)

/-- A list `W` of `Letter H` is a block subdivision of a cyclically reduced relator `r` of length
`≥ 2` if `W` is the concatenation of `wordLen r` nonempty blocks `B_0, ..., B_{L-1}` where every
letter of `B_t` lies in the same factor as `(toWord r).toList[t]` and `evalLetters B_t` equals
`of (toWord r).toList[t].2`. -/
def IsSubdivisionOf (W : List (Letter H)) (r : CoprodI H) : Prop :=
  IsCyclicallyReduced r ∧ 2 ≤ wordLen r ∧
    ∃ (blocks : List (List (Letter H))) (hblen : blocks.length = wordLen r),
      W = blocks.flatten ∧
      ∀ (t : ℕ) (ht : t < wordLen r),
        blocks[t]'(hblen.symm ▸ ht) ≠ [] ∧
        (∀ a ∈ blocks[t]'(hblen.symm ▸ ht), a.1 = ((toWord r).toList[t]'ht).1) ∧
        evalLetters (blocks[t]'(hblen.symm ▸ ht)) = of ((toWord r).toList[t]'ht).2

/-- Definitional unfolding of `Monoid.CoprodI.IsSubdivisionOf`. -/
theorem isSubdivisionOf_def (W : List (Letter H)) (r : CoprodI H) :
    IsSubdivisionOf W r =
      (IsCyclicallyReduced r ∧ 2 ≤ wordLen r ∧
        ∃ (blocks : List (List (Letter H))) (hblen : blocks.length = wordLen r),
          W = blocks.flatten ∧
          ∀ (t : ℕ) (ht : t < wordLen r),
            blocks[t]'(hblen.symm ▸ ht) ≠ [] ∧
            (∀ a ∈ blocks[t]'(hblen.symm ▸ ht), a.1 = ((toWord r).toList[t]'ht).1) ∧
            evalLetters (blocks[t]'(hblen.symm ▸ ht)) = of ((toWord r).toList[t]'ht).2) := rfl

/-- Every cyclically reduced word `r` with `2 ≤ wordLen r` has `wordToLetters (toWord r)` as a
trivial 1-letter-per-block subdivision. -/
theorem isSubdivisionOf_wordToLetters {r : CoprodI H} (hcr : IsCyclicallyReduced r)
    (hlen : 2 ≤ wordLen r) : IsSubdivisionOf (wordToLetters (toWord r)) r := by
  have hflat : ∀ L : List (Letter H), L = (L.map (fun a ↦ [a])).flatten := by
    intro L; induction L with
    | nil => rfl
    | cons a t ih => rw [List.map_cons, List.flatten_cons, List.singleton_append, ← ih]
  refine ⟨hcr, hlen, (wordToLetters (toWord r)).map (fun a ↦ [a]), by simp [wordLen_def],
    hflat _, ?_⟩
  intro t ht
  have ht_w : t < (wordToLetters (toWord r)).length := by
    rw [wordToLetters_length, ← wordLen_def]; exact ht
  have ht_l : t < (toWord r).toList.length := by rw [← wordLen_def]; exact ht
  have ht_m : t < ((wordToLetters (toWord r)).map (fun a ↦ [a])).length := by
    rw [List.length_map]; exact ht_w
  have hblk : ((wordToLetters (toWord r)).map (fun a ↦ [a]))[t]'ht_m =
      [(wordToLetters (toWord r))[t]'ht_w] := List.getElem_map _
  have hmap_len : t < ((wordToLetters (toWord r)).map
      (fun a : Letter H ↦ (⟨a.1, a.2.1⟩ : Σ i, H i))).length := by
    rw [List.length_map]; exact ht_w
  have hmap_eq : ((wordToLetters (toWord r)).map
      (fun a : Letter H ↦ (⟨a.1, a.2.1⟩ : Σ i, H i)))[t]'hmap_len =
      (toWord r).toList[t]'ht_l := by
    simp only [wordToLetters_map]
  rw [List.getElem_map] at hmap_eq
  have hfst : ((wordToLetters (toWord r))[t]'ht_w).1 = ((toWord r).toList[t]'ht_l).1 :=
    congrArg Sigma.fst hmap_eq
  have hev : evalLetters [(wordToLetters (toWord r))[t]'ht_w] =
      of ((toWord r).toList[t]'ht_l).2 := by
    rw [evalLetters_singleton, evalLetter_def]
    exact congrArg (fun p : Σ i, H i ↦ (of p.2 : CoprodI H)) hmap_eq
  rw [hblk]
  refine ⟨List.cons_ne_nil _ _, fun a ha ↦ ?_, hev⟩
  rw [List.mem_singleton.mp ha]; exact hfst

/-- Evaluating a subdivision of `r` recovers `r`. -/
theorem IsSubdivisionOf.evalLetters_eq {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) : evalLetters W = r := by
  rcases h with ⟨_, _, blocks, hblen, rfl, hblk⟩
  rw [evalLetters_flatten]
  have hmap : blocks.map evalLetters = (toWord r).toList.map (fun l ↦ (of l.2 : CoprodI H)) := by
    apply List.ext_getElem
    · simp [hblen, wordLen_def]
    · intro t h1 _; simp only [List.getElem_map]
      have ht : t < wordLen r := by simpa [hblen] using h1
      exact (hblk t ht).2.2
  rw [hmap]; exact prod_toWord r

/-- A subdivision of `r` has length at least `wordLen r`. -/
theorem IsSubdivisionOf.wordLen_le {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) : wordLen r ≤ W.length := by
  rcases h with ⟨_, _, blocks, hblen, rfl, hblk⟩
  have hsum : ∀ (bs : List (List (Letter H))),
      (∀ b ∈ bs, b ≠ []) → bs.length ≤ bs.flatten.length := by
    intro bs hbs
    induction bs with
    | nil => simp
    | cons b t ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      have hpos : 0 < b.length := List.length_pos_of_ne_nil (hbs b (by simp))
      have iht := ih (fun x hx ↦ hbs x (by simp [hx]))
      omega
  rw [← hblen]
  refine hsum blocks fun b hb ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hb
  exact (hblk t (hblen ▸ ht)).1

/-- A subdivision of `r` is disjoint from `IsFactorWord`. -/
theorem IsSubdivisionOf.not_isFactorWord {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) : ¬ IsFactorWord W := fun hf ↦ by
  have hr1 : r = 1 := h.evalLetters_eq.symm.trans hf.choose_spec.2
  have hlen := h.2.1; rw [hr1, wordLen_one] at hlen; omega

/-- Helper: locate index `p < blocks.flatten.length` inside a unique block `blocks[t]`. -/
private lemma locate_in_flatten {α : Type*} :
    ∀ (blocks : List (List α)) (p : ℕ) (hp : p < blocks.flatten.length),
      ∃ (t : ℕ) (ht : t < blocks.length) (q : ℕ) (hq : q < blocks[t].length),
        blocks.flatten.take p = (blocks.take t).flatten ++ blocks[t].take q ∧
        blocks.flatten[p]'hp = blocks[t][q] ∧
        blocks.flatten.drop (p + 1) = blocks[t].drop (q + 1) ++ (blocks.drop (t + 1)).flatten
  | [], p, hp => by simp at hp
  | b :: bs, p, hp => by
    simp only [List.flatten_cons, List.length_append] at hp
    by_cases hlt : p < b.length
    · refine ⟨0, by simp, p, hlt, ?_, ?_, ?_⟩
      · simp [List.take_append_of_le_length (le_of_lt hlt)]
      · simp [List.getElem_append_left hlt]
      · simp [List.drop_append_of_le_length (show p + 1 ≤ b.length by omega)]
    · obtain ⟨t, ht, q, hq, htake, hget, hdrop⟩ :=
        locate_in_flatten bs (p - b.length) (by omega)
      refine ⟨t + 1, by simp [ht], q, hq, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons, List.take_append,
          List.take_of_length_le (show b.length ≤ p by omega),
          List.take_succ_cons, htake, List.append_assoc]
        rfl
      · simp only [List.flatten_cons, List.getElem_append_right (show b.length ≤ p by omega)]
        exact hget
      · simp only [List.flatten_cons, List.drop_append,
          List.drop_eq_nil_of_le (show b.length ≤ p + 1 by omega), List.nil_append,
          show p + 1 - b.length = p - b.length + 1 by omega, List.drop_succ_cons]
        exact hdrop

/-- Replacing a single letter `W[p]` in a subdivision `W` of `r` by a nonempty list `U` of letters
in the same factor with `evalLetters U = evalLetter W[p]` yields a subdivision of `r`. -/
theorem IsSubdivisionOf.replace_at {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) {p : ℕ} (hp : p < W.length) {U : List (Letter H)}
    (hUne : U ≠ []) (hUfac : ∀ a ∈ U, a.1 = W[p].1) (hUev : evalLetters U = evalLetter W[p]) :
    IsSubdivisionOf (W.take p ++ U ++ W.drop (p + 1)) r := by
  rcases h with ⟨hcr, hlen, blocks, hblen, rfl, hblk⟩
  obtain ⟨t, ht, q, hq, htake, hget, hdrop⟩ := locate_in_flatten blocks p hp
  let b' := blocks[t].take q ++ U ++ blocks[t].drop (q + 1)
  let blocks' := blocks.set t b'
  have hblen' : blocks'.length = wordLen r := by simp [blocks', hblen]
  refine ⟨hcr, hlen, blocks', hblen', ?_, ?_⟩
  · have hset : blocks' = blocks.take t ++ [b'] ++ blocks.drop (t + 1) := by
      simp [blocks', List.set_eq_take_cons_drop _ ht]
    rw [hset, List.flatten_append, List.flatten_append, List.flatten_singleton, htake, hdrop]
    simp [b', List.append_assoc]
  · intro s hs
    by_cases hst : s = t
    · subst hst
      rw [show blocks'[s]'(hblen'.symm ▸ hs) = b' by simp [blocks', List.getElem_set_self]]
      refine ⟨fun heq ↦ hUne ?_, fun a ha ↦ ?_, ?_⟩
      · have hlen0 := congrArg List.length heq
        simp only [b', List.length_append, List.length_nil] at hlen0
        exact List.eq_nil_of_length_eq_zero (by omega)
      · simp only [b', List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact (hblk s hs).2.1 a (List.mem_of_mem_take ha)
        · rw [hUfac a ha, hget]; exact (hblk s hs).2.1 _ (List.getElem_mem hq)
        · exact (hblk s hs).2.1 a (List.mem_of_mem_drop ha)
      · have hsplit : blocks[s] =
            blocks[s].take q ++ [blocks[s][q]] ++ blocks[s].drop (q + 1) := by
          have h1 := List.take_append_drop q blocks[s]
          rw [List.drop_eq_getElem_cons hq] at h1
          exact h1.symm.trans (by simp)
        have hev_b' : evalLetters b' = evalLetters blocks[s] := by
          conv_rhs => rw [hsplit]
          simp only [b', evalLetters_append, evalLetters_singleton, hUev, hget]
        exact hev_b'.trans (hblk s hs).2.2
    · rw [show blocks'[s]'(hblen'.symm ▸ hs) = blocks[s]'(hblen.symm ▸ hs) by
        simp [blocks', List.getElem_set_ne (Ne.symm hst)]]
      exact hblk s hs

/-- Replacing the head letter of `rotList p W` by a nonempty same-factor list `U` preserves
subdivision up to cyclic rotation. -/
theorem IsSubdivisionOf.replace_head_rot {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) {p : ℕ} (hp : p < W.length) {U : List (Letter H)}
    (hUne : U ≠ []) (hUfac : ∀ a ∈ U, a.1 = W[p].1) (hUev : evalLetters U = evalLetter W[p]) :
    IsSubdivisionOf (rotList (W.length - p - 1 + U.length) (U ++ (rotList p W).tail)) r := by
  have hsub := h.replace_at hp hUne hUfac hUev
  have hrot : rotList (W.length - p - 1 + U.length) (U ++ (rotList p W).tail) =
      W.take p ++ U ++ W.drop (p + 1) := by
    have htail : (rotList p W).tail = W.drop (p + 1) ++ W.take p := by
      simp only [rotList, Nat.mod_eq_of_lt hp]
      rw [List.drop_eq_getElem_cons hp, List.cons_append, List.tail_cons]
    rw [htail]
    set L := U ++ (W.drop (p + 1) ++ W.take p)
    have hUpos : 0 < U.length := List.length_pos_of_ne_nil hUne
    have hLlen : L.length = U.length + (W.length - (p + 1)) + p := by simp [L]; omega
    by_cases hp0 : p = 0
    · subst hp0
      have hshift : (W.length - 0 - 1 + U.length) % L.length = 0 := by
        rw [show W.length - 0 - 1 + U.length = L.length by omega, Nat.mod_self]
      rw [rotList, hshift, List.drop_zero, List.take_zero, List.append_nil]
      simp [L]
    · have hshift : (W.length - p - 1 + U.length) % L.length =
          U.length + (W.length - (p + 1)) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [rotList, hshift]
      have hL_eq : L = (U ++ W.drop (p + 1)) ++ W.take p := by simp [L, List.append_assoc]
      have hlen1 : (U ++ W.drop (p + 1)).length = U.length + (W.length - (p + 1)) := by simp
      rw [hL_eq, ← hlen1, List.drop_left, List.take_left, List.append_assoc]
  rw [hrot]; exact hsub

/-- Removing an adjacent cancelling pair at index `p` in a subdivision `W` of `r` preserves
`IsSubdivisionOf _ r`. -/
theorem IsSubdivisionOf.delete_cancel_at {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) {p : ℕ} (hp : p + 1 < W.length)
    (hcancel : W[p + 1] = invLetter W[p]) :
    IsSubdivisionOf (W.take p ++ W.drop (p + 2)) r := by
  rcases h with ⟨hcr, hlen, blocks, hblen, rfl, hblk⟩
  obtain ⟨t, ht, q, hq, htake, hget, hdrop⟩ := locate_in_flatten blocks p (by omega)
  have ht_r : t < wordLen r := by omega
  have hq1 : q + 1 < blocks[t].length := by
    by_contra hge
    have ht1 : t + 1 < blocks.length := by
      by_contra htge
      have hdrop_nil : blocks.flatten.drop (p + 1) = [] := by
        rw [hdrop, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
      have hlen_d := congrArg List.length hdrop_nil
      simp only [List.length_drop, List.length_nil] at hlen_d; omega
    have ht1_r : t + 1 < wordLen r := by omega
    have hbt1_ne : blocks[t + 1] ≠ [] := (hblk (t + 1) ht1_r).1
    have hbt1_pos : 0 < blocks[t + 1].length := List.length_pos_of_ne_nil hbt1_ne
    have hdrop_eq : blocks.flatten.drop (p + 1) =
        blocks[t + 1][0]'hbt1_pos :: (blocks[t + 1].tail ++ (blocks.drop (t + 2)).flatten) := by
      rw [hdrop, List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_eq_getElem_cons ht1, List.flatten_cons]
      have hcons : blocks[t + 1] = blocks[t + 1][0]'hbt1_pos :: blocks[t + 1].tail := by
        simpa using List.drop_eq_getElem_cons (i := 0) hbt1_pos
      conv_lhs => rw [hcons]
      rw [List.cons_append]
    have hWp1 : blocks.flatten[p + 1] = blocks[t + 1][0]'hbt1_pos := by
      have h1 := List.drop_eq_getElem_cons hp
      rw [hdrop_eq] at h1; exact (List.cons.inj h1).1.symm
    have ht_w : t < (toWord r).toList.length := by rw [← wordLen_def]; exact ht_r
    have ht1_w : t + 1 < (toWord r).toList.length := by rw [← wordLen_def]; exact ht1_r
    have hfac1 : blocks.flatten[p].1 = ((toWord r).toList[t]'ht_w).1 := by
      rw [hget]; exact (hblk t ht_r).2.1 _ (List.getElem_mem hq)
    have hfac2 : blocks.flatten[p + 1].1 = ((toWord r).toList[t + 1]'ht1_w).1 := by
      rw [hWp1]; exact (hblk (t + 1) ht1_r).2.1 _ (List.getElem_mem hbt1_pos)
    have hfac_eq : blocks.flatten[p + 1].1 = blocks.flatten[p].1 := by rw [hcancel]; rfl
    exact List.isChain_iff_getElem.mp (toWord r).chain_ne t ht1_w
      (hfac1.symm.trans (hfac_eq.symm.trans hfac2))
  have hcancel_b : blocks[t][q + 1] = invLetter blocks[t][q] := by
    have hWp1 : blocks.flatten[p + 1] = blocks[t][q + 1] := by
      have h1 := List.drop_eq_getElem_cons hp
      rw [hdrop, List.drop_eq_getElem_cons hq1, List.cons_append] at h1
      exact (List.cons.inj h1).1.symm
    rw [← hWp1, ← hget]; exact hcancel
  let b' := blocks[t].take q ++ blocks[t].drop (q + 2)
  have hb'_ev : evalLetters b' = evalLetters blocks[t] := evalLetters_take_drop_cancel hq1 hcancel_b
  have hb'_ne : b' ≠ [] := fun heq ↦ by
    have h1 : evalLetters blocks[t] = 1 := by rw [← hb'_ev, heq]; rfl
    rw [(hblk t ht_r).2.2] at h1
    exact (toWord r).ne_one _ (List.getElem_mem _) (of_injective _ (by simpa using h1))
  let blocks' := blocks.set t b'
  have hblen' : blocks'.length = wordLen r := by simp [blocks', hblen]
  refine ⟨hcr, hlen, blocks', hblen', ?_, ?_⟩
  · have hset : blocks' = blocks.take t ++ [b'] ++ blocks.drop (t + 1) := by
      simp [blocks', List.set_eq_take_cons_drop _ ht]
    have hdrop2 : blocks.flatten.drop (p + 2) =
        blocks[t].drop (q + 2) ++ (blocks.drop (t + 1)).flatten := by
      have h1 : blocks.flatten.drop (p + 2) = (blocks.flatten.drop (p + 1)).tail := by
        rw [List.drop_eq_getElem_cons hp, List.tail_cons]
      rw [h1, hdrop, List.drop_eq_getElem_cons hq1, List.cons_append, List.tail_cons]
    rw [hset, List.flatten_append, List.flatten_append, List.flatten_singleton, htake, hdrop2]
    simp [b', List.append_assoc]
  · intro s hs
    by_cases hst : s = t
    · subst hst
      rw [show blocks'[s]'(hblen'.symm ▸ hs) = b' by simp [blocks', List.getElem_set_self]]
      refine ⟨hb'_ne, fun a ha ↦ ?_, hb'_ev.trans (hblk s hs).2.2⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact (hblk s hs).2.1 a (List.mem_of_mem_take ha)
      · exact (hblk s hs).2.1 a (List.mem_of_mem_drop ha)
    · rw [show blocks'[s]'(hblen'.symm ▸ hs) = blocks[s]'(hblen.symm ▸ hs) by
        simp [blocks', List.getElem_set_ne (Ne.symm hst)]]
      exact hblk s hs

/-- Replacing two consecutive same-factor letters `W[p], W[p + 1]` in a subdivision `W` of `r` by a
single letter `c` in the same factor with `evalLetter c = evalLetter W[p] * evalLetter W[p + 1]`
preserves `IsSubdivisionOf _ r`. -/
theorem IsSubdivisionOf.merge_pair_at {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) {p : ℕ} (hp : p + 1 < W.length)
    (hfac : W[p + 1].1 = W[p].1) {c : Letter H} (hcfac : c.1 = W[p].1)
    (hcev : evalLetter c = evalLetter W[p] * evalLetter W[p + 1]) :
    IsSubdivisionOf (W.take p ++ [c] ++ W.drop (p + 2)) r := by
  rcases h with ⟨hcr, hlen, blocks, hblen, rfl, hblk⟩
  obtain ⟨t, ht, q, hq, htake, hget, hdrop⟩ := locate_in_flatten blocks p (by omega)
  have ht_r : t < wordLen r := by omega
  have hq1 : q + 1 < blocks[t].length := by
    by_contra hge
    have ht1 : t + 1 < blocks.length := by
      by_contra htge
      have hdrop_nil : blocks.flatten.drop (p + 1) = [] := by
        rw [hdrop, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]; rfl
      have hlen_d := congrArg List.length hdrop_nil
      simp only [List.length_drop, List.length_nil] at hlen_d; omega
    have ht1_r : t + 1 < wordLen r := by omega
    have hbt1_pos : 0 < blocks[t + 1].length := List.length_pos_of_ne_nil (hblk (t + 1) ht1_r).1
    have hdrop_eq : blocks.flatten.drop (p + 1) =
        blocks[t + 1][0]'hbt1_pos :: (blocks[t + 1].tail ++ (blocks.drop (t + 2)).flatten) := by
      rw [hdrop, List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.drop_eq_getElem_cons ht1, List.flatten_cons]
      have hcons : blocks[t + 1] = blocks[t + 1][0]'hbt1_pos :: blocks[t + 1].tail := by
        simpa using List.drop_eq_getElem_cons (i := 0) hbt1_pos
      conv_lhs => rw [hcons]
      rw [List.cons_append]
    have hWp1 : blocks.flatten[p + 1] = blocks[t + 1][0]'hbt1_pos := by
      have h1 := List.drop_eq_getElem_cons hp
      rw [hdrop_eq] at h1; exact (List.cons.inj h1).1.symm
    have ht_w : t < (toWord r).toList.length := by rw [← wordLen_def]; exact ht_r
    have ht1_w : t + 1 < (toWord r).toList.length := by rw [← wordLen_def]; exact ht1_r
    have hfac1 : blocks.flatten[p].1 = ((toWord r).toList[t]'ht_w).1 := by
      rw [hget]; exact (hblk t ht_r).2.1 _ (List.getElem_mem hq)
    have hfac2 : blocks.flatten[p + 1].1 = ((toWord r).toList[t + 1]'ht1_w).1 := by
      rw [hWp1]; exact (hblk (t + 1) ht1_r).2.1 _ (List.getElem_mem hbt1_pos)
    exact List.isChain_iff_getElem.mp (toWord r).chain_ne t ht1_w
      (hfac1.symm.trans (hfac.symm.trans hfac2))
  have hWp1 : blocks.flatten[p + 1] = blocks[t][q + 1] := by
    have h1 := List.drop_eq_getElem_cons hp
    rw [hdrop, List.drop_eq_getElem_cons hq1, List.cons_append] at h1
    exact (List.cons.inj h1).1.symm
  let b' := blocks[t].take q ++ [c] ++ blocks[t].drop (q + 2)
  have hb'_ev : evalLetters b' = evalLetters blocks[t] := by
    have hsplit : blocks[t] =
        blocks[t].take q ++ [blocks[t][q], blocks[t][q + 1]] ++ blocks[t].drop (q + 2) := by
      have h1 := List.take_append_drop q blocks[t]
      have h2 : blocks[t].drop q = blocks[t][q] :: blocks[t][q + 1] :: blocks[t].drop (q + 2) := by
        rw [List.drop_eq_getElem_cons hq, List.drop_eq_getElem_cons hq1]
      rw [h2] at h1; exact h1.symm.trans (by simp [List.append_assoc])
    conv_rhs => rw [hsplit]
    simp only [b', evalLetters_append, evalLetters_cons, evalLetters_nil, mul_one]
    rw [← hget, ← hWp1, hcev]
  have hb'_ne : b' ≠ [] := fun heq ↦ by
    have hlen0 := congrArg List.length heq; simp [b'] at hlen0
  let blocks' := blocks.set t b'
  have hblen' : blocks'.length = wordLen r := by simp [blocks', hblen]
  refine ⟨hcr, hlen, blocks', hblen', ?_, ?_⟩
  · have hset : blocks' = blocks.take t ++ [b'] ++ blocks.drop (t + 1) := by
      simp [blocks', List.set_eq_take_cons_drop _ ht]
    have hdrop2 : blocks.flatten.drop (p + 2) =
        blocks[t].drop (q + 2) ++ (blocks.drop (t + 1)).flatten := by
      have h1 : blocks.flatten.drop (p + 2) = (blocks.flatten.drop (p + 1)).tail := by
        rw [List.drop_eq_getElem_cons hp, List.tail_cons]
      rw [h1, hdrop, List.drop_eq_getElem_cons hq1, List.cons_append, List.tail_cons]
    rw [hset, List.flatten_append, List.flatten_append, List.flatten_singleton, htake, hdrop2]
    simp [b', List.append_assoc]
  · intro s hs
    by_cases hst : s = t
    · subst hst
      rw [show blocks'[s]'(hblen'.symm ▸ hs) = b' by simp [blocks', List.getElem_set_self]]
      refine ⟨hb'_ne, fun a ha ↦ ?_, hb'_ev.trans (hblk s hs).2.2⟩
      simp only [b', List.mem_append, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | ha
      · exact (hblk s hs).2.1 a (List.mem_of_mem_take ha)
      · rw [hcfac, hget]; exact (hblk s hs).2.1 _ (List.getElem_mem hq)
      · exact (hblk s hs).2.1 a (List.mem_of_mem_drop ha)
    · rw [show blocks'[s]'(hblen'.symm ▸ hs) = blocks[s]'(hblen.symm ▸ hs) by
        simp [blocks', List.getElem_set_ne (Ne.symm hst)]]
      exact hblk s hs

/-- In a subdivision `W` of `r`, the first and last letters lie in distinct factors. -/
theorem IsSubdivisionOf.first_ne_last_factor {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) (hpos : 0 < W.length) : W[0].1 ≠ W[W.length - 1].1 := by
  rcases h with ⟨hcr, hlen, blocks, hblen, rfl, hblk⟩
  have h0_lt : 0 < wordLen r := by omega
  have hlast_lt : wordLen r - 1 < wordLen r := by omega
  have h0_b : 0 < blocks.length := by omega
  have hlast_b : wordLen r - 1 < blocks.length := by omega
  have hb0_ne : blocks[0]'h0_b ≠ [] := (hblk 0 h0_lt).1
  have hbl_ne : blocks[wordLen r - 1]'hlast_b ≠ [] := (hblk (wordLen r - 1) hlast_lt).1
  have hb0_pos : 0 < (blocks[0]'h0_b).length := List.length_pos_of_ne_nil hb0_ne
  have hbl_pos : 0 < (blocks[wordLen r - 1]'hlast_b).length := List.length_pos_of_ne_nil hbl_ne
  have hW0 : blocks.flatten[0] = (blocks[0]'h0_b)[0]'hb0_pos := by
    have hfl0 : blocks.flatten = blocks[0]'h0_b ++ (blocks.drop 1).flatten := by
      have h1 : blocks = blocks[0]'h0_b :: blocks.drop 1 := by
        simpa using List.drop_eq_getElem_cons (i := 0) h0_b
      conv_lhs => rw [h1]
      rfl
    have hidx : blocks.flatten[0]'hpos =
        (blocks[0]'h0_b ++ (blocks.drop 1).flatten)[0]'(by rw [← hfl0]; exact hpos) := by
      simp [hfl0]
    rw [hidx, List.getElem_append_left hb0_pos]
  have hWlast : blocks.flatten[blocks.flatten.length - 1] =
      (blocks[wordLen r - 1]'hlast_b)[(blocks[wordLen r - 1]'hlast_b).length - 1]'(by omega) := by
    have hne_b : blocks ≠ [] := List.ne_nil_of_length_pos h0_b
    have hsplit : blocks = blocks.dropLast ++ [blocks.getLast hne_b] :=
      (List.dropLast_append_getLast hne_b).symm
    have hgl : blocks.getLast hne_b = blocks[wordLen r - 1]'hlast_b := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    have hfl : blocks.flatten = blocks.dropLast.flatten ++ blocks[wordLen r - 1]'hlast_b := by
      conv_lhs => rw [hsplit, hgl]; simp
    have hfl_len : blocks.flatten.length =
        blocks.dropLast.flatten.length + (blocks[wordLen r - 1]'hlast_b).length := by
      rw [hfl, List.length_append]
    have hidx : blocks.flatten[blocks.flatten.length - 1]'(by omega) =
        (blocks.dropLast.flatten ++ blocks[wordLen r - 1]'hlast_b)[blocks.flatten.length - 1]'(by
          rw [← hfl]; omega) := by simp [hfl]
    rw [hidx, List.getElem_append_right (by omega)]; congr 1; omega
  rw [hW0, hWlast, (hblk 0 h0_lt).2.1 _ (List.getElem_mem hb0_pos),
    (hblk (wordLen r - 1) hlast_lt).2.1 _ (List.getElem_mem _)]
  rcases hcr with hle | hne
  · omega
  · have hpos_r : 0 < (toWord r).toList.length := by rw [← wordLen_def]; omega
    have h0m : (toWord r).toList[0]'hpos_r ∈ (toWord r).toList.head? := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos_r]; rfl
    have hlm : (toWord r).toList[(toWord r).toList.length - 1]'(by omega) ∈
        (toWord r).toList.getLast? := by
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hpos_r),
        List.getLast_eq_getElem]; rfl
    have hne' := hne _ h0m _ hlm
    have hlen_w : wordLen r - 1 = (toWord r).toList.length - 1 :=
      congrArg (· - 1) (wordLen_def r)
    have hidx_eq : ((toWord r).toList[wordLen r - 1]'hlast_lt).1 =
        ((toWord r).toList[(toWord r).toList.length - 1]'(by omega)).1 := by
      generalize h : wordLen r - 1 = k at hlast_lt hlen_w
      subst hlen_w; rfl
    exact hidx_eq ▸ hne'

end FactorAndSubdivision

section PeelingLemma

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Raw arc word read along `L` steps of `M.φ` starting at dart `d` in a combinatorial map `M`. -/
noncomputable def rawArcWord (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) (L : ℕ) :
    List (Letter H) :=
  (List.finRange L).map fun i ↦ lbl ((M.φ ^ i.1) d)

/-- Definitional unfolding of `Monoid.CoprodI.rawArcWord`. -/
theorem rawArcWord_def (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) (L : ℕ) :
    rawArcWord M lbl d L = (List.finRange L).map fun i ↦ lbl ((M.φ ^ i.1) d) := rfl

/-- `rawArcWord` of length `0` is empty. -/
@[simp] theorem rawArcWord_zero (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) :
    rawArcWord M lbl d 0 = [] := rfl

/-- `rawArcWord` of length `1` is `[lbl d]`. -/
@[simp] theorem rawArcWord_one (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) :
    rawArcWord M lbl d 1 = [lbl d] := rfl

/-- Length of `rawArcWord M lbl d L` is `L`. -/
@[simp] theorem rawArcWord_length (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) (L : ℕ) :
    (rawArcWord M lbl d L).length = L := by simp [rawArcWord]

/-- Indexing into `rawArcWord`. -/
theorem rawArcWord_getElem (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) (L : ℕ)
    {i : ℕ} (hi : i < (rawArcWord M lbl d L).length) :
    (rawArcWord M lbl d L)[i] = lbl ((M.φ ^ i) d) := by simp [rawArcWord]

/-- Splitting `rawArcWord M lbl d (a + b)` into two contiguous segments. -/
theorem rawArcWord_add (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) (a b : ℕ) :
    rawArcWord M lbl d (a + b) = rawArcWord M lbl d a ++ rawArcWord M lbl ((M.φ ^ a) d) b := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    rw [rawArcWord_length] at h1; rw [rawArcWord_getElem]
    by_cases hlt : i < a
    · rw [List.getElem_append_left (by simp; omega), rawArcWord_getElem]
    · rw [List.getElem_append_right (by simp; omega), rawArcWord_getElem]
      have hlen : (rawArcWord M lbl d a).length = a := rawArcWord_length M lbl d a
      rw [hlen, ← Equiv.Perm.mul_apply, ← pow_add, show i - a + a = i by omega]

/-- Raw full face word read around `faceOf M d` starting at `d`. -/
noncomputable def rawFaceWord (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) :
    List (Letter H) :=
  rawArcWord M lbl d (cycleLen M.φ d)

/-- Definitional unfolding of `rawFaceWord`. -/
theorem rawFaceWord_def (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) :
    rawFaceWord M lbl d = rawArcWord M lbl d (cycleLen M.φ d) := rfl

/-- Length of `rawFaceWord M lbl d` equals `cycleLen M.φ d`. -/
@[simp] theorem rawFaceWord_length (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) :
    (rawFaceWord M lbl d).length = cycleLen M.φ d := rawArcWord_length M lbl d _

/-- Indexing into `rawFaceWord`. -/
theorem rawFaceWord_getElem (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart)
    {i : ℕ} (hi : i < (rawFaceWord M lbl d).length) :
    (rawFaceWord M lbl d)[i] = lbl ((M.φ ^ i) d) := rawArcWord_getElem M lbl d _ hi

/-- Rotating the starting dart on `faceOf M d` rotates `rawFaceWord` cyclically. -/
theorem rawFaceWord_pow (M : CombMap) (lbl : M.Dart → Letter H) (d : M.Dart) (k : ℕ) :
    rawFaceWord M lbl ((M.φ ^ k) d) = rotList k (rawFaceWord M lbl d) := by
  have hcl : cycleLen M.φ ((M.φ ^ k) d) = cycleLen M.φ d :=
    (cycleLen_of_sameCycle M.φ ((sameCycle_iff_exists_nat_pow M.φ d _).mpr ⟨k, rfl⟩)).symm
  apply List.ext_getElem
  · simp [hcl]
  · intro i h1 _
    rw [rawFaceWord_getElem, rotList_getElem, rawFaceWord_getElem,
      ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm i k, rawFaceWord_length, pow_mod_cycleLen]

/-- `IsProdConj R m w` holds if `w` is a product of `m` conjugates `u * r * u⁻¹` with `r ∈ R`. -/
inductive IsProdConj (R : Set (CoprodI H)) : ℕ → CoprodI H → Prop
  | zero : IsProdConj R 0 1
  | succ {m : ℕ} {w : CoprodI H} (u : CoprodI H) {r : CoprodI H} (hr : r ∈ R)
      (hw : IsProdConj R m w) : IsProdConj R (m + 1) (u * r * u⁻¹ * w)

/-- `IsProdConj R 0 w` implies `w = 1`. -/
theorem IsProdConj.eq_one_of_zero {R : Set (CoprodI H)} {w : CoprodI H}
    (h : IsProdConj R 0 w) : w = 1 := by
  generalize hm : (0 : ℕ) = m at h
  cases h with
  | zero => rfl
  | succ _ _ _ => cases hm

/-- `IsProdConj R m` is invariant under conjugation. -/
theorem IsProdConj.conj {R : Set (CoprodI H)} {m : ℕ} {w : CoprodI H}
    (h : IsProdConj R m w) (c : CoprodI H) : IsProdConj R m (c * w * c⁻¹) := by
  induction h with
  | zero => simpa using IsProdConj.zero
  | @succ m w u r hr _ ih =>
    have heq : c * (u * r * u⁻¹ * w) * c⁻¹ = (c * u) * r * (c * u)⁻¹ * (c * w * c⁻¹) := by group
    rw [heq]; exact IsProdConj.succ (c * u) hr ih

/-- Multiplying two `IsProdConj` elements adds their lengths. -/
theorem IsProdConj.mul {R : Set (CoprodI H)} {m₁ m₂ : ℕ} {w₁ w₂ : CoprodI H}
    (h₁ : IsProdConj R m₁ w₁) (h₂ : IsProdConj R m₂ w₂) : IsProdConj R (m₁ + m₂) (w₁ * w₂) := by
  induction h₁ with
  | zero => simpa using h₂
  | @succ m₁ w₁ u r hr _ ih => rw [Nat.succ_add, mul_assoc]; exact IsProdConj.succ u hr ih

/-- Inverting an `IsProdConj` element preserves `m` when `R` is closed under inverses. -/
theorem IsProdConj.inv {R : Set (CoprodI H)} (hinv : ∀ r ∈ R, r⁻¹ ∈ R) {m : ℕ} {w : CoprodI H}
    (h : IsProdConj R m w) : IsProdConj R m w⁻¹ := by
  induction h with
  | zero => simpa using IsProdConj.zero
  | @succ m w u r hr _ ih =>
    have h1 : (u * r * u⁻¹ * w)⁻¹ = w⁻¹ * (u * r⁻¹ * u⁻¹ * 1) := by group
    rw [h1]
    simpa [Nat.add_comm] using ih.mul (IsProdConj.succ u (hinv r hr) IsProdConj.zero)

/-- Every element of `Subgroup.normalClosure R` satisfies `∃ m, IsProdConj R m w` when `R` is
closed under inverses. -/
theorem exists_isProdConj_of_mem_normalClosure {R : Set (CoprodI H)} (hinv : ∀ r ∈ R, r⁻¹ ∈ R)
    {w : CoprodI H} (hw : w ∈ Subgroup.normalClosure R) : ∃ m : ℕ, IsProdConj R m w := by
  rw [Subgroup.normalClosure] at hw
  refine Subgroup.closure_induction (p := fun x _ ↦ ∃ m, IsProdConj R m x)
    (fun x hx ↦ ?_) ⟨0, IsProdConj.zero⟩
    (fun _ _ _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, h₁.mul h₂⟩)
    (fun _ _ ⟨m, hm⟩ ↦ ⟨m, hm.inv hinv⟩) hw
  rw [mem_conjugatesOfSet_iff] at hx
  rcases hx with ⟨r, hr, hconj⟩
  rcases isConj_iff.mp hconj with ⟨u, rfl⟩
  exact ⟨1, by simpa using IsProdConj.succ u hr IsProdConj.zero⟩

/-- Helper: when `IsEmpty M.Iso`, `M.numFaces = Fintype.card (Quotient (orbitSetoid M.φ))`. -/
lemma numFaces_eq_card_quot_fp (M : CombMap) (hiso : IsEmpty M.Iso)
    [Fintype (Quotient (orbitSetoid M.φ))] :
    M.numFaces = Fintype.card (Quotient (orbitSetoid M.φ)) := by
  have hi0 : Fintype.card M.Iso = 0 := @Fintype.card_eq_zero _ _ hiso
  change numCycles M.φ + Fintype.card M.Iso = _
  rw [hi0, add_zero, numCycles_def, Nat.card_eq_fintype_card]

/-- Helper: if an edge `{d, M.α d}` is closed under `M.σ` in a connected map, every dart is `d` or
`M.α d`. -/
lemma dart_eq_or_α_of_closed_fp (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (d : M.Dart)
    (hσ1 : M.σ d = d ∨ M.σ d = M.α d) (hσ2 : M.σ (M.α d) = d ∨ M.σ (M.α d) = M.α d)
    (z : M.Dart) : z = d ∨ z = M.α d := by
  have hσ_mem : ∀ u, (u = d ∨ u = M.α d) → (M.σ u = d ∨ M.σ u = M.α d) := by
    rintro u (rfl | rfl) <;> assumption
  have hσ_pre : ∀ u, (M.σ u = d ∨ M.σ u = M.α d) → (u = d ∨ u = M.α d) := fun u hu ↦ by
    rcases hσ1 with h1 | h1 <;> rcases hσ2 with h2 | h2
    · exact False.elim (M.α_no_fix d (M.σ.injective (h1.trans h2.symm)).symm)
    · rcases hu with h | h <;> [exact Or.inl (M.σ.injective (h.trans h1.symm));
        exact Or.inr (M.σ.injective (h.trans h2.symm))]
    · rcases hu with h | h <;> [exact Or.inr (M.σ.injective (h.trans h2.symm));
        exact Or.inl (M.σ.injective (h.trans h1.symm))]
    · exact False.elim (M.α_no_fix d (M.σ.injective (h1.trans h2.symm)).symm)
  have hclosed : ∀ x y : M.Dart, M.compSetoid.r x y →
      ((x = d ∨ x = M.α d) ↔ (y = d ∨ y = M.α d)) := fun x y hxy ↦ by
    induction hxy with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · constructor
        · rintro (rfl | rfl) <;> [exact Or.inr rfl; exact Or.inl (M.α_involution d)]
        · rintro (h | h) <;> [exact Or.inr (M.α.injective (h.trans (M.α_involution d).symm));
            exact Or.inl (M.α.injective h)]
      · exact ⟨hσ_mem u, hσ_pre u⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hclosed d z (compSetoid_all M hiso hconn d z)).mp (Or.inl rfl)

/-- Deleting an edge preserves `rawFaceWord` on untouched faces. -/
theorem deleteEdge_untouched_rawFaceWord (M : CombMap) (d : M.Dart) (lbl : M.Dart → Letter H)
    (x : (M.deleteEdge d).Dart) (h1 : faceOf M x.1.1 ≠ faceOf M d)
    (h2 : faceOf M x.1.1 ≠ faceOf M (M.α d)) :
    rawFaceWord (M.deleteEdge d) (fun z ↦ lbl z.1.1) x = rawFaceWord M lbl x.1.1 := by
  have hpow : ∀ k : ℕ, (((M.deleteEdge d).φ ^ k) x).1.1 = (M.φ ^ k) x.1.1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      exact deleteEdge_φ_eq_of_ne M d _
        (fun h ↦ h1 (by rw [← faceOf_pow_φ M k x.1.1, ← ih, ← faceOf_φ M, h]))
        (fun h ↦ h2 (by rw [← faceOf_pow_φ M k x.1.1, ← ih, ← faceOf_φ M, h]))
  have hcl : cycleLen (M.deleteEdge d).φ x = cycleLen M.φ x.1.1 := by
    have hle1 : cycleLen (M.deleteEdge d).φ x ≤ cycleLen M.φ x.1.1 := by
      by_contra hgt
      exact cycleLen_minimal (M.deleteEdge d).φ x (cycleLen_pos M.φ x.1.1) (by omega)
        (Subtype.ext (Subtype.ext ((hpow _).trans (pow_cycleLen M.φ x.1.1))))
    have hle2 : cycleLen M.φ x.1.1 ≤ cycleLen (M.deleteEdge d).φ x := by
      by_contra hgt
      exact cycleLen_minimal M.φ x.1.1 (cycleLen_pos (M.deleteEdge d).φ x) (by omega)
        ((hpow _).symm.trans (congrArg (fun z : (M.deleteEdge d).Dart ↦ z.1.1)
          (pow_cycleLen (M.deleteEdge d).φ x)))
    omega
  apply List.ext_getElem
  · simp [hcl]
  · intro i hi _; rw [rawFaceWord_getElem, rawFaceWord_getElem]; exact congrArg lbl (hpow i)

/-- Cycle relation for `M.deleteEdge d` when `faceOf M d ≠ faceOf M (M.α d)`. -/
theorem deleteEdge_diffFace_sameCycle_iff (M : CombMap) (d : M.Dart)
    (hdiff : ¬ M.φ.SameCycle d (M.α d)) (x y : (M.deleteEdge d).Dart) :
    (M.deleteEdge d).φ.SameCycle x y ↔
      M.φ.SameCycle x.1.1 y.1.1 ∨
      (faceOf M x.1.1 = faceOf M d ∧ faceOf M y.1.1 = faceOf M (M.α d)) ∨
      (faceOf M x.1.1 = faceOf M (M.α d) ∧ faceOf M y.1.1 = faceOf M d) := by
  classical
  have hmul_swap : M.φ * Equiv.swap d (M.α d) =
      Equiv.swap (M.φ d) (M.φ (M.α d)) * M.φ := by
    ext z; simp only [Equiv.Perm.mul_apply]
    by_cases h1 : z = d
    · subst h1; simp
    · by_cases h2 : z = M.α d
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (M.φ.injective h))
            (fun h ↦ h2 (M.φ.injective h))]
  rw [deleteEdge_φ_sameCycle_iff M d x y, hmul_swap,
    sameCycle_swap_mul_iff_of_not_sameCycle M.φ (fun h ↦ hdiff
      ((faceOf_eq_iff M d (M.α d)).mp
        ((faceOf_φ M d).symm.trans ((Quotient.sound h).trans (faceOf_φ M (M.α d))))))]
  have hf1_iff : ∀ z, M.φ.SameCycle z (M.φ d) ↔ faceOf M z = faceOf M d := fun z ↦ by
    rw [← faceOf_eq_iff, faceOf_φ]
  have hf2_iff : ∀ z, M.φ.SameCycle z (M.φ (M.α d)) ↔ faceOf M z = faceOf M (M.α d) := fun z ↦ by
    rw [← faceOf_eq_iff, faceOf_φ]
  simp only [hf1_iff, hf2_iff]

/-- Helper: orbit step lemma when avoiding `d` and `M.α d`. -/
private lemma deleteEdge_pow_of_avoid (M : CombMap) (d : M.Dart) (x₀ : (M.deleteEdge d).Dart)
    (u : M.Dart) (m : ℕ) (hx₀ : x₀.1.1 = M.φ u)
    (hmid : ∀ k, 1 ≤ k → k < m → (M.φ ^ (k + 1)) u ≠ d ∧ (M.φ ^ (k + 1)) u ≠ M.α d) :
    ∀ k < m, (((M.deleteEdge d).φ ^ k) x₀).1.1 = (M.φ ^ (k + 1)) u := fun k ↦ by
  induction k with
  | zero => intro _; rw [pow_zero, Equiv.Perm.coe_one, id_eq, zero_add, pow_one]; exact hx₀
  | succ k ih =>
    intro hk
    rw [pow_succ', Equiv.Perm.mul_apply, deleteEdge_φ_eq_of_ne M d _
      (by rw [ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
          exact (hmid (k + 1) (by omega) hk).1)
      (by rw [ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
          exact (hmid (k + 1) (by omega) hk).2),
      ih (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']

/-- Helper: if the opposite face `e'` is a 1-gon (`M.φ e' = e'`), the surviving face starting
at `M.φ e` has `rawFaceWord` equal to `rawArcWord M lbl (M.φ e) (cycleLen M.φ e - 1)`. -/
private lemma rawFaceWord_tail_orbit (M : CombMap) (d e e' : M.Dart) (lbl : M.Dart → Letter H)
    (hee' : (e = d ∧ e' = M.α d) ∨ (e = M.α d ∧ e' = d)) (hfix : M.φ e' = e')
    (hφe : M.φ e ≠ e) (hdiff : ¬ M.φ.SameCycle d (M.α d)) :
    let M' := M.deleteEdge d
    let L := cycleLen M.φ e
    2 ≤ L ∧ ∃ x₀ : M'.Dart, x₀.1.1 = M.φ e ∧
      rawFaceWord M' (fun z ↦ lbl z.1.1) x₀ = rawArcWord M lbl (M.φ e) (L - 1) := by
  set M' := M.deleteEdge d; set L := cycleLen M.φ e
  have hL_pos : 0 < L := cycleLen_pos M.φ e
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have h1 := pow_cycleLen M.φ e; change (M.φ ^ L) e = e at h1
    rw [show L = 1 by omega, pow_one] at h1; exact hφe h1
  have hne_both : ∀ k, 1 ≤ k → k < L → (M.φ ^ k) e ≠ d ∧ (M.φ ^ k) e ≠ M.α d := fun k hk1 hk ↦ by
    have h1 : (M.φ ^ k) e ≠ e := cycleLen_minimal M.φ e hk1 hk
    have h2 : (M.φ ^ k) e ≠ e' := fun h ↦ by
      rcases hee' with ⟨hed, hee'⟩ | ⟨hed, hee'⟩
      · rw [hed] at h; rw [hee'] at h
        exact hdiff ((sameCycle_iff_exists_nat_pow M.φ d (M.α d)).mpr ⟨k, h⟩)
      · rw [hed] at h; rw [hee'] at h
        exact hdiff ((sameCycle_iff_exists_nat_pow M.φ (M.α d) d).mpr ⟨k, h⟩).symm
    rcases hee' with ⟨hed, hee'⟩ | ⟨hed, hee'⟩
    · exact ⟨hed ▸ h1, hee' ▸ h2⟩
    · exact ⟨hee' ▸ h2, hed ▸ h1⟩
  have hx₀_ne : M.φ e ≠ d ∧ M.φ e ≠ M.α d := by simpa [pow_one] using hne_both 1 (by omega) hL2
  let x₀ : M'.Dart := ⟨⟨M.φ e, hx₀_ne.1⟩, hx₀_ne.2⟩
  have hpow := deleteEdge_pow_of_avoid M d x₀ e (L - 1) rfl
    (fun k hk1 hk ↦ hne_both (k + 1) (by omega) (by omega))
  have hret : (M'.φ ^ (L - 1)) x₀ = x₀ := by
    rw [show L - 1 = (L - 2) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    apply Subtype.ext; apply Subtype.ext
    have hφ_prev : M.φ ((M'.φ ^ (L - 2)) x₀).1.1 = e := by
      rw [hpow (L - 2) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
        show L - 2 + 1 + 1 = L by omega]; exact pow_cycleLen M.φ e
    have hval := deleteEdge_φ_val M d ((M'.φ ^ (L - 2)) x₀)
    rw [hφ_prev] at hval
    rcases hee' with ⟨hed, hee'⟩ | ⟨hed, hee'⟩
    · have h1 : M.φ (M.α d) = M.α d := by rw [← hee']; exact hfix
      have h2 : M.φ d ≠ d := fun h ↦ hφe (by rw [hed]; exact h)
      rw [hed] at hval; simp only [↓reduceIte, h1, h2] at hval
      exact hval.trans (congrArg M.φ hed.symm)
    · have h1 : M.φ d = d := by rw [← hee']; exact hfix
      rw [hed] at hval; simp only [(M.α_no_fix d), ↓reduceIte, h1] at hval
      exact hval.trans (congrArg M.φ hed.symm)
  have hcl : cycleLen M'.φ x₀ = L - 1 := by
    have hle : cycleLen M'.φ x₀ ≤ L - 1 := by
      by_contra hgt; exact cycleLen_minimal M'.φ x₀ (by omega) (by omega) hret
    have hge : L - 1 ≤ cycleLen M'.φ x₀ := by
      by_contra hlt
      have hp := cycleLen_pos M'.φ x₀
      have h1 := hpow (cycleLen M'.φ x₀) (by omega); rw [pow_cycleLen] at h1
      exact cycleLen_minimal M.φ e (j := cycleLen M'.φ x₀) hp (by omega)
        (M.φ.injective (by rw [← Equiv.Perm.mul_apply, ← pow_succ', ← h1]))
    omega
  refine ⟨hL2, x₀, rfl, ?_⟩
  apply List.ext_getElem
  · simp only [rawFaceWord_length, rawArcWord_length]; exact hcl
  · intro i hi _
    have hi' : i < L - 1 := by rw [rawFaceWord_length, hcl] at hi; exact hi
    rw [rawFaceWord_getElem, rawArcWord_getElem, hpow i hi', pow_succ, Equiv.Perm.mul_apply]

/-- Exact merged face word when deleting an edge `{d, M.α d}` separating two distinct faces
`faceOf M d ≠ faceOf M (M.α d)` (assuming at least one face has length `≥ 2`). -/
theorem deleteEdge_merged_faceWord (M : CombMap) (d : M.Dart) (lbl : M.Dart → Letter H)
    (lbl_α : ∀ x, lbl (M.α x) = invLetter (lbl x))
    (hdiff : ¬ M.φ.SameCycle d (M.α d))
    (hnot_loop : ¬ (M.φ d = d ∧ M.φ (M.α d) = M.α d)) :
    ∃ x₀ : (M.deleteEdge d).Dart,
      (faceOf M x₀.1.1 = faceOf M d ∨ faceOf M x₀.1.1 = faceOf M (M.α d)) ∧
      rawFaceWord (M.deleteEdge d) (fun z ↦ lbl z.1.1) x₀ =
        (rawFaceWord M lbl d).tail ++ (rawFaceWord M lbl (M.α d)).tail ∧
      evalLetters (rawFaceWord (M.deleteEdge d) (fun z ↦ lbl z.1.1) x₀) =
        (evalLetter (lbl d))⁻¹ * evalLetters (rawFaceWord M lbl d) *
          evalLetter (lbl d) * evalLetters (rawFaceWord M lbl (M.α d)) := by
  set M' := M.deleteEdge d; set L₁ := cycleLen M.φ d; set L₂ := cycleLen M.φ (M.α d)
  have hL₁_pos : 0 < L₁ := cycleLen_pos M.φ d; have hL₂_pos : 0 < L₂ := cycleLen_pos M.φ (M.α d)
  have hcons_fw : ∀ u : M.Dart,
      rawFaceWord M lbl u = lbl u :: rawArcWord M lbl (M.φ u) (cycleLen M.φ u - 1) := fun u ↦ by
    have hp := cycleLen_pos M.φ u
    have h1 := rawArcWord_add M lbl u 1 (cycleLen M.φ u - 1)
    rw [show 1 + (cycleLen M.φ u - 1) = cycleLen M.φ u by omega, pow_one] at h1
    rw [rawFaceWord_def, h1]; rfl
  have htail₁ : (rawFaceWord M lbl d).tail = rawArcWord M lbl (M.φ d) (L₁ - 1) := by
    rw [hcons_fw d]; rfl
  have htail₂ : (rawFaceWord M lbl (M.α d)).tail =
      rawArcWord M lbl (M.φ (M.α d)) (L₂ - 1) := by rw [hcons_fw (M.α d)]; rfl
  have hev_rel : ∀ W : List (Letter H),
      W = (rawFaceWord M lbl d).tail ++ (rawFaceWord M lbl (M.α d)).tail →
      evalLetters W = (evalLetter (lbl d))⁻¹ * evalLetters (rawFaceWord M lbl d) *
          evalLetter (lbl d) * evalLetters (rawFaceWord M lbl (M.α d)) := fun W hW ↦ by
    have he1 : evalLetters (rawFaceWord M lbl d) =
        evalLetter (lbl d) * evalLetters (rawFaceWord M lbl d).tail := by
      rw [htail₁]; conv_lhs => rw [hcons_fw d, evalLetters_cons]
    have he2 : evalLetters (rawFaceWord M lbl (M.α d)) =
        (evalLetter (lbl d))⁻¹ * evalLetters (rawFaceWord M lbl (M.α d)).tail := by
      rw [htail₂]; conv_lhs => rw [hcons_fw (M.α d), evalLetters_cons, lbl_α, evalLetter_invLetter]
    rw [hW, evalLetters_append, he1, he2]; group
  by_cases hL₁ : L₁ = 1
  · have hφd : M.φ d = d := by
      have h := pow_cycleLen M.φ d; change (M.φ ^ L₁) d = d at h; rwa [hL₁, pow_one] at h
    have hφad : M.φ (M.α d) ≠ M.α d := fun h ↦ hnot_loop ⟨hφd, h⟩
    obtain ⟨_, x₀, hx₀, hw⟩ :=
      rawFaceWord_tail_orbit M d (M.α d) d lbl (Or.inr ⟨rfl, rfl⟩) hφd hφad hdiff
    have hword : rawFaceWord M' (fun z ↦ lbl z.1.1) x₀ =
        (rawFaceWord M lbl d).tail ++ (rawFaceWord M lbl (M.α d)).tail := by
      rw [htail₁, htail₂, show L₁ - 1 = 0 by omega]; simpa [rawArcWord] using hw
    exact ⟨x₀, Or.inr (by rw [hx₀]; exact faceOf_φ M (M.α d)), hword, hev_rel _ hword⟩
  · by_cases hL₂ : L₂ = 1
    · have hφad : M.φ (M.α d) = M.α d := by
        have h := pow_cycleLen M.φ (M.α d)
        change (M.φ ^ L₂) (M.α d) = M.α d at h; rwa [hL₂, pow_one] at h
      have hφd : M.φ d ≠ d := fun h ↦ hnot_loop ⟨h, hφad⟩
      obtain ⟨_, x₀, hx₀, hw⟩ :=
        rawFaceWord_tail_orbit M d d (M.α d) lbl (Or.inl ⟨rfl, rfl⟩) hφad hφd hdiff
      have hword : rawFaceWord M' (fun z ↦ lbl z.1.1) x₀ =
          (rawFaceWord M lbl d).tail ++ (rawFaceWord M lbl (M.α d)).tail := by
        rw [htail₁, htail₂, show L₂ - 1 = 0 by omega]; simpa [rawArcWord] using hw
      exact ⟨x₀, Or.inl (by rw [hx₀]; exact faceOf_φ M d), hword, hev_rel _ hword⟩
    · have hL₁_ge2 : 2 ≤ L₁ := by omega
      have hL₂_ge2 : 2 ≤ L₂ := by omega
      have hne_ad_pow : ∀ k : ℕ, (M.φ ^ k) d ≠ M.α d := fun k h ↦
        hdiff ((sameCycle_iff_exists_nat_pow M.φ d (M.α d)).mpr ⟨k, h⟩)
      have hne_d_pow : ∀ k : ℕ, (M.φ ^ k) (M.α d) ≠ d := fun k h ↦
        hdiff ((sameCycle_iff_exists_nat_pow M.φ (M.α d) d).mpr ⟨k, h⟩).symm
      have hne_d_mid : ∀ k : ℕ, 1 ≤ k → k < L₁ → (M.φ ^ k) d ≠ d := fun k hk1 hk ↦
        cycleLen_minimal M.φ d hk1 hk
      have hne_ad_mid : ∀ k : ℕ, 1 ≤ k → k < L₂ → (M.φ ^ k) (M.α d) ≠ M.α d := fun k hk1 hk ↦
        cycleLen_minimal M.φ (M.α d) hk1 hk
      have hφd : M.φ d ≠ d := by simpa [pow_one] using hne_d_mid 1 (by omega) hL₁_ge2
      have hφad : M.φ (M.α d) ≠ M.α d := by simpa [pow_one] using hne_ad_mid 1 (by omega) hL₂_ge2
      let x₀ : M'.Dart := ⟨⟨M.φ d, hφd⟩, by simpa [pow_one] using hne_ad_pow 1⟩
      have hpow1 := deleteEdge_pow_of_avoid M d x₀ d (L₁ - 1) rfl
        (fun k hk1 hk ↦ ⟨hne_d_mid (k + 1) (by omega) (by omega), hne_ad_pow _⟩)
      have hjump : ((M'.φ ^ (L₁ - 1)) x₀).1.1 = M.φ (M.α d) := by
        rw [show L₁ - 1 = (L₁ - 2) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
        have hφ_prev : M.φ ((M'.φ ^ (L₁ - 2)) x₀).1.1 = d := by
          rw [hpow1 (L₁ - 2) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
            show L₁ - 2 + 1 + 1 = L₁ by omega]; exact pow_cycleLen M.φ d
        exact deleteEdge_φ_of_eq_d M d _ hφ_prev hφad
      have hpow2 : ∀ j < L₂ - 1,
          ((M'.φ ^ (L₁ - 1 + j)) x₀).1.1 = (M.φ ^ (j + 1)) (M.α d) := fun j hj ↦ by
        rw [add_comm, pow_add, Equiv.Perm.mul_apply]
        exact deleteEdge_pow_of_avoid M d ((M'.φ ^ (L₁ - 1)) x₀) (M.α d) (L₂ - 1) hjump
          (fun k hk1 hk ↦ ⟨hne_d_pow _, hne_ad_mid (k + 1) (by omega) (by omega)⟩) j hj
      have hret : (M'.φ ^ (L₁ - 1 + (L₂ - 1))) x₀ = x₀ := by
        rw [show L₁ - 1 + (L₂ - 1) = (L₁ - 1 + (L₂ - 2)) + 1 by omega, pow_succ',
          Equiv.Perm.mul_apply]
        apply Subtype.ext; apply Subtype.ext
        have hφ_prev : M.φ ((M'.φ ^ (L₁ - 1 + (L₂ - 2))) x₀).1.1 = M.α d := by
          rw [hpow2 (L₂ - 2) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
            show L₂ - 2 + 1 + 1 = L₂ by omega]; exact pow_cycleLen M.φ (M.α d)
        exact deleteEdge_φ_of_eq_ad M d _ hφ_prev hφd
      have hcl : cycleLen M'.φ x₀ = L₁ - 1 + (L₂ - 1) := by
        have hle : cycleLen M'.φ x₀ ≤ L₁ - 1 + (L₂ - 1) := by
          by_contra hgt; exact cycleLen_minimal M'.φ x₀ (by omega) (by omega) hret
        have hge : L₁ - 1 + (L₂ - 1) ≤ cycleLen M'.φ x₀ := by
          by_contra hlt
          have hp := cycleLen_pos M'.φ x₀
          by_cases hc : cycleLen M'.φ x₀ < L₁ - 1
          · have h1 := hpow1 (cycleLen M'.φ x₀) hc; rw [pow_cycleLen] at h1
            exact cycleLen_minimal M.φ d hp (by omega)
              (M.φ.injective (by rw [← Equiv.Perm.mul_apply, ← pow_succ', ← h1]))
          · have h1 := hpow2 (cycleLen M'.φ x₀ - (L₁ - 1)) (by omega)
            rw [show L₁ - 1 + (cycleLen M'.φ x₀ - (L₁ - 1)) = cycleLen M'.φ x₀ by omega,
              pow_cycleLen] at h1
            exact hdiff (((sameCycle_iff_exists_nat_pow M.φ d (M.φ d)).mpr ⟨1, by simp⟩).trans
              (by rw [show M.φ d = x₀.1.1 from rfl, h1]
                  exact ((sameCycle_iff_exists_nat_pow M.φ (M.α d) _).mpr ⟨_, rfl⟩).symm))
        omega
      have hword : rawFaceWord M' (fun z ↦ lbl z.1.1) x₀ =
          (rawFaceWord M lbl d).tail ++ (rawFaceWord M lbl (M.α d)).tail := by
        rw [htail₁, htail₂]
        apply List.ext_getElem
        · simp [hcl]
        · intro i hi _
          have hi' : i < L₁ - 1 + (L₂ - 1) := by simpa [hcl] using hi
          rw [rawFaceWord_getElem]
          by_cases hlt : i < L₁ - 1
          · rw [List.getElem_append_left (by simp; omega), rawArcWord_getElem, hpow1 i hlt,
              pow_succ, Equiv.Perm.mul_apply]
          · rw [List.getElem_append_right (by simp; omega), rawArcWord_getElem]
            have hlen1 : (rawArcWord M lbl (M.φ d) (L₁ - 1)).length = L₁ - 1 :=
              rawArcWord_length _ _ _ _
            have hp2 := hpow2 (i - (L₁ - 1)) (by omega)
            rw [show L₁ - 1 + (i - (L₁ - 1)) = i by omega] at hp2
            rw [hlen1, hp2, pow_succ, Equiv.Perm.mul_apply]
      exact ⟨x₀, Or.inl (faceOf_φ M d), hword, hev_rel _ hword⟩

/-- Core combinatorial invariants for deleting a spur `d` (`M.φ d = M.α d`, `M.σ d ≠ d`) and
dropping the resulting isolated vertex. -/
theorem deleteSpur_core_fp (M : CombMap) (hiso : IsEmpty M.Iso)
    (hconn : M.numComps = 1) (hpl : M.eulerChar = 2)
    (d : M.Dart) (hφd : M.φ d = M.α d) (hσd : M.σ d ≠ d) :
    IsEmpty (M.deleteEdge d).dropIso.Iso ∧ (M.deleteEdge d).dropIso.numComps = 1 ∧
      (M.deleteEdge d).dropIso.eulerChar = 2 ∧
      Fintype.card (M.deleteEdge d).dropIso.Dart + 2 = Fintype.card M.Dart ∧
      (M.deleteEdge d).dropIso.numFaces ≤ M.numFaces ∧
      (∀ x : (M.deleteEdge d).dropIso.Dart, ((M.deleteEdge d).dropIso.φ x).1.1 =
        if M.φ x.1.1 = d then M.φ (M.α d) else M.φ x.1.1) ∧
      (∀ x y : (M.deleteEdge d).dropIso.Dart,
        (M.deleteEdge d).dropIso.φ.SameCycle x y ↔ M.φ.SameCycle x.1.1 y.1.1) := by
  classical
  set M' := (M.deleteEdge d).dropIso
  have hσad : M.σ (M.α d) = M.α d := by rwa [CombMap.φ_apply] at hφd
  have hsc_d : M.φ.SameCycle d (M.α d) :=
    (sameCycle_iff_exists_nat_pow M.φ d (M.α d)).mpr ⟨1, by simpa using hφd⟩
  have hdel := M.planar_deleteEdge_sameFace d (by rw [hpl, hconn]; norm_num) hsc_d
  have hiso1 := deleteEdge_card_iso_of_spur M d hiso hσd hσad
  have hdrop := (M.deleteEdge d).dropIso_invariants
  have hCdel : (M.deleteEdge d).numComps = 2 := by omega
  have hconn' : M'.numComps = 1 := by
    have h1 : M'.numComps + Fintype.card (M.deleteEdge d).Iso = (M.deleteEdge d).numComps :=
      hdrop.2.2.2.1
    omega
  have hpl' : M'.eulerChar = 2 := by
    have h1 : (M.deleteEdge d).eulerChar = 4 := by rw [hdel.2, hCdel]; norm_num
    have h2 : M'.eulerChar + 2 * (Fintype.card (M.deleteEdge d).Iso : ℤ) =
      (M.deleteEdge d).eulerChar := hdrop.2.2.2.2
    omega
  have hφ_val : ∀ x : M'.Dart,
      (M'.φ x).1.1 = if M.φ x.1.1 = d then M.φ (M.α d) else M.φ x.1.1 := fun x ↦ by
    have hne1 : M.φ x.1.1 ≠ M.α d := fun h ↦ x.1.2 (M.φ.injective (h.trans hφd.symm))
    have hne2 : M.φ (M.α d) ≠ M.α d := fun h ↦ M.α_no_fix d (M.φ.injective (h.trans hφd.symm))
    by_cases h : M.φ x.1.1 = d
    · simp only [h, ↓reduceIte]; exact deleteEdge_φ_of_eq_d M d x h hne2
    · simp only [h, ↓reduceIte]; exact deleteEdge_φ_eq_of_ne M d x h hne1
  have hφ_sc : ∀ x y : M'.Dart,
      M'.φ.SameCycle x y ↔ M.φ.SameCycle x.1.1 y.1.1 := fun x y ↦ by
    rw [show M'.φ.SameCycle x y ↔ (M.φ * Equiv.swap d (M.α d)).SameCycle x.1.1 y.1.1 from
      deleteEdge_φ_sameCycle_iff M d x y]
    let ψ := M.φ * Equiv.swap d (M.α d); let p := puncturePerm M.φ (M.α d)
    have hstep : ∀ u : {z : M.Dart // z ≠ M.α d}, ψ u.1 = (p u).1 := fun u ↦ by
      rw [puncturePerm_val_apply]
      by_cases hu : u.1 = d
      · have hψ : ψ u.1 = M.φ (M.α d) := by simp [ψ, hu, Equiv.Perm.mul_apply]
        have hφu : M.φ u.1 = M.α d := by rw [hu, hφd]
        simp only [hψ, hφu, ↓reduceIte]
      · have hψ : ψ u.1 = M.φ u.1 := by
          simp [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu u.2]
        have hφu : M.φ u.1 ≠ M.α d := fun h ↦ hu (M.φ.injective (h.trans hφd.symm))
        simp only [hψ, hφu, ↓reduceIte]
    have hpow : ∀ (k : ℕ) (u : {z : M.Dart // z ≠ M.α d}), (ψ ^ k) u.1 = ((p ^ k) u).1 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro u; rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep, pow_succ', Equiv.Perm.mul_apply]
    have hψ_iff : ψ.SameCycle x.1.1 y.1.1 ↔ p.SameCycle ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ := by
      rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]; constructor
      · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext ((hpow k ⟨x.1.1, x.2⟩).symm.trans hk)⟩
      · rintro ⟨k, hk⟩; exact ⟨k, (hpow k _).trans (congrArg Subtype.val hk)⟩
    rw [hψ_iff, sameCycle_puncturePerm_iff]
  have hiso' : IsEmpty M'.Iso := CombMap.dropIso_isEmpty_iso _
  have hF_le : M'.numFaces ≤ M.numFaces := by
    rw [numFaces_eq_card_quot_fp M' hiso', numFaces_eq_card_quot_fp M hiso]
    refine Fintype.card_le_of_injective
      (Quotient.lift (fun x : M'.Dart ↦ faceOf M x.1.1) fun x y h ↦
        Quotient.sound ((hφ_sc x y).mp h)) fun f g hfg ↦
      Quotient.inductionOn₂ f g
        (fun x y h ↦ Quotient.sound ((hφ_sc x y).mpr (Quotient.exact h))) hfg
  exact ⟨hiso', hconn', hpl', deleteEdge_card_dart M d, hF_le, hφ_val, hφ_sc⟩

/-- Generic orbit-skipping lemma for folding/deleting two consecutive darts. -/
lemma skipTwo_orbit_fp {α β : Type*} [Finite α] [Finite β] [DecidableEq α]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (f : β → α) (hf : Function.Injective f)
    (dStart : α) {i : ℕ} (hi : i + 1 < cycleLen p dStart) (hL3 : 3 ≤ cycleLen p dStart)
    (hskip : ∀ x : β, f x ≠ (p ^ i) dStart → f x ≠ (p ^ (i + 1)) dStart →
      f (q x) = if p (f x) = (p ^ i) dStart then (p ^ (i + 2)) dStart else p (f x))
    (b₀ : β) (hb₀ : f b₀ = if i = 0 then (p ^ 2) dStart else dStart) :
    let L := cycleLen p dStart
    (∀ k < i, f ((q ^ k) b₀) = (p ^ k) dStart) ∧
    (∀ k, i ≤ k → k + 2 < L → f ((q ^ k) b₀) = (p ^ (k + 2)) dStart) ∧
    cycleLen q b₀ = L - 2 := by
  intro L
  have hinj := pow_injOn_fin_cycleLen p dStart
  have hne : ∀ a b : ℕ, a < L → b < L → a ≠ b → (p ^ a) dStart ≠ (p ^ b) dStart :=
    fun a b ha hb hab h ↦ hab (congrArg Fin.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ h))
  have hstep : ∀ k : ℕ, f ((q ^ k) b₀) ≠ (p ^ i) dStart →
      f ((q ^ k) b₀) ≠ (p ^ (i + 1)) dStart → f ((q ^ (k + 1)) b₀) =
        if p (f ((q ^ k) b₀)) = (p ^ i) dStart then (p ^ (i + 2)) dStart
        else p (f ((q ^ k) b₀)) :=
    fun k h1 h2 ↦ by rw [pow_succ', Equiv.Perm.mul_apply]; exact hskip _ h1 h2
  have hpow_step : ∀ n : ℕ, p ((p ^ n) dStart) = (p ^ (n + 1)) dStart :=
    fun n ↦ by rw [pow_succ', Equiv.Perm.mul_apply]
  have hlt : ∀ k < i, f ((q ^ k) b₀) = (p ^ k) dStart := by
    intro k hk; induction k with
    | zero =>
      have hi0 : i ≠ 0 := by omega
      simp [hb₀, hi0]
    | succ k ih =>
      have hk' := ih (by omega)
      rw [hstep k (hk' ▸ hne k i (by omega) (by omega) (by omega))
        (hk' ▸ hne k (i + 1) (by omega) (by omega) (by omega)), hk', hpow_step k]
      simp [hne (k + 1) i (by omega) (by omega) (by omega)]
  have hge : ∀ k, i ≤ k → k + 2 < L → f ((q ^ k) b₀) = (p ^ (k + 2)) dStart := by
    intro k hik hkL
    obtain ⟨m, rfl⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
    induction m with
    | zero =>
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp [hb₀]
      · have hp1 := hlt (i - 1) (by omega)
        rw [Nat.add_zero, show i = (i - 1) + 1 by omega,
          hstep (i - 1) (hp1 ▸ hne (i - 1) i (by omega) (by omega) (by omega))
            (hp1 ▸ hne (i - 1) (i + 1) (by omega) (by omega) (by omega)),
          hp1, hpow_step (i - 1), show i - 1 + 1 = i by omega]; simp
    | succ m ih =>
      have hpm := ih (by omega) (by omega)
      rw [show i + (m + 1) = (i + m) + 1 by omega,
        hstep (i + m) (hpm ▸ hne (i + m + 2) i (by omega) (by omega) (by omega))
          (hpm ▸ hne (i + m + 2) (i + 1) (by omega) (by omega) (by omega)),
        hpm, hpow_step (i + m + 2), show i + m + 2 + 1 = i + m + 3 by omega]
      simp [hne (i + m + 3) i (by omega) (by omega) (by omega)]
  have hpL : (p ^ L) dStart = dStart := pow_cycleLen p dStart
  have hret : (q ^ (L - 2)) b₀ = b₀ := by
    apply hf; rw [show L - 2 = (L - 3) + 1 by omega]
    by_cases hi_last : i = L - 2
    · have hp1 := hlt (L - 3) (by omega)
      rw [hstep (L - 3) (hp1 ▸ hne (L - 3) i (by omega) (by omega) (by omega))
        (hp1 ▸ hne (L - 3) (i + 1) (by omega) (by omega) (by omega)),
        hp1, hpow_step (L - 3), show L - 3 + 1 = i by omega]
      have hi0 : i ≠ 0 := by omega
      simp only [↓reduceIte, hb₀, hi0, show i + 2 = L by omega, hpL]
    · have hp1 := hge (L - 3) (by omega) (by omega)
      rw [hstep (L - 3) (hp1 ▸ hne (L - 3 + 2) i (by omega) (by omega) (by omega))
        (hp1 ▸ hne (L - 3 + 2) (i + 1) (by omega) (by omega) (by omega)),
        hp1, show L - 3 + 2 = L - 1 by omega, hpow_step (L - 1),
        show L - 1 + 1 = L by omega, hpL]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp [hb₀]
      · have h0 : dStart ≠ (p ^ i) dStart := by
          simpa using hne 0 i (by omega) (by omega) (by omega)
        have hi0 : i ≠ 0 := by omega
        simp [h0, hb₀, hi0]
  have hcl : cycleLen q b₀ = L - 2 := by
    have hle : cycleLen q b₀ ≤ L - 2 := by
      by_contra h; exact cycleLen_minimal q b₀ (by omega) (by omega) hret
    have hpos := cycleLen_pos q b₀; by_contra hne_c
    have hfix : f ((q ^ cycleLen q b₀) b₀) = f b₀ := congrArg f (pow_cycleLen q b₀)
    by_cases hci : cycleLen q b₀ < i
    · have hi0 : i ≠ 0 := by omega
      rw [hlt _ hci, hb₀] at hfix; simp only [hi0, ↓reduceIte] at hfix
      exact hne (cycleLen q b₀) 0 (by omega) (by omega) (by omega) (by simpa using hfix)
    · rw [hge _ (by omega) (by omega), hb₀] at hfix
      split_ifs at hfix with hi0
      · exact hne (cycleLen q b₀ + 2) 2 (by omega) (by omega) (by omega) hfix
      · exact hne (cycleLen q b₀ + 2) 0 (by omega) (by omega) (by omega) (by simpa using hfix)
  exact ⟨hlt, hge, hcl⟩

/-- Translates `skipTwo_orbit_fp` into a take/drop list identity. -/
lemma rawFaceWord_eq_take_drop_of_skipTwo {M : CombMap} (lbl : M.Dart → Letter H)
    {β : Type*} [Finite β] (q : Equiv.Perm β) (f : β → M.Dart) (dStart : M.Dart) (b₀ : β) {i : ℕ}
    (hi : i + 1 < cycleLen M.φ dStart)
    (hlt : ∀ k < i, f ((q ^ k) b₀) = (M.φ ^ k) dStart)
    (hge : ∀ k, i ≤ k → k + 2 < cycleLen M.φ dStart → f ((q ^ k) b₀) = (M.φ ^ (k + 2)) dStart)
    (hcl : cycleLen q b₀ = cycleLen M.φ dStart - 2) :
    (List.finRange (cycleLen q b₀)).map (fun j ↦ lbl (f ((q ^ j.1) b₀))) =
      (rawFaceWord M lbl dStart).take i ++ (rawFaceWord M lbl dStart).drop (i + 2) := by
  apply List.ext_getElem
  · simp [hcl]; omega
  · intro k h1 _
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hkL : k < cycleLen M.φ dStart - 2 := by simpa [hcl] using h1
    by_cases hki : k < i
    · rw [hlt k hki, List.getElem_append_left (by simp; omega), List.getElem_take,
        rawFaceWord_getElem]
    · rw [hge k (by omega) (by omega), List.getElem_append_right (by simp; omega),
        List.getElem_drop, rawFaceWord_getElem]
      have hlen_t : ((rawFaceWord M lbl dStart).take i).length = i := by simp; omega
      simp only [hlen_t, show i + 2 + (k - i) = k + 2 by omega]

end PeelingLemma

end Monoid.CoprodI
