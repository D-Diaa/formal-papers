module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.CoprodI

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Small Cancellation over Free Products of Groups

Defines reduced-word length, semi-reduced products, (weakly) cyclically reduced words,
symmetrized relator sets and their symmetrized closure, pieces, and the metric small-cancellation
condition $C'(1/n)$ over arbitrary indexed free products `Monoid.CoprodI H` of groups, following
Lyndon–Schupp Chapter V, Section 9.

## Main declarations

* `Monoid.CoprodI.toWord`, `Monoid.CoprodI.wordLen`: canonical reduced word and word length in
  `Monoid.CoprodI H` without requiring decidable equality hypotheses.
* `Monoid.CoprodI.IsSemiReduced`, `Monoid.CoprodI.isSemiReduced_iff_wordLen`: semi-reduced
  products (zero full-letter cancellations) and their word-length characterization
  `wordLen u + wordLen v ≤ wordLen (u * v) + 1`.
* `Monoid.CoprodI.IsCyclicallyReduced`, `Monoid.CoprodI.IsWeaklyCyclicallyReduced`: cyclically
  and weakly cyclically reduced elements of `Monoid.CoprodI H`, cyclic-rotation invariance, and
  existence of cyclically reduced conjugates (`Monoid.CoprodI.exists_isCyclicallyReduced_conj`).
* `Monoid.CoprodI.IsSymmetrized`, `Monoid.CoprodI.symmetrizedClosure`,
  `Monoid.CoprodI.isSymmetrized_symmetrizedClosure`,
  `Monoid.CoprodI.normalClosure_symmetrizedClosure`: symmetrized relator sets and normal closure
  invariance under symmetrization.
* `Monoid.CoprodI.IsPiece`, `Monoid.CoprodI.SatisfiesSmallCanc`: pieces and the $C'(1/n)$
  small-cancellation condition over `Monoid.CoprodI H`, with positive and negative witnesses on
  `Monoid.CoprodI (fun _ : Bool ↦ Multiplicative ℤ)`.
-/

@[expose] public section

namespace Monoid.CoprodI

section WordLength

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Canonical reduced word representing an element of `Monoid.CoprodI H`. -/
noncomputable def toWord (w : CoprodI H) : Word H := by
  classical
  exact Word.equiv w

/-- Definitional unfolding of `Monoid.CoprodI.toWord`. -/
theorem toWord_def (w : CoprodI H) :
    toWord w = @Word.equiv I H _ (Classical.decEq I) (fun i ↦ Classical.decEq (H i)) w := rfl

/-- Evaluating the canonical reduced word of `w` recovers `w`. -/
@[simp] theorem prod_toWord (w : CoprodI H) : (toWord w).prod = w := by
  classical
  exact (@Word.equiv I H _ (Classical.decEq I) (fun i ↦ Classical.decEq (H i))).symm_apply_apply w

/-- The canonical reduced word of `wd.prod` is `wd`. -/
@[simp] theorem toWord_prod (wd : Word H) : toWord wd.prod = wd := by
  classical
  exact (@Word.equiv I H _ (Classical.decEq I) (fun i ↦ Classical.decEq (H i))).apply_symm_apply wd

/-- Characterization of `toWord w = wd` via `wd.prod = w`. -/
theorem toWord_eq_iff {w : CoprodI H} {wd : Word H} : toWord w = wd ↔ wd.prod = w := by
  constructor
  · rintro rfl; exact prod_toWord w
  · rintro rfl; exact toWord_prod wd

/-- `toWord` is injective. -/
theorem toWord_injective : Function.Injective (toWord (H := H)) := fun x y h ↦ by
  rw [← prod_toWord x, ← prod_toWord y, h]

/-- The reduced word of `1` is `Word.empty`. -/
@[simp] theorem toWord_one : toWord (1 : CoprodI H) = Word.empty :=
  toWord_eq_iff.mpr Word.prod_empty

/-- The reduced word of a non-identity factor element `of g` is the singleton `[⟨i, g⟩]`. -/
theorem toWord_of_ne_one {i : I} {g : H i} (hg : g ≠ 1) :
    (toWord (of g : CoprodI H)).toList = [⟨i, g⟩] := by
  let wd : Word H :=
    { toList := [⟨i, g⟩]
      ne_one := by simpa using hg
      chain_ne := List.isChain_singleton _ }
  have h : toWord (of g : CoprodI H) = wd :=
    toWord_eq_iff.mpr (by simp [wd, Word.prod])
  rw [h]

private lemma isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) : ∀ {L : List α}, L.IsChain R → L.reverse.IsChain R
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    have ih := isChain_reverse_of_symm hsym h.2
    rw [List.reverse_cons]
    refine List.IsChain.append ih (List.isChain_singleton a) fun x hx y hy ↦ ?_
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hy
    rw [List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
    simp only [List.getLast?_singleton, Option.mem_some_iff] at hx
    subst hx
    exact hsym a b h.1

/-- Formal inverse of a reduced `Word H`. -/
def Word.inv (wd : Word H) : Word H where
  toList := (wd.toList.map fun l ↦ (⟨l.1, l.2⁻¹⟩ : Σ i, H i)).reverse
  ne_one := by
    intro l hl
    rw [List.mem_reverse, List.mem_map] at hl
    rcases hl with ⟨a, ha, rfl⟩
    exact inv_ne_one.mpr (wd.ne_one a ha)
  chain_ne := by
    have h1 : (wd.toList.map fun l : Σ i, H i ↦ (⟨l.1, l.2⁻¹⟩ : Σ i, H i)).IsChain
        (fun a b ↦ a.1 ≠ b.1) :=
      List.isChain_map_of_isChain (fun l : Σ i, H i ↦ (⟨l.1, l.2⁻¹⟩ : Σ i, H i))
        (fun _ _ h ↦ h) wd.chain_ne
    exact isChain_reverse_of_symm (fun _ _ h ↦ h.symm) h1

/-- Definitional unfolding of `Word.inv`. -/
theorem Word.inv_toList (wd : Word H) :
    wd.inv.toList = (wd.toList.map fun l ↦ (⟨l.1, l.2⁻¹⟩ : Σ i, H i)).reverse := rfl

/-- Evaluating `wd.inv` yields `wd.prod⁻¹`. -/
@[simp] theorem Word.prod_inv (wd : Word H) : wd.inv.prod = wd.prod⁻¹ := by
  have haux : ∀ L : List (Σ i, H i),
      ((L.map fun l ↦ (⟨l.1, l.2⁻¹⟩ : Σ i, H i)).reverse.map fun l ↦ (of l.2 : CoprodI H)).prod =
        (L.map fun l ↦ (of l.2 : CoprodI H)).prod⁻¹ := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih]
      simp [map_inv]
  exact haux wd.toList

/-- The canonical reduced word of `w⁻¹` is `(toWord w).inv`. -/
@[simp] theorem toWord_inv (w : CoprodI H) : toWord w⁻¹ = (toWord w).inv :=
  toWord_eq_iff.mpr (by rw [Word.prod_inv, prod_toWord])

/-- Length of the unique reduced word representing an element of `Monoid.CoprodI H`. -/
noncomputable def wordLen (w : CoprodI H) : ℕ :=
  (toWord w).toList.length

/-- Definitional unfolding of `Monoid.CoprodI.wordLen`. -/
theorem wordLen_def (w : CoprodI H) : wordLen w = (toWord w).toList.length := rfl

/-- The identity element has word length `0`. -/
@[simp] theorem wordLen_one : wordLen (1 : CoprodI H) = 0 := by
  simp [wordLen]

/-- Word length of a factor element `of g` is `0` if `g = 1` and `1` otherwise. -/
theorem wordLen_of {i : I} (g : H i) : wordLen (of g : CoprodI H) = by
    classical exact if g = 1 then 0 else 1 := by
  classical
  by_cases hg : g = 1
  · subst hg; simp
  · simp [hg, wordLen, toWord_of_ne_one hg]

/-- A non-identity factor element `of g` has word length `1`. -/
@[simp] theorem wordLen_of_ne_one {i : I} {g : H i} (hg : g ≠ 1) :
    wordLen (of g : CoprodI H) = 1 := by
  rw [wordLen_def, toWord_of_ne_one hg]; rfl

/-- Inversion preserves word length. -/
@[simp] theorem wordLen_inv (w : CoprodI H) : wordLen w⁻¹ = wordLen w := by
  simp [wordLen, Word.inv_toList]

/-- An element of `Monoid.CoprodI H` has word length `0` iff it equals `1`. -/
@[simp] theorem wordLen_eq_zero_iff {w : CoprodI H} : wordLen w = 0 ↔ w = 1 := by
  constructor
  · intro h
    have hnil : (toWord w).toList = [] := List.eq_nil_of_length_eq_zero h
    have heq : toWord w = Word.empty := Word.ext hnil
    rw [← prod_toWord w, heq, Word.prod_empty]
  · rintro rfl; exact wordLen_one

/-- An element of `Monoid.CoprodI H` has positive word length iff it is non-identity. -/
theorem wordLen_pos_iff {w : CoprodI H} : 0 < wordLen w ↔ w ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wordLen_eq_zero_iff]

/-- Helper: multiplying on the left by a single letter increases word length by at most `1`. -/
private lemma wordLen_of_mul_le {i : I} (g : H i) (w : CoprodI H) :
    wordLen (of g * w) ≤ wordLen w + 1 := by
  classical
  have h1 : toWord (of g * w) = of g • toWord w := by
    rw [toWord_eq_iff, Word.prod_smul, prod_toWord]
  rw [wordLen_def, wordLen_def, h1, Word.of_smul_def, Word.rcons]
  have htail : (Word.equivPair i (toWord w)).tail.toList.length ≤ (toWord w).toList.length := by
    have h := congrArg (fun u : Word H ↦ u.toList.length)
      ((Word.equivPair i).symm_apply_apply (toWord w))
    rw [Word.equivPair_symm, Word.rcons] at h
    split_ifs at h <;> simp [← h]
  split_ifs
  · exact le_trans htail (Nat.le_succ _)
  · simp only [Word.cons_toList, List.length_cons]
    exact Nat.succ_le_succ htail

/-- Subadditivity of word length in `Monoid.CoprodI H`. -/
theorem wordLen_mul_le (u v : CoprodI H) : wordLen (u * v) ≤ wordLen u + wordLen v := by
  have haux : ∀ (L : List (Σ i, H i)) (v : CoprodI H),
      wordLen ((L.map fun l ↦ (of l.2 : CoprodI H)).prod * v) ≤ L.length + wordLen v := by
    intro L v
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, mul_assoc, List.length_cons]
      have h1 := wordLen_of_mul_le a.2 ((t.map fun l ↦ (of l.2 : CoprodI H)).prod * v)
      omega
  have hu := haux (toWord u).toList v
  change wordLen ((toWord u).prod * v) ≤ wordLen u + wordLen v at hu
  rwa [prod_toWord] at hu

/-- Lower bound on `wordLen (u * v)` from the triangle inequality. -/
theorem wordLen_sub_le_wordLen_mul (u v : CoprodI H) :
    wordLen u ≤ wordLen (u * v) + wordLen v := by
  have h := wordLen_mul_le (u * v) v⁻¹
  simpa using h

/-- Splitting a reduced word `L₁ ++ L₂` produces reduced words whose lengths add. -/
theorem wordLen_append_of_word {wd : Word H} {L₁ L₂ : List (Σ i, H i)}
    (hsplit : wd.toList = L₁ ++ L₂) :
    ∃ (u v : CoprodI H),
      (toWord u).toList = L₁ ∧ (toWord v).toList = L₂ ∧
      wd.prod = u * v ∧ wordLen wd.prod = wordLen u + wordLen v := by
  have hne₁ : ∀ l ∈ L₁, l.2 ≠ 1 := fun l hl ↦ wd.ne_one l (hsplit ▸ List.mem_append_left L₂ hl)
  have hne₂ : ∀ l ∈ L₂, l.2 ≠ 1 := fun l hl ↦ wd.ne_one l (hsplit ▸ List.mem_append_right L₁ hl)
  have hch : (L₁ ++ L₂).IsChain (fun a b ↦ a.1 ≠ b.1) := hsplit ▸ wd.chain_ne
  let w₁ : Word H := ⟨L₁, hne₁, hch.left_of_append⟩
  let w₂ : Word H := ⟨L₂, hne₂, hch.right_of_append⟩
  refine ⟨w₁.prod, w₂.prod, by rw [toWord_prod], by rw [toWord_prod], ?_, ?_⟩
  · simp [Word.prod, w₁, w₂, hsplit]
  · simp [wordLen, toWord_prod, hsplit, w₁, w₂]

/-- Any element of `Monoid.CoprodI H` with `wordLen w ≤ 1` is `of g` for some factor element `g`,
or equals `1`. -/
theorem wordLen_le_one_iff {w : CoprodI H} :
    wordLen w ≤ 1 ↔ w = 1 ∨ ∃ (i : I) (g : H i), w = of g := by
  constructor
  · intro h
    cases hL : (toWord w).toList with
    | nil =>
      left; exact wordLen_eq_zero_iff.mp (by rw [wordLen_def, hL]; rfl)
    | cons a t =>
      have ht : t = [] := by
        have hlen : (a :: t).length ≤ 1 := hL ▸ h
        cases t with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst ht
      right
      refine ⟨a.1, a.2, ?_⟩
      rw [← prod_toWord w]
      simp [Word.prod, hL]
  · rintro (rfl | ⟨i, g, rfl⟩)
    · simp
    · classical
      rw [wordLen_of]; split_ifs <;> omega

end WordLength

section SemiReduced

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Two non-identity letters `⟨i, g⟩` and `⟨j, h⟩` satisfy `of g * of h = 1` iff they lie in the
same factor and are inverses. -/
theorem of_mul_of_eq_one_iff {i j : I} {g : H i} {h : H j} (hg : g ≠ 1) (hh : h ≠ 1) :
    (of g : CoprodI H) * of h = 1 ↔ ∃ hij : i = j, (hij ▸ g) * h = 1 := by
  constructor
  · intro heq
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, of_injective i ?_⟩
      simpa [map_mul, map_one] using heq
    · exfalso
      let wd : Word H :=
        { toList := [⟨i, g⟩, ⟨j, h⟩]
          ne_one := by
            intro l hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact hg
            · exact hh
          chain_ne := List.isChain_pair.mpr hij }
      have hprod : wd.prod = of g * of h := by simp [wd, Word.prod]
      have hlen : wordLen (of g * of h : CoprodI H) = 2 := by
        rw [← hprod, wordLen_def, toWord_prod]; rfl
      rw [heq, wordLen_one] at hlen
      omega
  · rintro ⟨rfl, hmul⟩
    rw [← map_mul, hmul, map_one]

/-- `IsSemiReduced u v` holds when no full letter cancels in the product `u * v`, i.e., either
`u = 1`, `v = 1`, or the last letter of `toWord u` and the first letter of `toWord v` are not
inverses of each other. -/
def IsSemiReduced (u v : CoprodI H) : Prop :=
  ∀ a ∈ (toWord u).toList.getLast?, ∀ b ∈ (toWord v).toList.head?,
    (of a.2 : CoprodI H) * of b.2 ≠ 1

/-- Definitional unfolding of `Monoid.CoprodI.IsSemiReduced`. -/
theorem isSemiReduced_def (u v : CoprodI H) :
    IsSemiReduced u v =
      ∀ a ∈ (toWord u).toList.getLast?, ∀ b ∈ (toWord v).toList.head?,
        (of a.2 : CoprodI H) * of b.2 ≠ 1 := rfl

/-- `IsSemiReduced 1 v` holds for all `v`. -/
@[simp] theorem isSemiReduced_one_left (v : CoprodI H) : IsSemiReduced 1 v := by
  intro a ha; simp at ha

/-- `IsSemiReduced u 1` holds for all `u`. -/
@[simp] theorem isSemiReduced_one_right (u : CoprodI H) : IsSemiReduced u 1 := by
  intro _ _ b hb; simp at hb

/-- Semi-reducedness is symmetric under formal inversion `(u, v) ↦ (v⁻¹, u⁻¹)`. -/
theorem isSemiReduced_inv_iff {u v : CoprodI H} :
    IsSemiReduced v⁻¹ u⁻¹ ↔ IsSemiReduced u v := by
  have haux : ∀ (x y : CoprodI H), IsSemiReduced x y → IsSemiReduced y⁻¹ x⁻¹ := by
    intro x y hxy a ha b hb heq
    rw [toWord_inv, Word.inv_toList, List.getLast?_reverse, List.head?_map,
      Option.mem_map] at ha
    rw [toWord_inv, Word.inv_toList, List.head?_reverse, List.getLast?_map,
      Option.mem_map] at hb
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    apply hxy b' hb' a' ha'
    have hinv : ((of a'.2⁻¹ : CoprodI H) * of b'.2⁻¹)⁻¹ = 1 := by rw [heq, inv_one]
    simpa [mul_inv_rev, map_inv] using hinv
  exact ⟨fun h ↦ by simpa using haux v⁻¹ u⁻¹ h, haux u v⟩

private lemma exists_snoc_of_ne_nil {α : Type*} {L : List α} (h : L ≠ []) :
    ∃ (init : List α) (a : α), L = init ++ [a] := by
  refine ⟨L.dropLast, L.getLast h, (List.dropLast_append_getLast h).symm⟩

/-- Word-length characterization of semi-reduced products: `u * v` is semi-reduced iff
`wordLen u + wordLen v ≤ wordLen (u * v) + 1`. -/
theorem isSemiReduced_iff_wordLen {u v : CoprodI H} :
    IsSemiReduced u v ↔ wordLen u + wordLen v ≤ wordLen (u * v) + 1 := by
  by_cases hu : (toWord u).toList = []
  · have hu1 : u = 1 := wordLen_eq_zero_iff.mp (by rw [wordLen_def, hu]; rfl)
    subst hu1; simp
  · by_cases hv : (toWord v).toList = []
    · have hv1 : v = 1 := wordLen_eq_zero_iff.mp (by rw [wordLen_def, hv]; rfl)
      subst hv1; simp
    · obtain ⟨L₁, a, hL₁⟩ := exists_snoc_of_ne_nil hu
      obtain ⟨b, L₂, hL₂⟩ := List.exists_cons_of_ne_nil hv
      have ha_mem : a ∈ (toWord u).toList.getLast? := by simp [hL₁]
      have hb_mem : b ∈ (toWord v).toList.head? := by simp [hL₂]
      have hlen_u : wordLen u = L₁.length + 1 := by simp [wordLen_def, hL₁]
      have hlen_v : wordLen v = L₂.length + 1 := by simp [wordLen_def, hL₂]
      have hch₁ : (L₁ ++ [a]).IsChain (fun x y ↦ x.1 ≠ y.1) := hL₁ ▸ (toWord u).chain_ne
      have hch₂ : (b :: L₂).IsChain (fun x y ↦ x.1 ≠ y.1) := hL₂ ▸ (toWord v).chain_ne
      have hne₁ : ∀ l ∈ L₁, l.2 ≠ 1 := fun l hl ↦ (toWord u).ne_one l (by simp [hL₁, hl])
      have hne₂ : ∀ l ∈ L₂, l.2 ≠ 1 := fun l hl ↦ (toWord v).ne_one l (by simp [hL₂, hl])
      let w₁ : Word H := ⟨L₁, hne₁, hch₁.left_of_append⟩
      let w₂ : Word H := ⟨L₂, hne₂, hch₂.tail⟩
      have hu_prod : u = w₁.prod * of a.2 := by
        rw [← prod_toWord u]; simp [Word.prod, w₁, hL₁]
      have hv_prod : v = of b.2 * w₂.prod := by
        rw [← prod_toWord v]; simp [Word.prod, w₂, hL₂]
      have huv : u * v = w₁.prod * ((of a.2 : CoprodI H) * of b.2) * w₂.prod := by
        rw [hu_prod, hv_prod]; group
      constructor
      · intro hsr
        have hab : (of a.2 : CoprodI H) * of b.2 ≠ 1 := hsr a ha_mem b hb_mem
        by_cases hij : a.1 = b.1
        · rcases a with ⟨i, g⟩; rcases b with ⟨j, h⟩
          dsimp only at hij; subst hij
          have hgh : g * h ≠ 1 := fun h1 ↦ hab (by rw [← map_mul, h1, map_one])
          let wd : Word H :=
            { toList := L₁ ++ ⟨i, g * h⟩ :: L₂
              ne_one := by
                intro l hl
                simp only [List.mem_append, List.mem_cons] at hl
                rcases hl with hl | rfl | hl
                · exact hne₁ l hl
                · exact hgh
                · exact hne₂ l hl
              chain_ne := by
                refine List.IsChain.append hch₁.left_of_append ?_ ?_
                · refine hch₂.tail.cons fun x hx ↦ ?_
                  exact (List.isChain_cons.mp hch₂).1 x hx
                · intro x hx y hy
                  simp only [List.head?_cons, Option.mem_some_iff] at hy
                  subst hy
                  exact (List.isChain_append.mp hch₁).2.2 x hx ⟨i, g⟩ (by simp) }
          have hprod : wd.prod = u * v := by
            rw [huv, ← map_mul]
            simp [wd, Word.prod, w₁, w₂, mul_assoc]
          have hlen_uv : wordLen (u * v) = L₁.length + L₂.length + 1 := by
            rw [← hprod, wordLen_def, toWord_prod]; simp [wd]; omega
          omega
        · let wd : Word H :=
            { toList := (toWord u).toList ++ (toWord v).toList
              ne_one := by
                intro l hl
                rcases List.mem_append.mp hl with hl | hl
                · exact (toWord u).ne_one l hl
                · exact (toWord v).ne_one l hl
              chain_ne := List.IsChain.append (toWord u).chain_ne (toWord v).chain_ne
                fun x hx y hy ↦ by
                  have hx' : x = a := by
                    rw [hL₁, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
                    simpa [eq_comm] using hx
                  have hy' : y = b := by rw [hL₂] at hy; simpa [eq_comm] using hy
                  subst hx'; subst hy'; exact hij }
          have hprod : wd.prod = u * v := by
            rw [← prod_toWord u, ← prod_toWord v]; simp [wd, Word.prod]
          have hlen_uv : wordLen (u * v) = wordLen u + wordLen v := by
            rw [← hprod, wordLen_def, toWord_prod]; simp [wd, wordLen_def]
          omega
      · intro hle x hx y hy heq
        have hx' : x = a := by
          rw [hL₁, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
          simpa [eq_comm] using hx
        have hy' : y = b := by rw [hL₂] at hy; simpa [eq_comm] using hy
        subst hx'; subst hy'
        rw [heq, mul_one] at huv
        have hmul_le : wordLen (u * v) ≤ L₁.length + L₂.length := by
          rw [huv]
          calc wordLen (w₁.prod * w₂.prod) ≤ wordLen w₁.prod + wordLen w₂.prod :=
                wordLen_mul_le _ _
            _ = L₁.length + L₂.length := by simp [wordLen_def, w₁, w₂]
        omega

/-- Every semi-reduced factorization `u * v` satisfies `wordLen u ≤ wordLen (u * v)`. -/
theorem wordLen_le_of_isSemiReduced {u v : CoprodI H} (h : IsSemiReduced u v) :
    wordLen u ≤ wordLen (u * v) := by
  by_cases hv : v = 1
  · subst hv; simp
  · have hpos : 0 < wordLen v := wordLen_pos_iff.mpr hv
    have hle := isSemiReduced_iff_wordLen.mp h
    omega

/-- In a semi-reduced product `u * v`, `wordLen v ≤ wordLen (u * v)`. -/
theorem wordLen_right_le_of_isSemiReduced {u v : CoprodI H} (h : IsSemiReduced u v) :
    wordLen v ≤ wordLen (u * v) := by
  have h' := wordLen_le_of_isSemiReduced (isSemiReduced_inv_iff.mpr h)
  rw [wordLen_inv, ← mul_inv_rev, wordLen_inv] at h'
  exact h'

/-- If `IsSemiReduced u v` and `u * v = 1`, then `u = 1` and `v = 1`. -/
theorem eq_one_of_isSemiReduced_mul_eq_one {u v : CoprodI H} (h : IsSemiReduced u v)
    (hmul : u * v = 1) : u = 1 ∧ v = 1 := by
  have h1 := wordLen_le_of_isSemiReduced h
  have h2 := wordLen_right_le_of_isSemiReduced h
  rw [hmul, wordLen_one] at h1 h2
  exact ⟨wordLen_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h1),
    wordLen_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h2)⟩

end SemiReduced

section CyclicallyReduced

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- An element `w : CoprodI H` is cyclically reduced if `wordLen w ≤ 1` or the first and last
letters of its reduced word lie in distinct factors. -/
def IsCyclicallyReduced (w : CoprodI H) : Prop :=
  wordLen w ≤ 1 ∨
    ∀ a ∈ (toWord w).toList.head?, ∀ b ∈ (toWord w).toList.getLast?, a.1 ≠ b.1

/-- Definitional unfolding of `Monoid.CoprodI.IsCyclicallyReduced`. -/
theorem isCyclicallyReduced_def (w : CoprodI H) :
    IsCyclicallyReduced w =
      (wordLen w ≤ 1 ∨
        ∀ a ∈ (toWord w).toList.head?, ∀ b ∈ (toWord w).toList.getLast?, a.1 ≠ b.1) := rfl

/-- An element `w : CoprodI H` is weakly cyclically reduced if `wordLen w ≤ 1` or the first and
last letters of its reduced word do not cancel (`IsSemiReduced w w`). -/
def IsWeaklyCyclicallyReduced (w : CoprodI H) : Prop :=
  wordLen w ≤ 1 ∨ IsSemiReduced w w

/-- Definitional unfolding of `Monoid.CoprodI.IsWeaklyCyclicallyReduced`. -/
theorem isWeaklyCyclicallyReduced_def (w : CoprodI H) :
    IsWeaklyCyclicallyReduced w = (wordLen w ≤ 1 ∨ IsSemiReduced w w) := rfl

/-- The identity element is cyclically reduced. -/
@[simp] theorem isCyclicallyReduced_one : IsCyclicallyReduced (1 : CoprodI H) :=
  Or.inl (by simp)

/-- The identity element is weakly cyclically reduced. -/
@[simp] theorem isWeaklyCyclicallyReduced_one : IsWeaklyCyclicallyReduced (1 : CoprodI H) :=
  Or.inl (by simp)

/-- Every cyclically reduced element is weakly cyclically reduced. -/
theorem IsCyclicallyReduced.isWeaklyCyclicallyReduced {w : CoprodI H}
    (h : IsCyclicallyReduced w) : IsWeaklyCyclicallyReduced w := by
  rcases h with hle | hne
  · exact Or.inl hle
  · right
    intro b hb a ha heq
    have ha_ne1 : a.2 ≠ 1 := (toWord w).ne_one a (List.mem_of_head? ha)
    have hb_ne1 : b.2 ≠ 1 := (toWord w).ne_one b (List.mem_of_getLast? hb)
    rcases (of_mul_of_eq_one_iff hb_ne1 ha_ne1).mp heq with ⟨hij, _⟩
    exact hne a ha b hb hij.symm

/-- Inversion preserves `IsCyclicallyReduced`. -/
theorem IsCyclicallyReduced.inv {w : CoprodI H} (h : IsCyclicallyReduced w) :
    IsCyclicallyReduced w⁻¹ := by
  rcases h with hle | hne
  · exact Or.inl (by simpa using hle)
  · right
    intro a ha b hb
    rw [toWord_inv, Word.inv_toList, List.head?_reverse, List.getLast?_map, Option.mem_map] at ha
    rw [toWord_inv, Word.inv_toList, List.getLast?_reverse, List.head?_map, Option.mem_map] at hb
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    exact (hne b' hb' a' ha').symm

/-- Inversion preserves `IsWeaklyCyclicallyReduced`. -/
theorem IsWeaklyCyclicallyReduced.inv {w : CoprodI H} (h : IsWeaklyCyclicallyReduced w) :
    IsWeaklyCyclicallyReduced w⁻¹ := by
  rcases h with hle | hsr
  · exact Or.inl (by simpa using hle)
  · exact Or.inr (isSemiReduced_inv_iff.mpr hsr)

/-- Every element of `Monoid.CoprodI H` is conjugate to a cyclically reduced element of length
at most `wordLen w`. -/
theorem exists_isCyclicallyReduced_conj (w : CoprodI H) :
    ∃ u : CoprodI H, IsCyclicallyReduced (u * w * u⁻¹) ∧ wordLen (u * w * u⁻¹) ≤ wordLen w := by
  suffices h : ∀ (n : ℕ) (w : CoprodI H), wordLen w = n →
      ∃ u : CoprodI H, IsCyclicallyReduced (u * w * u⁻¹) ∧ wordLen (u * w * u⁻¹) ≤ n from
    h (wordLen w) w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    by_cases hcr : IsCyclicallyReduced w
    · exact ⟨1, by simpa using hcr, by simp [hlen]⟩
    · rw [isCyclicallyReduced_def] at hcr
      push Not at hcr
      rcases hcr with ⟨hgt1, a, ha, b, hb, hij⟩
      have hne_nil : (toWord w).toList ≠ [] := by
        intro hnil; have : wordLen w = 0 := by rw [wordLen_def, hnil]; rfl
        omega
      obtain ⟨a', t, ht⟩ := List.exists_cons_of_ne_nil hne_nil
      have ha' : a' = a := by rw [ht] at ha; simpa using ha
      subst ha'
      have ht_ne : t ≠ [] := by
        intro hnil; subst hnil
        have : wordLen w = 1 := by rw [wordLen_def, ht]; rfl
        omega
      obtain ⟨m, b', hm⟩ := exists_snoc_of_ne_nil ht_ne
      have hb' : b' = b := by
        rw [ht, hm, List.getLast?_cons_of_ne_nil (by simp)] at hb
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hb
        simpa using hb
      subst hb'
      have hch_all : (a' :: (m ++ [b'])).IsChain (fun x y ↦ x.1 ≠ y.1) := by
        rw [← hm, ← ht]; exact (toWord w).chain_ne
      have hne_m : ∀ l ∈ m, l.2 ≠ 1 := fun l hl ↦
        (toWord w).ne_one l (by simp [ht, hm, hl])
      let wm : Word H := ⟨m, hne_m, hch_all.tail.left_of_append⟩
      have hw_eq : w = of a'.2 * wm.prod * of b'.2 := by
        rw [← prod_toWord w]; simp [Word.prod, wm, ht, hm, mul_assoc]
      let w' := (of a'.2 : CoprodI H)⁻¹ * w * of a'.2
      have hw'_eq : w' = wm.prod * (of b'.2 * of a'.2) := by
        dsimp only [w']; rw [hw_eq]; group
      rcases a' with ⟨i, g⟩; rcases b' with ⟨j, h⟩
      dsimp only at hij; subst hij
      have hlen_m : wordLen wm.prod = m.length := by simp [wordLen_def, wm]
      have hlen_w' : wordLen w' < n := by
        have hlen_ba : wordLen ((of h : CoprodI H) * of g) ≤ 1 := by
          rw [← map_mul]; exact wordLen_le_one_iff.mpr (Or.inr ⟨i, h * g, rfl⟩)
        have hlen_eq : n = m.length + 2 := by
          rw [← hlen, wordLen_def, ht, hm]; simp
        have hmul := wordLen_mul_le wm.prod ((of h : CoprodI H) * of g)
        rw [← hw'_eq, hlen_m] at hmul
        omega
      obtain ⟨u₁, hcr₁, hle₁⟩ := ih (wordLen w') hlen_w' w' rfl
      have hconj : (u₁ * (of g : CoprodI H)⁻¹) * w * (u₁ * (of g : CoprodI H)⁻¹)⁻¹ =
          u₁ * w' * u₁⁻¹ := by
        dsimp only [w']; group
      refine ⟨u₁ * (of g : CoprodI H)⁻¹, ?_, ?_⟩
      · rw [hconj]; exact hcr₁
      · rw [hconj]; omega

/-- Conjugating a cyclically reduced element `r` of length `≥ 2` starting with `⟨i, g⟩` by a
non-identity element `c : H i` (`c * g ≠ 1`) yields a weakly cyclically reduced element with
reduced word `[⟨i, c * g⟩] ++ tail ++ [⟨i, c⁻¹⟩]`. -/
theorem toWord_conj_of_same_factor {r : CoprodI H} (hcr : IsCyclicallyReduced r)
    {i : I} {g c : H i} {t : List (Σ j, H j)}
    (hlist : (toWord r).toList = ⟨i, g⟩ :: t) (ht : t ≠ [])
    (hc : c ≠ 1) (hcg : c * g ≠ 1) :
    (toWord (of c * r * (of c)⁻¹)).toList = ⟨i, c * g⟩ :: (t ++ [⟨i, c⁻¹⟩]) ∧
    IsWeaklyCyclicallyReduced (of c * r * (of c)⁻¹) := by
  have hgt1 : 1 < wordLen r := by
    rw [wordLen_def, hlist, List.length_cons]
    have := List.length_pos_of_ne_nil ht; omega
  have hne_hd_last : ∀ b ∈ t.getLast?, i ≠ b.1 := by
    intro b hb
    rcases hcr with hle | hne
    · omega
    · refine hne ⟨i, g⟩ (by simp [hlist]) b ?_
      rw [hlist, List.getLast?_cons_of_ne_nil ht]; exact hb
  have hch_r : (⟨i, g⟩ :: t).IsChain (fun a b ↦ a.1 ≠ b.1) := hlist ▸ (toWord r).chain_ne
  have hne_t : ∀ l ∈ t, l.2 ≠ 1 := fun l hl ↦ (toWord r).ne_one l (by simp [hlist, hl])
  have hch_app : (t ++ [(⟨i, c⁻¹⟩ : Σ j, H j)]).IsChain (fun a b ↦ a.1 ≠ b.1) := by
    refine List.IsChain.append hch_r.tail (List.isChain_singleton _) fun x hx y hy ↦ ?_
    simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
    exact (hne_hd_last x hx).symm
  have hch_full : ((⟨i, c * g⟩ : Σ j, H j) :: (t ++ [⟨i, c⁻¹⟩])).IsChain
      (fun a b ↦ a.1 ≠ b.1) := by
    refine hch_app.cons fun x hx ↦ ?_
    rw [List.head?_append_of_ne_nil _ ht] at hx
    exact (List.isChain_cons.mp hch_r).1 x hx
  let wd : Word H :=
    { toList := ⟨i, c * g⟩ :: (t ++ [⟨i, c⁻¹⟩])
      ne_one := by
        intro l hl
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | hl | rfl
        · exact hcg
        · exact hne_t l hl
        · exact inv_ne_one.mpr hc
      chain_ne := hch_full }
  have hprod : wd.prod = of c * r * (of c)⁻¹ := by
    have hr : r = of g * (t.map fun l ↦ (of l.2 : CoprodI H)).prod := by
      rw [← prod_toWord r]; simp [Word.prod, hlist]
    rw [hr]
    simp only [wd, Word.prod, List.map_cons, List.map_append, List.map_nil,
      List.prod_cons, List.prod_append, List.prod_nil, mul_one, map_mul, map_inv]
    group
  have htoW : toWord (of c * r * (of c)⁻¹) = wd := toWord_eq_iff.mpr hprod
  refine ⟨by rw [htoW], Or.inr ?_⟩
  intro b hb a ha heq
  rw [htoW] at hb ha
  have ha' : a = ⟨i, c * g⟩ := by simpa [wd, eq_comm] using ha
  have hb' : b = ⟨i, c⁻¹⟩ := by
    simp only [wd, List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil t
      (List.cons_ne_nil _ _)), List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.mem_some_iff] at hb
    exact hb.symm
  subst ha'; subst hb'
  have hg1 : g = 1 := of_injective i (by
    have hmul : (of (c⁻¹ * (c * g)) : CoprodI H) = 1 := by
      rw [map_mul]; exact heq
    simpa [← mul_assoc, inv_mul_cancel, one_mul, map_one] using hmul)
  exact (toWord r).ne_one ⟨i, g⟩ (by simp [hlist]) hg1

end CyclicallyReduced

section SymmetrizedAndSmallCanc

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- A relator set `R ⊆ Monoid.CoprodI H` is symmetrized if every element of `R` is weakly
cyclically reduced and `R` is closed under inversion and taking weakly cyclically reduced
conjugates. -/
def IsSymmetrized (R : Set (CoprodI H)) : Prop :=
  (∀ w ∈ R, IsWeaklyCyclicallyReduced w) ∧
  (∀ w ∈ R, ∀ u : CoprodI H, IsWeaklyCyclicallyReduced (u * w * u⁻¹) → u * w * u⁻¹ ∈ R) ∧
  (∀ w ∈ R, w⁻¹ ∈ R)

/-- Definitional unfolding of `Monoid.CoprodI.IsSymmetrized`. -/
theorem isSymmetrized_def (R : Set (CoprodI H)) :
    IsSymmetrized R =
      ((∀ w ∈ R, IsWeaklyCyclicallyReduced w) ∧
       (∀ w ∈ R, ∀ u : CoprodI H, IsWeaklyCyclicallyReduced (u * w * u⁻¹) → u * w * u⁻¹ ∈ R) ∧
       (∀ w ∈ R, w⁻¹ ∈ R)) := rfl

/-- The symmetrized closure of a set `S ⊆ Monoid.CoprodI H`: all weakly cyclically reduced
conjugates of elements of `S` and their inverses. -/
def symmetrizedClosure (S : Set (CoprodI H)) : Set (CoprodI H) :=
  {r | IsWeaklyCyclicallyReduced r ∧
    ∃ w ∈ S, ∃ u : CoprodI H, r = u * w * u⁻¹ ∨ r = u * w⁻¹ * u⁻¹}

/-- Membership characterization of `Monoid.CoprodI.symmetrizedClosure`. -/
@[simp] theorem mem_symmetrizedClosure_iff {S : Set (CoprodI H)} {r : CoprodI H} :
    r ∈ symmetrizedClosure S ↔
      IsWeaklyCyclicallyReduced r ∧
        ∃ w ∈ S, ∃ u : CoprodI H, r = u * w * u⁻¹ ∨ r = u * w⁻¹ * u⁻¹ := Iff.rfl

/-- `symmetrizedClosure S` is always symmetrized. -/
theorem isSymmetrized_symmetrizedClosure (S : Set (CoprodI H)) :
    IsSymmetrized (symmetrizedClosure S) := by
  refine ⟨fun _ hr ↦ hr.1, fun r hr v hv ↦ ?_, fun r hr ↦ ?_⟩
  · rcases hr.2 with ⟨w, hw, u, rfl | rfl⟩
    · refine ⟨hv, w, hw, v * u, Or.inl (by group)⟩
    · refine ⟨hv, w, hw, v * u, Or.inr (by group)⟩
  · rcases hr.2 with ⟨w, hw, u, rfl | rfl⟩
    · refine ⟨hr.1.inv, w, hw, u, Or.inr (by group)⟩
    · refine ⟨hr.1.inv, w, hw, u, Or.inl (by group)⟩

/-- Taking the symmetrized closure preserves `Subgroup.normalClosure`. -/
theorem normalClosure_symmetrizedClosure (S : Set (CoprodI H)) :
    Subgroup.normalClosure (symmetrizedClosure S) = Subgroup.normalClosure S := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro r ⟨_, w, hw, u, rfl | rfl⟩
    · exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure hw) u
    · exact Subgroup.normalClosure_normal.conj_mem _
        (inv_mem (Subgroup.subset_normalClosure hw)) u
  · refine Subgroup.normalClosure_le_normal ?_
    intro w hw
    obtain ⟨u, hcr, _⟩ := exists_isCyclicallyReduced_conj w
    have hmem : u * w * u⁻¹ ∈ symmetrizedClosure S :=
      ⟨hcr.isWeaklyCyclicallyReduced, w, hw, u, Or.inl rfl⟩
    have hconj := Subgroup.normalClosure_normal.conj_mem
      (u * w * u⁻¹) (Subgroup.subset_normalClosure hmem) u⁻¹
    simpa [mul_assoc] using hconj

/-- An element `u : CoprodI H` is a piece with respect to `R` if there exist distinct
`w₁, w₂ ∈ R` admitting semi-reduced factorizations `w₁ = u * v₁` and `w₂ = u * v₂`. -/
def IsPiece (R : Set (CoprodI H)) (u : CoprodI H) : Prop :=
  ∃ w₁ ∈ R, ∃ w₂ ∈ R, w₁ ≠ w₂ ∧
    ∃ v₁ v₂ : CoprodI H, IsSemiReduced u v₁ ∧ w₁ = u * v₁ ∧ IsSemiReduced u v₂ ∧ w₂ = u * v₂

/-- Definitional unfolding of `Monoid.CoprodI.IsPiece`. -/
theorem isPiece_def (R : Set (CoprodI H)) (u : CoprodI H) :
    IsPiece R u =
      (∃ w₁ ∈ R, ∃ w₂ ∈ R, w₁ ≠ w₂ ∧
        ∃ v₁ v₂ : CoprodI H, IsSemiReduced u v₁ ∧ w₁ = u * v₁ ∧
          IsSemiReduced u v₂ ∧ w₂ = u * v₂) := rfl

/-- A relator set `R ⊆ Monoid.CoprodI H` satisfies the metric small-cancellation condition
$C'(1/n)$ if `R` is symmetrized, every relator in `R` has word length strictly greater than `n`,
and every piece `u` appearing in a semi-reduced factorization `w = u * v` of `w ∈ R` satisfies
`n * wordLen u < wordLen w`. -/
def SatisfiesSmallCanc (n : ℕ) (R : Set (CoprodI H)) : Prop :=
  IsSymmetrized R ∧
  (∀ w ∈ R, n < wordLen w) ∧
  (∀ w ∈ R, ∀ u v : CoprodI H, IsSemiReduced u v → w = u * v → IsPiece R u →
    n * wordLen u < wordLen w)

/-- Definitional unfolding of `Monoid.CoprodI.SatisfiesSmallCanc`. -/
theorem satisfiesSmallCanc_def (n : ℕ) (R : Set (CoprodI H)) :
    SatisfiesSmallCanc n R =
      (IsSymmetrized R ∧
       (∀ w ∈ R, n < wordLen w) ∧
       (∀ w ∈ R, ∀ u v : CoprodI H, IsSemiReduced u v → w = u * v → IsPiece R u →
         n * wordLen u < wordLen w)) := rfl

/-- The empty relator set vacuously satisfies `SatisfiesSmallCanc n ∅` for every `n`. -/
@[simp] theorem satisfiesSmallCanc_empty (n : ℕ) :
    SatisfiesSmallCanc n (∅ : Set (CoprodI H)) :=
  ⟨⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩,
   fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- Monotonicity of `SatisfiesSmallCanc`: `m ≤ n` and `C'(1/n)` imply `C'(1/m)`. -/
theorem SatisfiesSmallCanc.mono {m n : ℕ} {R : Set (CoprodI H)} (hmn : m ≤ n)
    (hR : SatisfiesSmallCanc n R) : SatisfiesSmallCanc m R :=
  ⟨hR.1, fun w hw ↦ lt_of_le_of_lt hmn (hR.2.1 w hw),
   fun w hw u v hsr heq hp ↦
     lt_of_le_of_lt (Nat.mul_le_mul_right (wordLen u) hmn) (hR.2.2 w hw u v hsr heq hp)⟩

end SymmetrizedAndSmallCanc

section Witnesses

/-- Positive witness: `SatisfiesSmallCanc 6 ∅` holds on the nontrivial free product
`Monoid.CoprodI (fun _ : Bool ↦ Multiplicative ℤ)` (isomorphic to the free group $F_2$). -/
theorem exists_satisfiesSmallCanc_bool_int :
    ∃ R : Set (CoprodI (fun _ : Bool ↦ Multiplicative ℤ)), SatisfiesSmallCanc 6 R :=
  ⟨∅, satisfiesSmallCanc_empty 6⟩

/-- Negative witness: on `Monoid.CoprodI (fun _ : Bool ↦ Multiplicative ℤ)`, the symmetrized
closure of a length-`2` cyclically reduced element fails `SatisfiesSmallCanc 6`. -/
theorem exists_not_satisfiesSmallCanc_bool_int :
    ∃ R : Set (CoprodI (fun _ : Bool ↦ Multiplicative ℤ)),
      IsSymmetrized R ∧ ¬ SatisfiesSmallCanc 6 R := by
  let a : CoprodI (fun _ : Bool ↦ Multiplicative ℤ) :=
    of (i := true) (Multiplicative.ofAdd (1 : ℤ))
  let b : CoprodI (fun _ : Bool ↦ Multiplicative ℤ) :=
    of (i := false) (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨symmetrizedClosure {a * b}, isSymmetrized_symmetrizedClosure _, fun hsc ↦ ?_⟩
  have ha1 : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ 1 := by decide
  have hb1 : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ 1 := by decide
  let wd : Word (fun _ : Bool ↦ Multiplicative ℤ) :=
    { toList := [⟨true, Multiplicative.ofAdd 1⟩, ⟨false, Multiplicative.ofAdd 1⟩]
      ne_one := by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ha1
        · exact hb1
      chain_ne := List.isChain_pair.mpr (by decide) }
  have hprod : wd.prod = a * b := by simp [wd, Word.prod, a, b]
  have htoW : toWord (a * b) = wd := toWord_eq_iff.mpr hprod
  have hcr : IsCyclicallyReduced (a * b) := by
    right; intro x hx y hy
    rw [htoW] at hx hy
    have hx' : x = ⟨true, Multiplicative.ofAdd 1⟩ := by simpa [wd, eq_comm] using hx
    have hy' : y = ⟨false, Multiplicative.ofAdd 1⟩ := by simpa [wd, eq_comm] using hy
    subst hx'; subst hy'; decide
  have hmem : a * b ∈ symmetrizedClosure {a * b} :=
    ⟨hcr.isWeaklyCyclicallyReduced, a * b, Set.mem_singleton _, 1, Or.inl (by simp)⟩
  have hgt := hsc.2.1 (a * b) hmem
  have hlen : wordLen (a * b) = 2 := by rw [wordLen_def, htoW]; rfl
  omega

end Witnesses

end Monoid.CoprodI
