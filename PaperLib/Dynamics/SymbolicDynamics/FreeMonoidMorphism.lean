module

public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
public import Mathlib.Algebra.FreeMonoid.Basic

import Mathlib.Data.Fintype.Pi

/-!
# Free-Monoid Morphisms, Image Subshifts, Bi-Infinite Substitutions, and Word Chopping

Foundational symbolic-dynamics theory of non-erasing and letter-to-letter morphisms on
`FreeMonoid`: extremal generator image lengths (`morphMaxLen`, `morphMinLen`), finite-word
evaluation (`evalWord`), image subshifts (`imageSubshift`), bi-infinite substitution actions
(`cutPos`, `cutIndex`, `evalBiInfinite`, `evalBiInfiniteOneBased`), bilateral word chopping
(`chop`), and repetition bounds (`IsRepetitionBound`).

## Main declarations

* `SymbolicDynamics.FullShift.IsNonErasing`, `SymbolicDynamics.FullShift.IsLetterToLetter`,
  `SymbolicDynamics.FullShift.morphMaxLen`, `SymbolicDynamics.FullShift.morphMinLen`: non-erasing
  and letter-to-letter free-monoid morphisms with min/max word-length bounds.
* `SymbolicDynamics.FullShift.evalWord`, `SymbolicDynamics.FullShift.imageSubshift`,
  `SymbolicDynamics.FullShift.biLanguage_imageSubshift`,
  `SymbolicDynamics.FullShift.biLanguage_imageSubshift_of_isLetterToLetter`: finite-word evaluation
  and factor languages of image subshifts.
* `SymbolicDynamics.FullShift.cutPos`, `SymbolicDynamics.FullShift.cutIndex`,
  `SymbolicDynamics.FullShift.evalBiInfinite`, `SymbolicDynamics.FullShift.evalBiInfiniteOneBased`,
  `SymbolicDynamics.FullShift.mem_imageSubshift_iff`: bi-infinite substitution action and
  centered image subshift characterization.
* `SymbolicDynamics.FullShift.chop`, `SymbolicDynamics.FullShift.IsRepetitionBound`: bilateral word
  chopping and repetition bounds.
-/

@[expose] public section

open Filter Set Function TopologicalSpace
open scoped Topology

namespace SymbolicDynamics.FullShift

/-! ### 1. Non-Erasing and Letter-to-Letter Morphisms on `FreeMonoid` -/

section Morphisms

variable {A B C : Type*}

/-- A monoid homomorphism `σ : FreeMonoid A →* FreeMonoid B` is **non-erasing** if every generator
maps to a non-identity word. -/
def IsNonErasing (σ : FreeMonoid A →* FreeMonoid B) : Prop :=
  ∀ a : A, σ (FreeMonoid.of a) ≠ 1

/-- Definitional expansion of `IsNonErasing`. -/
theorem isNonErasing_def (σ : FreeMonoid A →* FreeMonoid B) :
    IsNonErasing σ = ∀ a : A, σ (FreeMonoid.of a) ≠ 1 := rfl

/-- Characterization of `IsNonErasing σ`. -/
@[simp, grind =]
theorem isNonErasing_iff {σ : FreeMonoid A →* FreeMonoid B} :
    IsNonErasing σ ↔ ∀ a : A, σ (FreeMonoid.of a) ≠ 1 := Iff.rfl

/-- For a non-erasing morphism, each generator image has a nonempty list representation. -/
theorem IsNonErasing.toList_ne_nil {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    (a : A) : (σ (FreeMonoid.of a)).toList ≠ [] := fun h ↦
  hσ a (FreeMonoid.ext_iff.mpr (by simpa only [FreeMonoid.toList_one] using h))

/-- For a non-erasing morphism, each generator image has strictly positive list length. -/
theorem IsNonErasing.length_pos {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    (a : A) : 0 < (σ (FreeMonoid.of a)).toList.length :=
  List.length_pos_of_ne_nil (hσ.toList_ne_nil a)

/-- Non-erasing morphisms map non-identity words to non-identity words. -/
theorem IsNonErasing.map_ne_one {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    {w : FreeMonoid A} (hw : w ≠ 1) : σ w ≠ 1 := by
  induction w using FreeMonoid.mulCasesOn with
  | one => exact (hw rfl).elim
  | of_mul a ws =>
    intro heq
    have hlen := congrArg (fun u : FreeMonoid B ↦ u.toList.length) heq
    simp only [map_mul, FreeMonoid.toList_mul, List.length_append,
      FreeMonoid.toList_one, List.length_nil] at hlen
    have hpos := hσ.length_pos a
    omega

/-- For a non-erasing morphism, any non-identity word maps to a nonempty list. -/
theorem IsNonErasing.toList_ne_nil_of_ne_one {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsNonErasing σ) {w : FreeMonoid A} (hw : w ≠ 1) : (σ w).toList ≠ [] := fun h ↦
  hσ.map_ne_one hw (FreeMonoid.ext_iff.mpr (by simpa only [FreeMonoid.toList_one] using h))

/-- A non-erasing morphism does not decrease word length. -/
theorem IsNonErasing.length_le {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    (w : FreeMonoid A) : w.toList.length ≤ (σ w).toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a ws ih =>
    simp only [map_mul, FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
      List.length_singleton]
    have hpos := hσ.length_pos a
    omega

/-- The identity morphism on `FreeMonoid A` is non-erasing. -/
theorem IsNonErasing.id : IsNonErasing (MonoidHom.id (FreeMonoid A)) := fun a ↦ by
  simp

/-- Composition of non-erasing morphisms is non-erasing. -/
theorem IsNonErasing.comp {τ : FreeMonoid B →* FreeMonoid C} {σ : FreeMonoid A →* FreeMonoid B}
    (hτ : IsNonErasing τ) (hσ : IsNonErasing σ) : IsNonErasing (τ.comp σ) := fun a ↦
  hτ.map_ne_one (hσ a)

/-- A monoid homomorphism `σ : FreeMonoid A →* FreeMonoid B` is **letter-to-letter** (or
**1-uniform**) if every generator maps to a word of length `1`. -/
def IsLetterToLetter (σ : FreeMonoid A →* FreeMonoid B) : Prop :=
  ∀ a : A, (σ (FreeMonoid.of a)).toList.length = 1

/-- Definitional expansion of `IsLetterToLetter`. -/
theorem isLetterToLetter_def (σ : FreeMonoid A →* FreeMonoid B) :
    IsLetterToLetter σ = ∀ a : A, (σ (FreeMonoid.of a)).toList.length = 1 := rfl

/-- Characterization of `IsLetterToLetter σ`. -/
@[simp, grind =]
theorem isLetterToLetter_iff {σ : FreeMonoid A →* FreeMonoid B} :
    IsLetterToLetter σ ↔ ∀ a : A, (σ (FreeMonoid.of a)).toList.length = 1 := Iff.rfl

/-- Every letter-to-letter morphism is non-erasing. -/
theorem IsLetterToLetter.isNonErasing {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsLetterToLetter σ) : IsNonErasing σ := fun a h ↦ by
  have hlen := hσ a
  rw [h, FreeMonoid.toList_one, List.length_nil] at hlen
  omega

/-- Letter-to-letter morphisms preserve word length. -/
theorem IsLetterToLetter.length_toList_eq {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsLetterToLetter σ) (w : FreeMonoid A) :
    (σ w).toList.length = w.toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a ws ih =>
    simp only [map_mul, FreeMonoid.toList_mul, List.length_append, hσ a, ih,
      FreeMonoid.toList_of, List.length_singleton]

/-- The identity morphism on `FreeMonoid A` is letter-to-letter. -/
theorem IsLetterToLetter.id : IsLetterToLetter (MonoidHom.id (FreeMonoid A)) := fun a ↦ by
  simp

/-- Composition of letter-to-letter morphisms is letter-to-letter. -/
theorem IsLetterToLetter.comp {τ : FreeMonoid B →* FreeMonoid C}
    {σ : FreeMonoid A →* FreeMonoid B} (hτ : IsLetterToLetter τ) (hσ : IsLetterToLetter σ) :
    IsLetterToLetter (τ.comp σ) := fun a ↦ by
  simp only [MonoidHom.comp_apply, hτ.length_toList_eq, hσ a]

/-- Every letter-to-letter morphism equals `FreeMonoid.map f` for its induced letter map `f`. -/
theorem IsLetterToLetter.exists_map {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsLetterToLetter σ) : ∃ f : A → B, σ = FreeMonoid.map f := by
  refine ⟨fun a ↦ ((σ (FreeMonoid.of a)).toList)[0]'(by rw [hσ a]; omega), ?_⟩
  refine FreeMonoid.hom_eq fun a ↦ FreeMonoid.ext_iff.mpr ?_
  simp only [FreeMonoid.map_of, FreeMonoid.toList_of]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (hσ a)
  simp [hb]

/-- Maximal length `‖σ‖` of generator images for `σ : FreeMonoid A →* FreeMonoid B`. -/
def morphMaxLen [Fintype A] [Nonempty A] (σ : FreeMonoid A →* FreeMonoid B) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : A ↦ (σ (FreeMonoid.of a)).toList.length

/-- Minimal length `⟨σ⟩` of generator images for `σ : FreeMonoid A →* FreeMonoid B`. -/
def morphMinLen [Fintype A] [Nonempty A] (σ : FreeMonoid A →* FreeMonoid B) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun a : A ↦ (σ (FreeMonoid.of a)).toList.length

/-- Definitional expansion of `morphMaxLen`. -/
theorem morphMaxLen_def [Fintype A] [Nonempty A] (σ : FreeMonoid A →* FreeMonoid B) :
    morphMaxLen σ =
      Finset.univ.sup' Finset.univ_nonempty fun a : A ↦ (σ (FreeMonoid.of a)).toList.length :=
  rfl

/-- Definitional expansion of `morphMinLen`. -/
theorem morphMinLen_def [Fintype A] [Nonempty A] (σ : FreeMonoid A →* FreeMonoid B) :
    morphMinLen σ =
      Finset.univ.inf' Finset.univ_nonempty fun a : A ↦ (σ (FreeMonoid.of a)).toList.length :=
  rfl

/-- Every generator image has length at most `morphMaxLen σ`. -/
theorem le_morphMaxLen [Fintype A] [Nonempty A] (σ : FreeMonoid A →* FreeMonoid B) (a : A) :
    (σ (FreeMonoid.of a)).toList.length ≤ morphMaxLen σ :=
  Finset.le_sup' (fun x : A ↦ (σ (FreeMonoid.of x)).toList.length) (Finset.mem_univ a)

/-- `morphMinLen σ` is at most every generator image length. -/
theorem morphMinLen_le [Fintype A] [Nonempty A] (σ : FreeMonoid A →* FreeMonoid B) (a : A) :
    morphMinLen σ ≤ (σ (FreeMonoid.of a)).toList.length :=
  Finset.inf'_le (fun x : A ↦ (σ (FreeMonoid.of x)).toList.length) (Finset.mem_univ a)

/-- For a non-erasing morphism over a finite nonempty alphabet, `1 ≤ morphMinLen σ`. -/
theorem one_le_morphMinLen [Fintype A] [Nonempty A] {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsNonErasing σ) : 1 ≤ morphMinLen σ :=
  Finset.le_inf' Finset.univ_nonempty
    (fun x : A ↦ (σ (FreeMonoid.of x)).toList.length) fun a _ ↦ hσ.length_pos a

/-- Always `morphMinLen σ ≤ morphMaxLen σ`. -/
theorem morphMinLen_le_morphMaxLen [Fintype A] [Nonempty A]
    (σ : FreeMonoid A →* FreeMonoid B) : morphMinLen σ ≤ morphMaxLen σ :=
  ‹Nonempty A›.elim fun a ↦ (morphMinLen_le σ a).trans (le_morphMaxLen σ a)

/-- Lower length bound `morphMinLen σ * w.toList.length ≤ (σ w).toList.length`. -/
theorem morphMinLen_mul_le [Fintype A] [Nonempty A] (σ : FreeMonoid A →* FreeMonoid B)
    (w : FreeMonoid A) : morphMinLen σ * w.toList.length ≤ (σ w).toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a ws ih =>
    simp only [map_mul, FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
      List.length_singleton, Nat.mul_add, Nat.mul_one]
    have ha := morphMinLen_le σ a
    omega

/-- Upper length bound `(σ w).toList.length ≤ morphMaxLen σ * w.toList.length`. -/
theorem length_toList_le_morphMaxLen_mul [Fintype A] [Nonempty A]
    (σ : FreeMonoid A →* FreeMonoid B) (w : FreeMonoid A) :
    (σ w).toList.length ≤ morphMaxLen σ * w.toList.length := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a ws ih =>
    simp only [map_mul, FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
      List.length_singleton, Nat.mul_add, Nat.mul_one]
    have ha := le_morphMaxLen σ a
    omega

end Morphisms

/-! ### 2. Word Evaluation, Image Subshift, and Bi-Infinite Substitution Action -/

section WordAndSubshiftAction

variable {A B C : Type*}

/-- Evaluation of a free-monoid morphism `σ` on finite words `w : List A`. -/
def evalWord (σ : FreeMonoid A →* FreeMonoid B) (w : List A) : List B :=
  (σ (FreeMonoid.ofList w)).toList

/-- Definitional expansion of `evalWord`. -/
theorem evalWord_def (σ : FreeMonoid A →* FreeMonoid B) (w : List A) :
    evalWord σ w = (σ (FreeMonoid.ofList w)).toList := rfl

@[simp, grind =]
theorem evalWord_nil (σ : FreeMonoid A →* FreeMonoid B) : evalWord σ [] = [] := by
  simp [evalWord]

@[simp, grind =]
theorem evalWord_singleton (σ : FreeMonoid A →* FreeMonoid B) (a : A) :
    evalWord σ [a] = (σ (FreeMonoid.of a)).toList := rfl

@[simp, grind =]
theorem evalWord_append (σ : FreeMonoid A →* FreeMonoid B) (u v : List A) :
    evalWord σ (u ++ v) = evalWord σ u ++ evalWord σ v := by
  simp [evalWord]

theorem evalWord_cons (σ : FreeMonoid A →* FreeMonoid B) (a : A) (w : List A) :
    evalWord σ (a :: w) = evalWord σ [a] ++ evalWord σ w := by
  simp [evalWord]

@[simp]
theorem evalWord_id (w : List A) : evalWord (MonoidHom.id (FreeMonoid A)) w = w := rfl

theorem evalWord_comp (τ : FreeMonoid B →* FreeMonoid C) (σ : FreeMonoid A →* FreeMonoid B)
    (w : List A) : evalWord (τ.comp σ) w = evalWord τ (evalWord σ w) := by
  simp [evalWord]

@[simp, grind =]
theorem evalWord_map (f : A → B) (w : List A) :
    evalWord (FreeMonoid.map f) w = w.map f := by
  simp [evalWord]

theorem IsNonErasing.length_le_evalWord {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsNonErasing σ) (w : List A) : w.length ≤ (evalWord σ w).length := by
  simpa only [evalWord, FreeMonoid.toList_ofList] using hσ.length_le (FreeMonoid.ofList w)

theorem IsNonErasing.evalWord_ne_nil {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsNonErasing σ) {w : List A} (hw : w ≠ []) : evalWord σ w ≠ [] := by
  have := hσ.length_le_evalWord w
  have := List.length_pos_of_ne_nil hw
  exact List.ne_nil_of_length_pos (by omega)

theorem IsLetterToLetter.length_evalWord {σ : FreeMonoid A →* FreeMonoid B}
    (hσ : IsLetterToLetter σ) (w : List A) : (evalWord σ w).length = w.length := by
  simpa only [evalWord, FreeMonoid.toList_ofList] using
    hσ.length_toList_eq (FreeMonoid.ofList w)

theorem morphMinLen_mul_le_length_evalWord [Fintype A] [Nonempty A]
    (σ : FreeMonoid A →* FreeMonoid B) (w : List A) :
    morphMinLen σ * w.length ≤ (evalWord σ w).length := by
  simpa only [evalWord, FreeMonoid.toList_ofList] using morphMinLen_mul_le σ (FreeMonoid.ofList w)

theorem length_evalWord_le_morphMaxLen_mul [Fintype A] [Nonempty A]
    (σ : FreeMonoid A →* FreeMonoid B) (w : List A) :
    (evalWord σ w).length ≤ morphMaxLen σ * w.length := by
  simpa only [evalWord, FreeMonoid.toList_ofList] using
    length_toList_le_morphMaxLen_mul σ (FreeMonoid.ofList w)

/-- The image subshift `σ(X)` generated by all factors of `evalWord σ w` for `w ∈ X.biLanguage`.
-/
def imageSubshift [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    (σ : FreeMonoid A →* FreeMonoid B) (X : Subshift A ℤ) : Subshift B ℤ :=
  Subshift.ofBiFactors {u : List B | ∃ w ∈ X.biLanguage, u <:+: evalWord σ w}

/-- Definitional expansion of `imageSubshift`. -/
theorem imageSubshift_def [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    (σ : FreeMonoid A →* FreeMonoid B) (X : Subshift A ℤ) :
    imageSubshift σ X =
      Subshift.ofBiFactors {u : List B | ∃ w ∈ X.biLanguage, u <:+: evalWord σ w} :=
  rfl

/-- Cumulative cut positions of `evalWord σ [x i]` along `i : ℤ`, anchored at `cutPos ... 0 = 0`.
-/
def cutPos (σ : FreeMonoid A →* FreeMonoid B) (_ : IsNonErasing σ) (x : ℤ → A) (i : ℤ) : ℤ :=
  match i with
  | Int.ofNat n => ∑ k ∈ Finset.range n, ((evalWord σ [x (k : ℤ)]).length : ℤ)
  | Int.negSucc n => - ∑ k ∈ Finset.range (n + 1),
      ((evalWord σ [x (-((k + 1 : ℕ) : ℤ))]).length : ℤ)

@[simp]
theorem cutPos_zero (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ) (x : ℤ → A) :
    cutPos σ hσ x 0 = 0 :=
  Finset.sum_range_zero _

theorem cutPos_add_one_sub (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (i : ℤ) :
    cutPos σ hσ x (i + 1) - cutPos σ hσ x i = ((evalWord σ [x i]).length : ℤ) := by
  cases i with
  | ofNat n =>
    change (∑ k ∈ Finset.range (n + 1), ((evalWord σ [x (k : ℤ)]).length : ℤ)) -
      (∑ k ∈ Finset.range n, ((evalWord σ [x (k : ℤ)]).length : ℤ)) = _
    rw [Finset.sum_range_succ]
    change _ = ((evalWord σ [x (n : ℤ)]).length : ℤ)
    omega
  | negSucc n =>
    cases n with
    | zero =>
      change (0 : ℤ) - (- ∑ k ∈ Finset.range 1,
        ((evalWord σ [x (-((k + 1 : ℕ) : ℤ))]).length : ℤ)) = _
      rw [Finset.sum_range_one]
      have hidx : -((0 + 1 : ℕ) : ℤ) = Int.negSucc 0 := rfl
      rw [hidx]
      omega
    | succ m =>
      have hsub : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [hsub]
      change (- ∑ k ∈ Finset.range (m + 1),
          ((evalWord σ [x (-((k + 1 : ℕ) : ℤ))]).length : ℤ)) -
        (- ∑ k ∈ Finset.range (m + 2),
          ((evalWord σ [x (-((k + 1 : ℕ) : ℤ))]).length : ℤ)) = _
      have hsum : (∑ k ∈ Finset.range (m + 2),
          ((evalWord σ [x (-((k + 1 : ℕ) : ℤ))]).length : ℤ)) =
        (∑ k ∈ Finset.range (m + 1),
          ((evalWord σ [x (-((k + 1 : ℕ) : ℤ))]).length : ℤ)) +
        ((evalWord σ [x (-(((m + 1) + 1 : ℕ) : ℤ))]).length : ℤ) :=
        Finset.sum_range_succ _ (m + 1)
      rw [hsum]
      have hidx : -(((m + 1) + 1 : ℕ) : ℤ) = Int.negSucc (m + 1) := rfl
      rw [hidx]
      omega

theorem cutPos_add_one (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (i : ℤ) :
    cutPos σ hσ x (i + 1) = cutPos σ hσ x i + ((evalWord σ [x i]).length : ℤ) := by
  linarith [cutPos_add_one_sub σ hσ x i]

theorem cutPos_strictMono (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) : StrictMono (cutPos σ hσ x) := by
  have hstep : ∀ i : ℤ, cutPos σ hσ x i < cutPos σ hσ x (i + 1) := fun i ↦ by
    have hpos : (0 : ℤ) < ((evalWord σ [x i]).length : ℤ) :=
      Int.natCast_pos.mpr (hσ.length_pos (x i))
    linarith [cutPos_add_one_sub σ hσ x i]
  intro a b hab
  have hdiff : 0 < b - a := sub_pos.mpr hab
  lift b - a to ℕ using hdiff.le with d hd
  have hba : b = a + (d : ℤ) := by omega
  rw [hba]
  have hd_pos : 0 < d := by omega
  clear hab hdiff hd hba
  induction d with
  | zero => exact absurd hd_pos (Nat.lt_irrefl 0)
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · rw [Nat.cast_one]
      exact hstep a
    · have h1 := ih hd'
      have h2 := hstep (a + (d : ℤ))
      rw [show a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 by omega]
      exact h1.trans h2

theorem self_le_cutPos_of_nonneg (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) {i : ℤ} (hi : 0 ≤ i) : i ≤ cutPos σ hσ x i := by
  lift i to ℕ using hi with n
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < (evalWord σ [x (n : ℤ)]).length := hσ.length_pos (x (n : ℤ))
    have hadd := cutPos_add_one σ hσ x (n : ℤ)
    push_cast at *
    omega

theorem cutPos_le_self_of_nonpos (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) {i : ℤ} (hi : i ≤ 0) : cutPos σ hσ x i ≤ i := by
  cases i with
  | ofNat n =>
    change (n : ℤ) ≤ 0 at hi
    change cutPos σ hσ x (n : ℤ) ≤ (n : ℤ)
    have : n = 0 := by omega
    subst this
    simp
  | negSucc n =>
    induction n with
    | zero =>
      have hpos : 0 < (evalWord σ [x (Int.negSucc 0)]).length := hσ.length_pos _
      have hadd := cutPos_add_one_sub σ hσ x (Int.negSucc 0)
      have h0 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h0, cutPos_zero] at hadd
      omega
    | succ n ih =>
      have hpos : 0 < (evalWord σ [x (Int.negSucc (n + 1))]).length := hσ.length_pos _
      have hadd := cutPos_add_one_sub σ hσ x (Int.negSucc (n + 1))
      have h1 : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
      rw [h1] at hadd
      have hih := ih (by omega)
      omega

theorem cutPos_add_nat_sub (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (i : ℤ) (n : ℕ) :
    cutPos σ hσ x (i + (n : ℤ)) - cutPos σ hσ x i =
      ((evalWord σ (InfiniteWord.biSlice x i n)).length : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show InfiniteWord.biSlice x i (n + 1) = InfiniteWord.biSlice x i n ++ [x (i + (n : ℤ))]
      from by simpa only [InfiniteWord.biSlice_one] using InfiniteWord.biSlice_add x i n 1,
      evalWord_append, List.length_append, Nat.cast_add]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    linarith [cutPos_add_one_sub σ hσ x (i + (n : ℤ))]

theorem cutPos_shift (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (k i : ℤ) :
    cutPos σ hσ (shift k x) i = cutPos σ hσ x (i + k) - cutPos σ hσ x k := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h1 := cutPos_add_one_sub σ hσ (shift k x) (i : ℤ)
    have h2 := cutPos_add_one_sub σ hσ x ((i : ℤ) + k)
    simp only [shift_apply] at h1
    rw [show k + (i : ℤ) = (i : ℤ) + k by omega] at h1
    rw [show (i : ℤ) + 1 + k = ((i : ℤ) + k) + 1 by omega]
    linarith
  | pred i ih =>
    have h1 := cutPos_add_one_sub σ hσ (shift k x) (-(i : ℤ) - 1)
    have h2 := cutPos_add_one_sub σ hσ x (-(i : ℤ) - 1 + k)
    simp only [shift_apply] at h1
    rw [show k + (-(i : ℤ) - 1) = -(i : ℤ) - 1 + k by omega,
      show -(i : ℤ) - 1 + 1 = -(i : ℤ) by omega] at h1
    rw [show -(i : ℤ) - 1 + k + 1 = -(i : ℤ) + k by omega] at h2
    linarith

/-- Unique `i : ℤ` such that `cutPos σ hσ x i ≤ j < cutPos σ hσ x (i + 1)`. -/
def cutIndex (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (j : ℤ) : ℤ :=
  let M : ℤ := (j.natAbs : ℤ) + 1
  let S : Finset ℤ := (Finset.Icc (-M) M).filter fun i ↦ cutPos σ hσ x i ≤ j
  S.max' ⟨-M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
    (cutPos_le_self_of_nonpos σ hσ x (by omega)).trans (by omega)⟩⟩

theorem cutIndex_spec (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (j : ℤ) :
    cutPos σ hσ x (cutIndex σ hσ x j) ≤ j ∧
      j < cutPos σ hσ x (cutIndex σ hσ x j + 1) := by
  let M : ℤ := (j.natAbs : ℤ) + 1
  let S : Finset ℤ := (Finset.Icc (-M) M).filter fun i ↦ cutPos σ hσ x i ≤ j
  have hne : S.Nonempty := ⟨-M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
    (cutPos_le_self_of_nonpos σ hσ x (by omega)).trans (by omega)⟩⟩
  change cutPos σ hσ x (S.max' hne) ≤ j ∧ j < cutPos σ hσ x (S.max' hne + 1)
  have hmem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  refine ⟨hmem.2, ?_⟩
  by_contra! hle
  have hM_lt : M ≤ cutPos σ hσ x M := self_le_cutPos_of_nonneg σ hσ x (by omega)
  have hj_lt_M : j < M := by omega
  have hmax_lt_M : S.max' hne < M := by
    by_contra! hge
    have hpos : M ≤ cutPos σ hσ x (S.max' hne) :=
      hM_lt.trans ((cutPos_strictMono σ hσ x).monotone hge)
    omega
  have hsucc_mem : S.max' hne + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hmem.1).1; omega, by omega⟩, hle⟩
  have := Finset.le_max' S (S.max' hne + 1) hsucc_mem
  omega

theorem eq_cutIndex_of_bounds (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) {i j : ℤ} (h1 : cutPos σ hσ x i ≤ j) (h2 : j < cutPos σ hσ x (i + 1)) :
    i = cutIndex σ hσ x j := by
  obtain ⟨hc1, hc2⟩ := cutIndex_spec σ hσ x j
  have hmono := cutPos_strictMono σ hσ x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono.monotone (show i + 1 ≤ cutIndex σ hσ x j by omega)
    omega
  · have := hmono.monotone (show cutIndex σ hσ x j + 1 ≤ i by omega)
    omega

/-- Bi-infinite substitution action `evalBiInfinite σ hσ x : ℤ → B`, placing `evalWord σ [x i]`
on the integer interval `[cutPos σ hσ x i, cutPos σ hσ x (i + 1))`. -/
def evalBiInfinite (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (j : ℤ) : B :=
  (evalWord σ [x (cutIndex σ hσ x j)])[(j - cutPos σ hσ x (cutIndex σ hσ x j)).toNat]'(by
    obtain ⟨h1, h2⟩ := cutIndex_spec σ hσ x j
    have hdiff := cutPos_add_one_sub σ hσ x (cutIndex σ hσ x j)
    omega)

/-- Pointwise evaluation of `evalBiInfinite` in terms of `cutIndex` and `cutPos`. -/
theorem evalBiInfinite_apply (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (j : ℤ) :
    evalBiInfinite σ hσ x j =
      (evalWord σ [x (cutIndex σ hσ x j)])[(j - cutPos σ hσ x (cutIndex σ hσ x j)).toNat]'(by
        obtain ⟨h1, h2⟩ := cutIndex_spec σ hσ x j
        have hdiff := cutPos_add_one_sub σ hσ x (cutIndex σ hσ x j)
        omega) := rfl

theorem evalBiInfinite_cutPos_add (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (i : ℤ) {k : ℕ} (hk : k < (evalWord σ [x i]).length) :
    evalBiInfinite σ hσ x (cutPos σ hσ x i + (k : ℤ)) = (evalWord σ [x i])[k] := by
  have h1 : cutPos σ hσ x i ≤ cutPos σ hσ x i + (k : ℤ) := by omega
  have h2 : cutPos σ hσ x i + (k : ℤ) < cutPos σ hσ x (i + 1) := by
    have := cutPos_add_one σ hσ x i
    omega
  have hi : i = cutIndex σ hσ x (cutPos σ hσ x i + (k : ℤ)) :=
    eq_cutIndex_of_bounds σ hσ x h1 h2
  dsimp only [evalBiInfinite]
  simp_rw [← hi]
  congr 1
  omega

theorem biSlice_evalBiInfinite_cutPos_singleton (σ : FreeMonoid A →* FreeMonoid B)
    (hσ : IsNonErasing σ) (x : ℤ → A) (i : ℤ) :
    InfiniteWord.biSlice (evalBiInfinite σ hσ x) (cutPos σ hσ x i)
      (evalWord σ [x i]).length = evalWord σ [x i] :=
  List.ext_getElem (InfiniteWord.length_biSlice _ _ _) fun k hk _ ↦ by
    rw [InfiniteWord.length_biSlice] at hk
    rw [InfiniteWord.getElem_biSlice, evalBiInfinite_cutPos_add σ hσ x i hk]

theorem biSlice_evalBiInfinite_cutPos (σ : FreeMonoid A →* FreeMonoid B)
    (hσ : IsNonErasing σ) (x : ℤ → A) (i : ℤ) (n : ℕ) :
    InfiniteWord.biSlice (evalBiInfinite σ hσ x) (cutPos σ hσ x i)
      (evalWord σ (InfiniteWord.biSlice x i n)).length =
        evalWord σ (InfiniteWord.biSlice x i n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show InfiniteWord.biSlice x i (n + 1) = InfiniteWord.biSlice x i n ++ [x (i + (n : ℤ))]
      from by simpa only [InfiniteWord.biSlice_one] using InfiniteWord.biSlice_add x i n 1,
      evalWord_append, List.length_append, InfiniteWord.biSlice_add, ih]
    congr 1
    have hpos : cutPos σ hσ x i +
        ((evalWord σ (InfiniteWord.biSlice x i n)).length : ℤ) =
        cutPos σ hσ x (i + (n : ℤ)) := by
      linarith [cutPos_add_nat_sub σ hσ x i n]
    rw [hpos]
    exact biSlice_evalBiInfinite_cutPos_singleton σ hσ x (i + (n : ℤ))

theorem evalBiInfinite_shift (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) (k : ℤ) :
    evalBiInfinite σ hσ (shift k x) =
      shift (cutPos σ hσ x k) (evalBiInfinite σ hσ x) := by
  funext j
  simp only [shift_apply]
  set i := cutIndex σ hσ (shift k x) j
  obtain ⟨h1, h2⟩ := cutIndex_spec σ hσ (shift k x) j
  change cutPos σ hσ (shift k x) i ≤ j at h1
  change j < cutPos σ hσ (shift k x) (i + 1) at h2
  have hcut := cutPos_shift σ hσ x k i
  have hcut1 := cutPos_shift σ hσ x k (i + 1)
  have h1' : cutPos σ hσ x (i + k) ≤ cutPos σ hσ x k + j := by linarith
  have h2' : cutPos σ hσ x k + j < cutPos σ hσ x ((i + k) + 1) := by
    rw [show i + 1 + k = (i + k) + 1 by omega] at hcut1
    linarith
  have hik : i + k = cutIndex σ hσ x (cutPos σ hσ x k + j) :=
    eq_cutIndex_of_bounds σ hσ x h1' h2'
  have hi_def : cutIndex σ hσ (shift k x) j = i := rfl
  dsimp only [evalBiInfinite]
  simp_rw [hi_def, ← hik]
  have hshift_x : shift k x i = x (i + k) := by rw [shift_apply, add_comm]
  have hidx_eq : j - cutPos σ hσ (shift k x) i =
      (cutPos σ hσ x k + j) - cutPos σ hσ x (i + k) := by omega
  simp_rw [hshift_x, hidx_eq]

private lemma cutPos_congr_of_eq_on {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsNonErasing σ)
    {x y : ℤ → A} {m : ℕ} (hxy : ∀ t ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), x t = y t)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(m : ℤ)) ((m : ℤ) + 1)) :
    cutPos σ hσ x k = cutPos σ hσ y k := by
  cases k with
  | ofNat n =>
    change (n : ℤ) ∈ Finset.Icc (-(m : ℤ)) ((m : ℤ) + 1) at hk
    rw [Finset.mem_Icc] at hk
    dsimp only [cutPos]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    have hm : (t : ℤ) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hxy (t : ℤ) hm]
  | negSucc n =>
    change -((n + 1 : ℕ) : ℤ) ∈ Finset.Icc (-(m : ℤ)) ((m : ℤ) + 1) at hk
    rw [Finset.mem_Icc] at hk
    dsimp only [cutPos]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    have hm : -((t + 1 : ℕ) : ℤ) ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hxy (-((t + 1 : ℕ) : ℤ)) hm]

theorem continuous_evalBiInfinite [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ) :
    Continuous (evalBiInfinite σ hσ) := by
  refine continuous_pi fun j ↦ ?_
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_)
  let U : Finset ℤ := Finset.Icc (-(j.natAbs : ℤ)) (j.natAbs : ℤ)
  refine Filter.mem_of_superset ((isOpen_cylinder U x).mem_nhds fun _ _ ↦ rfl) fun y hy ↦ ?_
  have hy_eq : ∀ t ∈ U, y t = x t := fun t ht ↦ hy t ht
  obtain ⟨h1, h2⟩ := cutIndex_spec σ hσ x j
  set i := cutIndex σ hσ x j
  have hi_bounds : i ∈ U := by
    rw [Finset.mem_Icc]
    by_cases hj : 0 ≤ j
    · have hi0 : 0 ≤ i := by
        by_contra! hlt
        have := (cutPos_strictMono σ hσ x).monotone (show i + 1 ≤ 0 by omega)
        rw [cutPos_zero] at this
        omega
      have hil := self_le_cutPos_of_nonneg σ hσ x hi0
      omega
    · have hi0 : i + 1 ≤ 0 := by
        by_contra! hgt
        have := (cutPos_strictMono σ hσ x).monotone (show 0 ≤ i by omega)
        rw [cutPos_zero] at this
        omega
      have hir := cutPos_le_self_of_nonpos σ hσ x hi0
      omega
  have hi_mem : i ∈ Finset.Icc (-(j.natAbs : ℤ)) ((j.natAbs : ℤ) + 1) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi_bounds).1, by
      have := (Finset.mem_Icc.mp hi_bounds).2; omega⟩
  have hi1_mem : i + 1 ∈ Finset.Icc (-(j.natAbs : ℤ)) ((j.natAbs : ℤ) + 1) :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi_bounds).1; omega, by
      have := (Finset.mem_Icc.mp hi_bounds).2; omega⟩
  have hci := cutPos_congr_of_eq_on hσ hy_eq hi_mem
  have hci1 := cutPos_congr_of_eq_on hσ hy_eq hi1_mem
  have hiy : i = cutIndex σ hσ y j := eq_cutIndex_of_bounds σ hσ y (hci ▸ h1) (hci1 ▸ h2)
  have hi_def : cutIndex σ hσ x j = i := rfl
  change evalBiInfinite σ hσ y j = evalBiInfinite σ hσ x j
  dsimp only [evalBiInfinite]
  have hyxi : y i = x i := hy_eq i hi_bounds
  simp_rw [← hiy, hi_def, hyxi, hci]

theorem evalBiInfinite_mem_imageSubshift [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    {X : Subshift A ℤ} {x : ℤ → A} (hx : x ∈ X) :
    evalBiInfinite σ hσ x ∈ imageSubshift σ X := by
  rw [imageSubshift_def, Subshift.mem_ofBiFactors_iff]
  intro i n
  let a : ℤ := min i 0
  let b : ℤ := max (i + (n : ℤ)) 0
  have ha_le : cutPos σ hσ x a ≤ a := cutPos_le_self_of_nonpos σ hσ x (min_le_right i 0)
  have hb_ge : b ≤ cutPos σ hσ x b := self_le_cutPos_of_nonneg σ hσ x (le_max_right _ 0)
  have hab : a ≤ b := (min_le_right i 0).trans (le_max_right _ 0)
  let m : ℕ := (b - a).toNat
  have hbm : a + (m : ℤ) = b := by omega
  have hslice := biSlice_evalBiInfinite_cutPos σ hσ x a m
  let len := (evalWord σ (InfiniteWord.biSlice x a m)).length
  have hlen : cutPos σ hσ x a + (len : ℤ) = cutPos σ hσ x b := by
    have := cutPos_add_nat_sub σ hσ x a m
    rw [hbm] at this
    linarith
  let d : ℕ := (i - cutPos σ hσ x a).toNat
  let r : ℕ := len - (d + n)
  have hd : cutPos σ hσ x a + (d : ℤ) = i := by
    have : cutPos σ hσ x a ≤ i := ha_le.trans (min_le_left i 0)
    omega
  have hdr : d + n ≤ len := by
    have : i + (n : ℤ) ≤ cutPos σ hσ x b := (le_max_left _ 0).trans hb_ge
    omega
  refine ⟨InfiniteWord.biSlice x a m, ⟨x, hx, a, by rw [InfiniteWord.length_biSlice]⟩, ?_⟩
  refine ⟨InfiniteWord.biSlice (evalBiInfinite σ hσ x) (cutPos σ hσ x a) d,
    InfiniteWord.biSlice (evalBiInfinite σ hσ x) (i + (n : ℤ)) r, ?_⟩
  rw [← hslice]
  have hlen_eq : len = d + n + r := by omega
  conv_rhs => rw [show (evalWord σ (InfiniteWord.biSlice x a m)).length = d + n + r from hlen_eq]
  rw [InfiniteWord.biSlice_add, InfiniteWord.biSlice_add, hd, Nat.cast_add, ← add_assoc, hd]

theorem biLanguage_imageSubshift [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ) (X : Subshift A ℤ) :
    (imageSubshift σ X).biLanguage =
      {u : List B | ∃ w ∈ X.biLanguage, u <:+: evalWord σ w} := by
  ext u
  refine ⟨fun ⟨y, hy, i, hi⟩ ↦ ?_, fun ⟨w, hw, ⟨s, t, hst⟩⟩ ↦ ?_⟩
  · rw [imageSubshift_def, Subshift.mem_ofBiFactors_iff] at hy
    exact hi ▸ hy i u.length
  · obtain ⟨x, hx, hwx⟩ := Subshift.mem_biLanguage_iff_zero.mp hw
    refine ⟨evalBiInfinite σ hσ x, evalBiInfinite_mem_imageSubshift σ hσ hx, (s.length : ℤ), ?_⟩
    have hslice := biSlice_evalBiInfinite_cutPos σ hσ x 0 w.length
    rw [hwx, cutPos_zero, ← hst, List.append_assoc] at hslice
    have hdrop := congrArg (List.drop s.length) hslice
    rw [InfiniteWord.biSlice_drop, zero_add, List.drop_append_of_le_length le_rfl,
      List.drop_length, List.nil_append] at hdrop
    have htake := congrArg (List.take u.length) hdrop
    rw [InfiniteWord.biSlice_take,
      Nat.min_eq_left (by simp only [List.length_append]; omega),
      List.take_append_of_le_length le_rfl, List.take_length] at htake
    exact htake

theorem biLanguage_imageSubshift_of_isLetterToLetter [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] {σ : FreeMonoid A →* FreeMonoid B} (hσ : IsLetterToLetter σ)
    (X : Subshift A ℤ) :
    (imageSubshift σ X).biLanguage = evalWord σ '' X.biLanguage := by
  rw [biLanguage_imageSubshift σ hσ.isNonErasing X]
  obtain ⟨f, rfl⟩ := hσ.exists_map
  ext u
  have hev : ∀ w : List A, evalWord (FreeMonoid.map f) w = w.map f := fun w ↦ by
    simp [evalWord]
  simp only [hev, Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨w, ⟨x, hx, i, hwx⟩, ⟨s, t, hst⟩⟩ ↦ ?_,
    fun ⟨w, hw, hu⟩ ↦ ⟨w, hw, hu ▸ List.infix_rfl⟩⟩
  have hlen : s.length + u.length ≤ w.length := by
    have := congrArg List.length hst
    simp only [List.length_map, List.length_append] at this
    omega
  refine ⟨InfiniteWord.biSlice x (i + (s.length : ℤ)) u.length,
    ⟨x, hx, i + (s.length : ℤ), by rw [InfiniteWord.length_biSlice]⟩, ?_⟩
  have hlen_w : w.length = s.length + (u.length + t.length) := by
    have := congrArg List.length hst
    simp only [List.length_map, List.length_append] at this
    omega
  have hslice := congrArg (List.map f)
    (InfiniteWord.biSlice_add x i s.length (u.length + t.length))
  rw [← hlen_w, hwx, ← hst, List.append_assoc, List.map_append] at hslice
  have hs_len : ((InfiniteWord.biSlice x i s.length).map f).length = s.length := by simp
  have hdrop := congrArg (List.drop s.length) hslice
  rw [List.drop_left] at hdrop
  conv_rhs at hdrop => arg 1; rw [← hs_len]
  rw [List.drop_left, InfiniteWord.biSlice_add, List.map_append] at hdrop
  have htake := congrArg (List.take u.length) hdrop
  have hu_len : ((InfiniteWord.biSlice x (i + (s.length : ℤ)) u.length).map f).length =
      u.length := by simp
  rw [List.take_left] at htake
  conv_rhs at htake => arg 1; rw [← hu_len]
  rw [List.take_left] at htake
  exact htake.symm

theorem nonempty_imageSubshift [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ) (X : Subshift A ℤ) :
    (imageSubshift σ X : Set (ℤ → B)).Nonempty ↔ (X : Set (ℤ → A)).Nonempty := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨evalBiInfinite σ hσ x,
    evalBiInfinite_mem_imageSubshift σ hσ hx⟩⟩
  rw [SetLike.mem_coe, imageSubshift_def, Subshift.mem_ofBiFactors_iff] at hy
  obtain ⟨w, ⟨x, hx, _⟩, _⟩ := hy 0 0
  exact ⟨x, hx⟩

theorem imageSubshift_id [TopologicalSpace A] [DiscreteTopology A] (X : Subshift A ℤ) :
    imageSubshift (MonoidHom.id (FreeMonoid A)) X = X := by
  rw [imageSubshift_def]
  have hlang : {u : List A | ∃ w ∈ X.biLanguage, u <:+: evalWord (MonoidHom.id (FreeMonoid A)) w} =
      X.biLanguage := by
    ext u
    refine ⟨fun ⟨w, ⟨x, hx, i, hwx⟩, ⟨s, t, hst⟩⟩ ↦ ?_, fun hu ↦ ⟨u, hu, List.infix_rfl⟩⟩
    rw [evalWord_id] at hst
    have hlen : w.length = s.length + u.length + t.length := by
      have := congrArg List.length hst
      simp only [List.length_append] at this
      omega
    refine ⟨x, hx, i + (s.length : ℤ), ?_⟩
    have hdrop := congrArg (List.drop s.length) (hst.trans hwx.symm)
    rw [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
      InfiniteWord.biSlice_drop] at hdrop
    have htake := congrArg (List.take u.length) hdrop
    rw [List.take_append_of_le_length le_rfl, List.take_length, InfiniteWord.biSlice_take,
      Nat.min_eq_left (by omega)] at htake
    exact htake.symm
  rw [hlang, Subshift.ofBiFactors_biLanguage]

theorem imageSubshift_comp [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace C] [DiscreteTopology C]
    (τ : FreeMonoid B →* FreeMonoid C) (σ : FreeMonoid A →* FreeMonoid B)
    (hσ : IsNonErasing σ) (X : Subshift A ℤ) :
    imageSubshift (τ.comp σ) X = imageSubshift τ (imageSubshift σ X) := by
  rw [imageSubshift_def, imageSubshift_def, biLanguage_imageSubshift σ hσ X]
  congr 1
  ext u
  refine ⟨fun ⟨w, hw, hu⟩ ↦ ⟨evalWord σ w, ⟨w, hw, List.infix_rfl⟩, ?_⟩,
    fun ⟨v, ⟨w, hw, ⟨s, t, hst⟩⟩, hu⟩ ↦ ⟨w, hw, ?_⟩⟩
  · simpa only [evalWord_comp] using hu
  · refine hu.trans ?_
    rw [evalWord_comp, ← hst, evalWord_append, evalWord_append]
    exact ⟨evalWord τ s, evalWord τ t, rfl⟩

theorem mem_imageSubshift_iff [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B]
    (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (X : Subshift A ℤ) (y : ℤ → B) :
    y ∈ imageSubshift σ X ↔
      ∃ x ∈ X, ∃ k : ℕ, k < (evalWord σ [x 0]).length ∧
        y = shift (k : ℤ) (evalBiInfinite σ hσ x) := by
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, k, _, hyeq⟩ ↦ hyeq ▸
    (imageSubshift σ X).mapsTo (k : ℤ) (evalBiInfinite_mem_imageSubshift σ hσ hx)⟩
  have hXne : (X : Set (ℤ → A)).Nonempty :=
    (nonempty_imageSubshift σ hσ X).mp ⟨y, hy⟩
  have hAne : Nonempty A := hXne.elim fun x _ ↦ ⟨x 0⟩
  have : Fintype A := Fintype.ofFinite A
  let M : ℕ := morphMaxLen σ
  have hM_pos : 0 < M := lt_of_lt_of_le (one_le_morphMinLen hσ) (morphMinLen_le_morphMaxLen σ)
  have happrox : ∀ n : ℕ, ∃ z ∈ X, ∃ k : Fin M,
      k.1 < (evalWord σ [z 0]).length ∧
      InfiniteWord.biSlice (shift (k.1 : ℤ) (evalBiInfinite σ hσ z)) (-(n : ℤ)) (2 * n + 1) =
        InfiniteWord.biSlice y (-(n : ℤ)) (2 * n + 1) := by
    intro n
    have hy_mem : InfiniteWord.biSlice y (-(n : ℤ)) (2 * n + 1) ∈
        {u : List B | ∃ w ∈ X.biLanguage, u <:+: evalWord σ w} := by
      rw [imageSubshift_def, Subshift.mem_ofBiFactors_iff] at hy
      exact hy (-(n : ℤ)) (2 * n + 1)
    obtain ⟨w, hw, ⟨s, t, hst⟩⟩ := hy_mem
    obtain ⟨x₀, hx₀, hwx⟩ := Subshift.mem_biLanguage_iff_zero.mp hw
    have hlen_u : (InfiniteWord.biSlice y (-(n : ℤ)) (2 * n + 1)).length = 2 * n + 1 :=
      InfiniteWord.length_biSlice _ _ _
    have hlen_eq : s.length + (2 * n + 1) + t.length = (evalWord σ w).length := by
      have := congrArg List.length hst
      simp only [List.length_append, hlen_u] at this
      exact this
    let j₀ : ℤ := (s.length : ℤ) + (n : ℤ)
    set m : ℤ := cutIndex σ hσ x₀ j₀
    obtain ⟨hm1, hm2⟩ := cutIndex_spec σ hσ x₀ j₀
    change cutPos σ hσ x₀ m ≤ j₀ at hm1
    change j₀ < cutPos σ hσ x₀ (m + 1) at hm2
    let z : ℤ → A := shift m x₀
    have hzX : z ∈ X := X.mapsTo m hx₀
    have hz0 : z 0 = x₀ m := by simp [z, shift_apply]
    let k : ℕ := (j₀ - cutPos σ hσ x₀ m).toNat
    have hk_len : k < (evalWord σ [z 0]).length := by
      have hdiff := cutPos_add_one_sub σ hσ x₀ m
      rw [hz0]
      omega
    have hk_M : k < M := hk_len.trans_le (by
      simpa only [evalWord_singleton] using le_morphMaxLen σ (z 0))
    refine ⟨z, hzX, ⟨k, hk_M⟩, hk_len, ?_⟩
    have hshift_eq : shift (k : ℤ) (evalBiInfinite σ hσ z) =
        shift j₀ (evalBiInfinite σ hσ x₀) := by
      simp only [z, evalBiInfinite_shift, ← shift_add]
      congr 1
      omega
    rw [hshift_eq, biSlice_shift_int, show (-(n : ℤ)) + j₀ = (s.length : ℤ) by omega]
    have hslice := biSlice_evalBiInfinite_cutPos σ hσ x₀ 0 w.length
    rw [hwx, cutPos_zero, ← hst, List.append_assoc] at hslice
    have hdrop := congrArg (List.drop s.length) hslice
    rw [InfiniteWord.biSlice_drop, zero_add, List.drop_append_of_le_length le_rfl,
      List.drop_length, List.nil_append] at hdrop
    have htake := congrArg (List.take (2 * n + 1)) hdrop
    rw [InfiniteWord.biSlice_take,
      Nat.min_eq_left (by simp only [List.length_append, hlen_u]; omega)] at htake
    conv_rhs at htake => arg 1; rw [← hlen_u]
    rw [List.take_left] at htake
    exact htake
  choose z_seq hz_seq k_seq hk_len_seq hk_slice_seq using happrox
  let seq : ℕ → X × Fin M := fun n ↦ (⟨z_seq n, hz_seq n⟩, k_seq n)
  have hf_le : Filter.map seq Filter.atTop ≤ 𝓟 (Set.univ : Set (X × Fin M)) := by simp
  obtain ⟨⟨⟨x, hx⟩, k⟩, _, hclust⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (X × Fin M))).exists_clusterPt hf_le
  have hk_lt : k.1 < (evalWord σ [x 0]).length := by
    let V : Set (X × Fin M) := {q | q.1.1 0 = x 0 ∧ q.2 = k}
    have hVo : IsOpen V := by
      have h1 : IsOpen ((fun q : X × Fin M ↦ q.1.1 0) ⁻¹' {x 0}) :=
        (isOpen_discrete {x 0}).preimage
          ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
      have h2 : IsOpen ((fun q : X × Fin M ↦ q.2) ⁻¹' {k}) :=
        (isOpen_discrete {k}).preimage continuous_snd
      exact h1.inter h2
    have hfreq := Filter.frequently_map.mp
      ((clusterPt_iff_frequently.mp hclust) V (hVo.mem_nhds ⟨rfl, rfl⟩))
    obtain ⟨n, hn⟩ := hfreq.exists
    have hzx : (z_seq n) 0 = x 0 := hn.1
    have hzk : k_seq n = k := hn.2
    rw [← hzk, ← hzx]
    exact hk_len_seq n
  refine ⟨x, hx, k.1, hk_lt, funext fun t ↦ ?_⟩
  let Φ : X × Fin M → B := fun q ↦ shift (q.2.1 : ℤ) (evalBiInfinite σ hσ q.1.1) t
  have hΦ_cont : Continuous Φ := by
    have hcont_eval : Continuous (fun q : X × Fin M ↦ evalBiInfinite σ hσ q.1.1) :=
      (continuous_evalBiInfinite σ hσ).comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_iff_continuousAt.mpr fun q ↦ by
      have hconst : ∀ᶠ q' in 𝓝 q, q'.2 = q.2 :=
        ((isOpen_discrete {q.2}).preimage continuous_snd).mem_nhds rfl
      refine ContinuousAt.congr
        (((continuous_apply ((q.2.1 : ℤ) + t)).comp hcont_eval).continuousAt) ?_
      exact hconst.mono fun q' hq' ↦ by simp [Φ, hq', shift_apply]
  have hΦ_tend : Tendsto (Φ ∘ seq) Filter.atTop (𝓝 (y t)) := by
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨t.natAbs, fun n hn ↦ ?_⟩)
    let j : ℕ := (t + (n : ℤ)).toNat
    have hj_lt : j < 2 * n + 1 := by omega
    have hget := congrArg (·[j]?) (hk_slice_seq n)
    rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact hj_lt),
      List.getElem?_eq_getElem (by rw [InfiniteWord.length_biSlice]; exact hj_lt),
      InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hget
    have hidx : -(n : ℤ) + (j : ℤ) = t := by omega
    rw [hidx] at hget
    exact (Option.some.inj hget).symm
  have hclust_pt : ClusterPt (Φ (⟨x, hx⟩, k)) (Filter.map (Φ ∘ seq) Filter.atTop) := by
    rw [← Filter.map_map]
    exact hclust.map hΦ_cont.continuousAt Filter.tendsto_map
  have hfreq : ∃ᶠ z in Filter.map (Φ ∘ seq) Filter.atTop, z ∈ ({Φ (⟨x, hx⟩, k)} : Set B) :=
    (clusterPt_iff_frequently.mp hclust_pt) _ ((isOpen_discrete _).mem_nhds rfl)
  have hev : ∀ᶠ z in Filter.map (Φ ∘ seq) Filter.atTop, z ∈ ({y t} : Set B) :=
    hΦ_tend ((isOpen_discrete {y t}).mem_nhds rfl)
  obtain ⟨z, hz1, hz2⟩ := (hev.and_frequently hfreq).exists
  exact hz1.symm.trans hz2

/-- 1-based bi-infinite substitution action placing `evalWord σ [x 1]` on coordinates
`1 .. (evalWord σ [x 1]).length`. -/
def evalBiInfiniteOneBased (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) : ℤ → B :=
  shift (-1 : ℤ) (evalBiInfinite σ hσ (shift (1 : ℤ) x))

/-- Definitional expansion of `evalBiInfiniteOneBased`. -/
theorem evalBiInfiniteOneBased_def (σ : FreeMonoid A →* FreeMonoid B) (hσ : IsNonErasing σ)
    (x : ℤ → A) :
    evalBiInfiniteOneBased σ hσ x = shift (-1 : ℤ) (evalBiInfinite σ hσ (shift (1 : ℤ) x)) := rfl

theorem shift_one_evalBiInfiniteOneBased (σ : FreeMonoid A →* FreeMonoid B)
    (hσ : IsNonErasing σ) (x : ℤ → A) :
    shift (1 : ℤ) (evalBiInfiniteOneBased σ hσ x) = evalBiInfinite σ hσ (shift (1 : ℤ) x) := by
  simp only [evalBiInfiniteOneBased, ← shift_add, neg_add_cancel, shift_zero]

theorem evalBiInfiniteOneBased_apply_one_add (σ : FreeMonoid A →* FreeMonoid B)
    (hσ : IsNonErasing σ) (x : ℤ → A) {k : ℕ} (hk : k < (evalWord σ [x 1]).length) :
    evalBiInfiniteOneBased σ hσ x (1 + (k : ℤ)) = (evalWord σ [x 1])[k] := by
  simp only [evalBiInfiniteOneBased, shift_apply, show (-1 : ℤ) + (1 + (k : ℤ)) = (k : ℤ) by omega]
  have h1 := evalBiInfinite_cutPos_add σ hσ (shift (1 : ℤ) x) 0
    (by simpa only [shift_apply, add_zero] using hk)
  simpa only [cutPos_zero, zero_add, shift_apply, add_zero] using h1

end WordAndSubshiftAction

/-! ### 3. Bilateral Word Chopping and Repetition Bounds -/

section ChopAndRepetition

variable {A B : Type*}

/-- Bilateral truncation removing `r` letters from both ends of `w`. -/
def chop {α : Type*} (w : List α) (r : ℕ) : List α :=
  (w.drop r).take (w.length - 2 * r)

theorem chop_def {α : Type*} (w : List α) (r : ℕ) :
    chop w r = (w.drop r).take (w.length - 2 * r) := rfl

@[simp]
theorem length_chop {α : Type*} (w : List α) (r : ℕ) :
    (chop w r).length = w.length - 2 * r := by
  simp only [chop, List.length_take, List.length_drop]; omega

@[simp]
theorem chop_zero {α : Type*} (w : List α) : chop w 0 = w := by simp [chop]

theorem chop_eq_nil_iff {α : Type*} (w : List α) (r : ℕ) :
    chop w r = [] ↔ w.length ≤ 2 * r := by
  rw [← List.length_eq_zero_iff, length_chop]; omega

theorem chop_of_two_mul_le {α : Type*} {w : List α} {r : ℕ} (hr : 2 * r ≤ w.length) :
    w.take r ++ chop w r ++ w.drop (w.length - r) = w := by
  have hdrop : w.drop (w.length - r) = (w.drop r).drop (w.length - 2 * r) := by
    rw [List.drop_drop]; congr 1; omega
  rw [chop_def, List.append_assoc, hdrop, List.take_append_drop, List.take_append_drop]

theorem getElem_chop {α : Type*} (w : List α) (r : ℕ) {i : ℕ} (hi : i < (chop w r).length) :
    (chop w r)[i] = w[r + i]'(by rw [length_chop] at hi; omega) := by
  simp only [chop_def, List.getElem_take, List.getElem_drop]

theorem chop_chop {α : Type*} (w : List α) (r₁ r₂ : ℕ) :
    chop (chop w r₁) r₂ = chop w (r₁ + r₂) := by
  refine List.ext_getElem (by simp only [length_chop]; omega) fun i hi _ ↦ ?_
  rw [getElem_chop _ r₂ hi, getElem_chop _ r₁, getElem_chop _ (r₁ + r₂)]
  congr 1; omega

theorem chop_biSlice {α : Type*} (x : ℤ → α) (i : ℤ) (r n : ℕ) :
    chop (InfiniteWord.biSlice x (i - (r : ℤ)) (r + n + r)) r = InfiniteWord.biSlice x i n := by
  refine List.ext_getElem (by simp only [length_chop, InfiniteWord.length_biSlice]; omega)
    fun k hk _ ↦ ?_
  rw [getElem_chop _ r hk, InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
  congr 1; omega

/-- `r : ℕ` is a **repetition bound** for `σ` on `X` if any two `X`-words with equal `σ`-image
agree after removing `r` letters from each end. -/
def IsRepetitionBound (σ : FreeMonoid A →* FreeMonoid B) [TopologicalSpace A]
    (X : Subshift A ℤ) (r : ℕ) : Prop :=
  ∀ w w' : List A, w ∈ X.biLanguage → w' ∈ X.biLanguage →
    evalWord σ w = evalWord σ w' → chop w r = chop w' r

theorem isRepetitionBound_def (σ : FreeMonoid A →* FreeMonoid B) [TopologicalSpace A]
    (X : Subshift A ℤ) (r : ℕ) :
    IsRepetitionBound σ X r = (∀ w w' : List A, w ∈ X.biLanguage → w' ∈ X.biLanguage →
      evalWord σ w = evalWord σ w' → chop w r = chop w' r) := rfl

@[simp, grind =]
theorem isRepetitionBound_iff {σ : FreeMonoid A →* FreeMonoid B} [TopologicalSpace A]
    {X : Subshift A ℤ} {r : ℕ} :
    IsRepetitionBound σ X r ↔ ∀ w w' : List A, w ∈ X.biLanguage → w' ∈ X.biLanguage →
      evalWord σ w = evalWord σ w' → chop w r = chop w' r := Iff.rfl

theorem IsRepetitionBound.mono {σ : FreeMonoid A →* FreeMonoid B} [TopologicalSpace A]
    {X : Subshift A ℤ} {r₁ r₂ : ℕ} (h : IsRepetitionBound σ X r₁) (hle : r₁ ≤ r₂) :
    IsRepetitionBound σ X r₂ := fun w w' hw hw' hev ↦ by
  rw [show r₂ = r₁ + (r₂ - r₁) by omega, ← chop_chop w r₁ (r₂ - r₁),
    ← chop_chop w' r₁ (r₂ - r₁), h w w' hw hw' hev]

end ChopAndRepetition

end SymbolicDynamics.FullShift
