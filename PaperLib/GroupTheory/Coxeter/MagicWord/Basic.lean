module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.Subexpression

/-!
# Magic Words, Almost Magic Words, and Right-Step Inductive Criteria

For an arbitrary Coxeter system `cs : CoxeterSystem M W` on `(B, W)`, this module develops the
foundational theory of binary subexpression concatenation/right-append, magic words, almost magic
words, right-step inductive criteria, and right-descent Bruhat interval isomorphisms on top of
`CoxeterSystem.subexprWord` and `CoxeterSystem.subexprProd` from
`PaperLib.RepresentationTheory.GeometricKazhdanLusztig.Subexpression`:

1. **Right-append and concatenation API**: `subexprAppend`, `subexprLeft`, `subexprRight`,
   `subexprAppendEquiv`, `subexprSnoc`, `subexprInit`, `subexprLast`, and `subexprSnocEquiv`,
   together with word/product concatenation and pointwise order splitting lemmas.
2. **Magic words and almost magic words**: `CoxeterSystem.IsMagicWord` (unique binary subexpression
   spelling `v`) and `CoxeterSystem.IsAlmostMagicWord` (unique reduced binary subexpression
   spelling `v`), with `_iff` characterizations, automatic reducedness of the unique subexpression,
   and base cases on empty and one-letter words.
3. **Right-descent dichotomy and sharp inductive criteria**: the right-step dichotomy for almost
   magic words, exact inductive `iff` criteria at non-descents and common descents, the interval
   right-descent criterion, and the order isomorphism `bruhatIntervalOrderIsoMulSimple`.

## Main declarations

* `CoxeterSystem.subexprAppend`, `CoxeterSystem.subexprLeft`, `CoxeterSystem.subexprRight`,
  `CoxeterSystem.subexprAppendEquiv`, `CoxeterSystem.subexprSnoc`, `CoxeterSystem.subexprInit`,
  `CoxeterSystem.subexprLast`, `CoxeterSystem.subexprSnocEquiv`: binary subexpression
  concatenation and right-append API.
* `CoxeterSystem.IsMagicWord`, `CoxeterSystem.IsAlmostMagicWord`,
  `CoxeterSystem.isMagicWord_iff`, `CoxeterSystem.isAlmostMagicWord_iff`,
  `CoxeterSystem.IsMagicWord.unique_subexpr_isReduced`,
  `CoxeterSystem.IsMagicWord.isAlmostMagicWord`: definitions and basic properties of magic and
  almost magic words.
* `CoxeterSystem.IsAlmostMagicWord.append_singleton_cases`,
  `CoxeterSystem.isAlmostMagicWord_append_singleton_iff_of_not_isRightDescent`,
  `CoxeterSystem.isMagicWord_append_singleton_iff_of_not_isRightDescent`: right-step dichotomy
  and sharp inductive criteria at a non-descent of `v`.
* `CoxeterSystem.forall_isRightDescent_of_bruhatLE_iff`,
  `CoxeterSystem.bruhatIntervalOrderIsoMulSimple`,
  `CoxeterSystem.isMagicWord_append_singleton_iff_of_isRightDescent`,
  `CoxeterSystem.isAlmostMagicWord_append_singleton_iff_of_isRightDescent`: interval right-descent
  criterion, Bruhat interval order isomorphism under common right descent, and common-descent
  inductive criteria.
-/

public section

namespace CoxeterSystem

/-! ### 1. Right-Append and Concatenation Helpers for Binary Subexpressions -/

section SubexprAppend

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Multiplicative cons formula for `cs.subexprProd`. -/
theorem subexprProd_cons_eq (a : B) (Q : List B) (σ : Fin (a :: Q).length → Bool) :
    cs.subexprProd (a :: Q) σ =
      (if σ 0 then cs.simple a else 1) * cs.subexprProd Q (σ ∘ Fin.succ) := by
  rw [cs.subexprProd_cons]; cases σ 0 <;> simp

/-- Concatenate binary subexpressions `σ₁` on `Q₁` and `σ₂` on `Q₂` into one on `Q₁ ++ Q₂`. -/
def subexprAppend {Q₁ Q₂ : List B} (σ₁ : Fin Q₁.length → Bool) (σ₂ : Fin Q₂.length → Bool) :
    Fin (Q₁ ++ Q₂).length → Bool :=
  fun i ↦ Fin.append σ₁ σ₂ (i.cast List.length_append)

/-- Definitional unfolding lemma for `subexprAppend`. -/
lemma subexprAppend_def {Q₁ Q₂ : List B} (σ₁ : Fin Q₁.length → Bool) (σ₂ : Fin Q₂.length → Bool) :
    subexprAppend σ₁ σ₂ = fun i ↦ Fin.append σ₁ σ₂ (i.cast List.length_append) := by rfl

/-- Extract the left half of a subexpression on `Q₁ ++ Q₂`. -/
def subexprLeft {Q₁ Q₂ : List B} (σ : Fin (Q₁ ++ Q₂).length → Bool) : Fin Q₁.length → Bool :=
  fun i ↦ σ ((Fin.castAdd Q₂.length i).cast List.length_append.symm)

/-- Definitional unfolding lemma for `subexprLeft`. -/
lemma subexprLeft_def {Q₁ Q₂ : List B} (σ : Fin (Q₁ ++ Q₂).length → Bool) :
    subexprLeft σ = fun i ↦ σ ((Fin.castAdd Q₂.length i).cast List.length_append.symm) := by rfl

/-- Extract the right half of a subexpression on `Q₁ ++ Q₂`. -/
def subexprRight {Q₁ Q₂ : List B} (σ : Fin (Q₁ ++ Q₂).length → Bool) : Fin Q₂.length → Bool :=
  fun j ↦ σ ((Fin.natAdd Q₁.length j).cast List.length_append.symm)

/-- Definitional unfolding lemma for `subexprRight`. -/
lemma subexprRight_def {Q₁ Q₂ : List B} (σ : Fin (Q₁ ++ Q₂).length → Bool) :
    subexprRight σ = fun j ↦ σ ((Fin.natAdd Q₁.length j).cast List.length_append.symm) := by rfl

/-- Left projection cancels `subexprAppend`. -/
@[simp, grind =]
theorem subexprLeft_subexprAppend {Q₁ Q₂ : List B}
    (σ₁ : Fin Q₁.length → Bool) (σ₂ : Fin Q₂.length → Bool) :
    subexprLeft (subexprAppend σ₁ σ₂) = σ₁ := by
  ext i; simp [subexprLeft_def, subexprAppend_def]

/-- Right projection cancels `subexprAppend`. -/
@[simp, grind =]
theorem subexprRight_subexprAppend {Q₁ Q₂ : List B}
    (σ₁ : Fin Q₁.length → Bool) (σ₂ : Fin Q₂.length → Bool) :
    subexprRight (subexprAppend σ₁ σ₂) = σ₂ := by
  ext j; simp [subexprRight_def, subexprAppend_def]

/-- Reassembling the left and right halves recovers a subexpression on `Q₁ ++ Q₂`. -/
@[simp, grind =]
theorem subexprAppend_subexprLeft_subexprRight {Q₁ Q₂ : List B}
    (σ : Fin (Q₁ ++ Q₂).length → Bool) :
    subexprAppend (subexprLeft σ) (subexprRight σ) = σ := by
  ext i; simp only [subexprAppend_def, subexprLeft_def, subexprRight_def]
  have hcast : i = (i.cast List.length_append).cast List.length_append.symm := by ext; rfl
  conv_rhs => rw [hcast]
  generalize i.cast List.length_append = k
  cases k using Fin.addCases with
  | left _ => rw [Fin.append_left]
  | right _ => rw [Fin.append_right]

/-- Equivalence splitting a subexpression of `Q₁ ++ Q₂` into subexpressions of `Q₁` and `Q₂`. -/
def subexprAppendEquiv (Q₁ Q₂ : List B) :
    ((Fin Q₁.length → Bool) × (Fin Q₂.length → Bool)) ≃ (Fin (Q₁ ++ Q₂).length → Bool) where
  toFun p := subexprAppend p.1 p.2
  invFun σ := (subexprLeft σ, subexprRight σ)
  left_inv p := by cases p; simp
  right_inv σ := subexprAppend_subexprLeft_subexprRight σ

/-- Evaluation formula for `subexprAppendEquiv`. -/
@[simp, grind =]
theorem subexprAppendEquiv_apply (Q₁ Q₂ : List B)
    (p : (Fin Q₁.length → Bool) × (Fin Q₂.length → Bool)) :
    subexprAppendEquiv Q₁ Q₂ p = subexprAppend p.1 p.2 := by rfl

/-- Inverse evaluation formula for `subexprAppendEquiv`. -/
@[simp, grind =]
theorem subexprAppendEquiv_symm_apply (Q₁ Q₂ : List B) (σ : Fin (Q₁ ++ Q₂).length → Bool) :
    (subexprAppendEquiv Q₁ Q₂).symm σ = (subexprLeft σ, subexprRight σ) := by rfl

/-- Concatenation formula for `subexprWord`. -/
theorem subexprWord_append (Q₁ Q₂ : List B)
    (σ₁ : Fin Q₁.length → Bool) (σ₂ : Fin Q₂.length → Bool) :
    subexprWord (Q₁ ++ Q₂) (subexprAppend σ₁ σ₂) =
      subexprWord Q₁ σ₁ ++ subexprWord Q₂ σ₂ := by
  induction Q₁ with
  | nil =>
    have heq : subexprAppend (Q₁ := []) (Q₂ := Q₂) σ₁ σ₂ = σ₂ := by
      ext i; simp only [subexprAppend_def]
      have h : i.cast (List.length_append (as := ([] : List B)) (bs := Q₂)) = Fin.natAdd 0 i := by
        ext; simp
      rw [h]; exact Fin.append_right σ₁ σ₂ i
    change subexprWord Q₂ (subexprAppend (Q₁ := []) (Q₂ := Q₂) σ₁ σ₂) = _
    rw [heq, subexprWord_nil, List.nil_append]
  | cons a Q₁ ih =>
    have h0 : subexprAppend (Q₁ := a :: Q₁) (Q₂ := Q₂) σ₁ σ₂
        (0 : Fin (a :: (Q₁ ++ Q₂)).length) = σ₁ 0 := by
      simp only [subexprAppend_def]
      have h : (0 : Fin (a :: (Q₁ ++ Q₂)).length).cast
          (List.length_append (as := a :: Q₁) (bs := Q₂)) =
          Fin.castAdd Q₂.length (0 : Fin (a :: Q₁).length) := by ext; simp
      rw [h, Fin.append_left]
    have hs : (subexprAppend (Q₁ := a :: Q₁) (Q₂ := Q₂) σ₁ σ₂) ∘ Fin.succ =
        subexprAppend (σ₁ ∘ Fin.succ) σ₂ := by
      ext i; simp only [Function.comp_apply, subexprAppend_def]
      have hlen : Q₁.length + Q₂.length + 1 = (a :: Q₁).length + Q₂.length := by
        simp only [List.length_cons]; omega
      have hcast : i.succ.cast (List.length_append (as := a :: Q₁) (bs := Q₂)) =
          (i.cast List.length_append).succ.cast hlen := by ext; simp
      rw [hcast]
      generalize i.cast (List.length_append (as := Q₁) (bs := Q₂)) = k
      cases k using Fin.addCases with
      | left x =>
        have h1 : (Fin.castAdd Q₂.length x).succ.cast hlen = Fin.castAdd Q₂.length x.succ := by
          ext; simp
        rw [h1, Fin.append_left, Fin.append_left]; rfl
      | right y =>
        have h1 : (Fin.natAdd Q₁.length y).succ.cast hlen = Fin.natAdd (a :: Q₁).length y := by
          ext; simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd, List.length_cons]; omega
        rw [h1, Fin.append_right, Fin.append_right]
    change subexprWord (a :: (Q₁ ++ Q₂)) (subexprAppend σ₁ σ₂) = _
    rw [subexprWord_cons, subexprWord_cons, h0, hs, ih (σ₁ ∘ Fin.succ)]
    cases σ₁ 0 <;> simp

/-- Concatenation formula for `cs.subexprProd`. -/
theorem subexprProd_append (Q₁ Q₂ : List B)
    (σ₁ : Fin Q₁.length → Bool) (σ₂ : Fin Q₂.length → Bool) :
    cs.subexprProd (Q₁ ++ Q₂) (subexprAppend σ₁ σ₂) =
      cs.subexprProd Q₁ σ₁ * cs.subexprProd Q₂ σ₂ := by
  rw [subexprProd_def, subexprWord_append, cs.wordProd_append, subexprProd_def, subexprProd_def]

/-- Append a final bit `b : Bool` to a binary subexpression `σ : Fin Q.length → Bool`. -/
def subexprSnoc {Q : List B} {s : B} (σ : Fin Q.length → Bool) (b : Bool) :
    Fin (Q ++ [s]).length → Bool :=
  fun i ↦ Fin.snoc (α := fun _ ↦ Bool) σ b (i.cast (by simp))

/-- Definitional unfolding lemma for `subexprSnoc`. -/
lemma subexprSnoc_def {Q : List B} {s : B} (σ : Fin Q.length → Bool) (b : Bool) :
    subexprSnoc (s := s) σ b = fun i ↦ Fin.snoc (α := fun _ ↦ Bool) σ b (i.cast (by simp)) := by
  rfl

/-- Extract the prefix subexpression on `Q` from a subexpression on `Q ++ [s]`. -/
def subexprInit {Q : List B} {s : B} (σ : Fin (Q ++ [s]).length → Bool) : Fin Q.length → Bool :=
  fun i ↦ σ (i.castSucc.cast (by simp))

/-- Definitional unfolding lemma for `subexprInit`. -/
lemma subexprInit_def {Q : List B} {s : B} (σ : Fin (Q ++ [s]).length → Bool) :
    subexprInit σ = fun i ↦ σ (i.castSucc.cast (by simp)) := by rfl

/-- Extract the final bit of a subexpression on `Q ++ [s]`. -/
def subexprLast {Q : List B} {s : B} (σ : Fin (Q ++ [s]).length → Bool) : Bool :=
  σ ((Fin.last Q.length).cast (by simp))

/-- Definitional unfolding lemma for `subexprLast`. -/
lemma subexprLast_def {Q : List B} {s : B} (σ : Fin (Q ++ [s]).length → Bool) :
    subexprLast σ = σ ((Fin.last Q.length).cast (by simp)) := by rfl

/-- Prefix projection cancels `subexprSnoc`. -/
@[simp, grind =]
theorem subexprInit_subexprSnoc {Q : List B} {s : B} (σ : Fin Q.length → Bool) (b : Bool) :
    subexprInit (subexprSnoc (s := s) σ b) = σ := by
  ext i; simp [subexprInit_def, subexprSnoc_def]

/-- Final-bit projection cancels `subexprSnoc`. -/
@[simp, grind =]
theorem subexprLast_subexprSnoc {Q : List B} {s : B} (σ : Fin Q.length → Bool) (b : Bool) :
    subexprLast (subexprSnoc (s := s) σ b) = b := by
  simp [subexprLast_def, subexprSnoc_def]

/-- Reassembling the prefix and final bit recovers a subexpression on `Q ++ [s]`. -/
@[simp, grind =]
theorem subexprSnoc_subexprInit_subexprLast {Q : List B} {s : B}
    (σ : Fin (Q ++ [s]).length → Bool) :
    subexprSnoc (s := s) (subexprInit σ) (subexprLast σ) = σ := by
  ext i; simp only [subexprSnoc_def, subexprInit_def, subexprLast_def]
  have hcast : i = (i.cast (by simp : (Q ++ [s]).length = Q.length + 1)).cast (by simp) := by
    ext; rfl
  conv_rhs => rw [hcast]
  generalize i.cast (by simp : (Q ++ [s]).length = Q.length + 1) = j
  cases j using Fin.lastCases <;> simp

/-- Equivalence splitting a binary subexpression of `Q ++ [s]` into its prefix and final bit. -/
def subexprSnocEquiv (Q : List B) (s : B) :
    ((Fin Q.length → Bool) × Bool) ≃ (Fin (Q ++ [s]).length → Bool) where
  toFun p := subexprSnoc (s := s) p.1 p.2
  invFun σ := (subexprInit σ, subexprLast σ)
  left_inv p := by cases p; simp
  right_inv σ := subexprSnoc_subexprInit_subexprLast σ

/-- Evaluation formula for `subexprSnocEquiv`. -/
@[simp, grind =]
theorem subexprSnocEquiv_apply (Q : List B) (s : B) (p : (Fin Q.length → Bool) × Bool) :
    subexprSnocEquiv Q s p = subexprSnoc (s := s) p.1 p.2 := by rfl

/-- Inverse evaluation formula for `subexprSnocEquiv`. -/
@[simp, grind =]
theorem subexprSnocEquiv_symm_apply (Q : List B) (s : B) (σ : Fin (Q ++ [s]).length → Bool) :
    (subexprSnocEquiv Q s).symm σ = (subexprInit σ, subexprLast σ) := by rfl

/-- Pointwise order comparison for `subexprSnoc`. -/
@[simp, grind =]
theorem subexprSnoc_le_subexprSnoc_iff {Q : List B} {s : B}
    {σ₁ σ₂ : Fin Q.length → Bool} {b₁ b₂ : Bool} :
    subexprSnoc (s := s) σ₁ b₁ ≤ subexprSnoc (s := s) σ₂ b₂ ↔ σ₁ ≤ σ₂ ∧ b₁ ≤ b₂ := by
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [subexprSnoc_def] using h (i.castSucc.cast (by simp)),
      by simpa [subexprSnoc_def] using h ((Fin.last Q.length).cast (by simp))⟩,
    fun ⟨hσ, hb⟩ i ↦ ?_⟩
  simp only [subexprSnoc_def]
  generalize i.cast (by simp : (Q ++ [s]).length = Q.length + 1) = j
  cases j using Fin.lastCases with
  | last => simpa using hb
  | cast k => simpa using hσ k

/-- Pointwise order on subexpressions of `Q ++ [s]` splits via `subexprInit` and `subexprLast`. -/
theorem subexpr_le_iff_init_and_last {Q : List B} {s : B}
    {σ₁ σ₂ : Fin (Q ++ [s]).length → Bool} :
    σ₁ ≤ σ₂ ↔ subexprInit σ₁ ≤ subexprInit σ₂ ∧ subexprLast σ₁ ≤ subexprLast σ₂ := by
  rw [← subexprSnoc_le_subexprSnoc_iff (s := s),
    subexprSnoc_subexprInit_subexprLast, subexprSnoc_subexprInit_subexprLast]

private lemma subexprSnoc_eq_subexprAppend {Q : List B} {s : B}
    (σ : Fin Q.length → Bool) (b : Bool) :
    subexprSnoc (s := s) σ b = subexprAppend (Q₂ := [s]) σ (fun _ ↦ b) := by
  ext i; simp only [subexprSnoc_def, subexprAppend_def]
  generalize i.cast (by simp : (Q ++ [s]).length = Q.length + 1) = j
  cases j using Fin.lastCases with
  | last =>
    have h : Fin.last Q.length = Fin.natAdd Q.length (0 : Fin [s].length) := by ext; simp
    rw [Fin.snoc_last, h, Fin.append_right]
  | cast k =>
    have h : k.castSucc = Fin.castAdd [s].length k := by ext; simp
    rw [Fin.snoc_castSucc, h, Fin.append_left]

/-- Right-append formula for `subexprWord`. -/
theorem subexprWord_append_singleton (Q : List B) (s : B)
    (σ : Fin Q.length → Bool) (b : Bool) :
    subexprWord (Q ++ [s]) (subexprSnoc (s := s) σ b) =
      if b then subexprWord Q σ ++ [s] else subexprWord Q σ := by
  rw [subexprSnoc_eq_subexprAppend, subexprWord_append, subexprWord_cons, subexprWord_nil]
  cases b <;> simp

/-- Right-append formula for `subexprWord` when the final bit is `true`. -/
@[simp, grind =]
theorem subexprWord_append_singleton_true (Q : List B) (s : B) (σ : Fin Q.length → Bool) :
    subexprWord (Q ++ [s]) (subexprSnoc (s := s) σ true) = subexprWord Q σ ++ [s] := by
  simp [subexprWord_append_singleton]

/-- Right-append formula for `subexprWord` when the final bit is `false`. -/
@[simp, grind =]
theorem subexprWord_append_singleton_false (Q : List B) (s : B) (σ : Fin Q.length → Bool) :
    subexprWord (Q ++ [s]) (subexprSnoc (s := s) σ false) = subexprWord Q σ := by
  simp [subexprWord_append_singleton]

/-- Right-append formula for `cs.subexprProd`. -/
theorem subexprProd_append_singleton (Q : List B) (s : B)
    (σ : Fin Q.length → Bool) (b : Bool) :
    cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) σ b) =
      if b then cs.subexprProd Q σ * cs.simple s else cs.subexprProd Q σ := by
  rw [subexprProd_def, subexprWord_append_singleton]
  cases b <;> simp [subexprProd_def, cs.wordProd_append, cs.wordProd_singleton]

/-- Right-append formula for `cs.subexprProd` when the final bit is `true`. -/
@[simp, grind =]
theorem subexprProd_append_singleton_true (Q : List B) (s : B) (σ : Fin Q.length → Bool) :
    cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) σ true) =
      cs.subexprProd Q σ * cs.simple s := by
  simp [cs.subexprProd_append_singleton]

/-- Right-append formula for `cs.subexprProd` when the final bit is `false`. -/
@[simp, grind =]
theorem subexprProd_append_singleton_false (Q : List B) (s : B) (σ : Fin Q.length → Bool) :
    cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) σ false) = cs.subexprProd Q σ := by
  simp [cs.subexprProd_append_singleton]

/-- Evaluating `cs.subexprProd` on `Q ++ [s]` when the final bit of `σ` is `false`. -/
theorem subexprProd_of_subexprLast_eq_false {Q : List B} {s : B}
    {σ : Fin (Q ++ [s]).length → Bool} (hl : subexprLast σ = false) :
    cs.subexprProd (Q ++ [s]) σ = cs.subexprProd Q (subexprInit σ) := by
  conv_lhs => rw [← subexprSnoc_subexprInit_subexprLast σ, hl]
  exact cs.subexprProd_append_singleton_false Q s (subexprInit σ)

/-- Evaluating `cs.subexprProd` on `Q ++ [s]` when the final bit of `σ` is `true`. -/
theorem subexprProd_of_subexprLast_eq_true {Q : List B} {s : B}
    {σ : Fin (Q ++ [s]).length → Bool} (hl : subexprLast σ = true) :
    cs.subexprProd (Q ++ [s]) σ = cs.subexprProd Q (subexprInit σ) * cs.simple s := by
  conv_lhs => rw [← subexprSnoc_subexprInit_subexprLast σ, hl]
  exact cs.subexprProd_append_singleton_true Q s (subexprInit σ)

/-- Evaluating `subexprWord` on `Q ++ [s]` when the final bit of `σ` is `false`. -/
theorem subexprWord_of_subexprLast_eq_false {Q : List B} {s : B}
    {σ : Fin (Q ++ [s]).length → Bool} (hl : subexprLast σ = false) :
    subexprWord (Q ++ [s]) σ = subexprWord Q (subexprInit σ) := by
  conv_lhs => rw [← subexprSnoc_subexprInit_subexprLast σ, hl]
  exact subexprWord_append_singleton_false Q s (subexprInit σ)

/-- Evaluating `subexprWord` on `Q ++ [s]` when the final bit of `σ` is `true`. -/
theorem subexprWord_of_subexprLast_eq_true {Q : List B} {s : B}
    {σ : Fin (Q ++ [s]).length → Bool} (hl : subexprLast σ = true) :
    subexprWord (Q ++ [s]) σ = subexprWord Q (subexprInit σ) ++ [s] := by
  conv_lhs => rw [← subexprSnoc_subexprInit_subexprLast σ, hl]
  exact subexprWord_append_singleton_true Q s (subexprInit σ)

end SubexprAppend

/-! ### 2. Magic Words and Almost Magic Words -/

section MagicWordDefs

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A reduced word `Q` spelling `w` is a **magic word** for `[v, w]` if `Q` admits a unique binary
subexpression `σ : Fin Q.length → Bool` whose product `cs.subexprProd Q σ` equals `v`. -/
def IsMagicWord (v w : W) (Q : List B) : Prop :=
  cs.IsReduced Q ∧ cs.wordProd Q = w ∧ ∃! σ : Fin Q.length → Bool, cs.subexprProd Q σ = v

/-- A reduced word `Q` spelling `w` is an **almost magic word** for `[v, w]` if `Q` admits a unique
binary subexpression `σ : Fin Q.length → Bool` such that `subexprWord Q σ` is reduced and
`cs.subexprProd Q σ = v`. -/
def IsAlmostMagicWord (v w : W) (Q : List B) : Prop :=
  cs.IsReduced Q ∧ cs.wordProd Q = w ∧
    ∃! σ : Fin Q.length → Bool, cs.IsReduced (subexprWord Q σ) ∧ cs.subexprProd Q σ = v

/-- Definitional unfolding of `IsMagicWord`. -/
@[grind =]
theorem isMagicWord_iff {v w : W} {Q : List B} :
    cs.IsMagicWord v w Q ↔
      cs.IsReduced Q ∧ cs.wordProd Q = w ∧ ∃! σ : Fin Q.length → Bool, cs.subexprProd Q σ = v :=
  Iff.rfl

/-- Definitional unfolding of `IsAlmostMagicWord`. -/
@[grind =]
theorem isAlmostMagicWord_iff {v w : W} {Q : List B} :
    cs.IsAlmostMagicWord v w Q ↔
      cs.IsReduced Q ∧ cs.wordProd Q = w ∧
        ∃! σ : Fin Q.length → Bool, cs.IsReduced (subexprWord Q σ) ∧ cs.subexprProd Q σ = v :=
  Iff.rfl

section
variable {cs}

/-- A magic word is reduced. -/
theorem IsMagicWord.isReduced {v w : W} {Q : List B} (h : cs.IsMagicWord v w Q) :
    cs.IsReduced Q := h.1

/-- A magic word for `[v, w]` spells `w`. -/
theorem IsMagicWord.wordProd_eq {v w : W} {Q : List B} (h : cs.IsMagicWord v w Q) :
    cs.wordProd Q = w := h.2.1

/-- A magic word for `[v, w]` has a unique subexpression spelling `v`. -/
theorem IsMagicWord.existsUnique_subexpr {v w : W} {Q : List B} (h : cs.IsMagicWord v w Q) :
    ∃! σ : Fin Q.length → Bool, cs.subexprProd Q σ = v := h.2.2

/-- An almost magic word is reduced. -/
theorem IsAlmostMagicWord.isReduced {v w : W} {Q : List B} (h : cs.IsAlmostMagicWord v w Q) :
    cs.IsReduced Q := h.1

/-- An almost magic word for `[v, w]` spells `w`. -/
theorem IsAlmostMagicWord.wordProd_eq {v w : W} {Q : List B} (h : cs.IsAlmostMagicWord v w Q) :
    cs.wordProd Q = w := h.2.1

/-- An almost magic word for `[v, w]` has a unique reduced subexpression spelling `v`. -/
theorem IsAlmostMagicWord.existsUnique_reduced_subexpr {v w : W} {Q : List B}
    (h : cs.IsAlmostMagicWord v w Q) :
    ∃! σ : Fin Q.length → Bool, cs.IsReduced (subexprWord Q σ) ∧ cs.subexprProd Q σ = v := h.2.2

/-- If `Q` is an almost magic word for `[v, w]`, then `v ≤ w` in strong Bruhat order. -/
theorem IsAlmostMagicWord.bruhatLE {v w : W} {Q : List B} (h : cs.IsAlmostMagicWord v w Q) :
    cs.BruhatLE v w := by
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := h.existsUnique_reduced_subexpr
  rw [← hσ, ← h.wordProd_eq]
  exact cs.bruhatLE_subexprProd_wordProd_of_isReduced h.isReduced σ

/-- If `Q` is a magic word for `[v, w]`, then `v ≤ w` in strong Bruhat order. -/
theorem IsMagicWord.bruhatLE {v w : W} {Q : List B} (h : cs.IsMagicWord v w Q) :
    cs.BruhatLE v w := by
  obtain ⟨σ, hσ, -⟩ := h.existsUnique_subexpr
  rw [← hσ, ← h.wordProd_eq]
  exact cs.bruhatLE_subexprProd_wordProd_of_isReduced h.isReduced σ

/-- The unique subexpression `σ` of a magic word `Q` spelling `v` is automatically reduced. -/
theorem IsMagicWord.unique_subexpr_isReduced {v w : W} {Q : List B}
    (h : cs.IsMagicWord v w Q) {σ : Fin Q.length → Bool} (hσ : cs.subexprProd Q σ = v) :
    cs.IsReduced (subexprWord Q σ) := by
  obtain ⟨τ, hτsub, hτprod, hτlen⟩ :=
    h.bruhatLE.exists_sublist_wordProd_eq_length_eq Q h.wordProd_eq
  obtain ⟨σ', hσ'⟩ := sublist_iff_exists_subexprWord.mp hτsub
  have hσ'prod : cs.subexprProd Q σ' = v := by rw [subexprProd_def, hσ']; exact hτprod
  obtain ⟨σ₀, -, huniq⟩ := h.existsUnique_subexpr
  rw [(huniq σ hσ).trans (huniq σ' hσ'prod).symm, hσ']
  exact show cs.length (cs.wordProd τ) = τ.length by rw [hτprod, hτlen]

/-- Every magic word is an almost magic word. -/
theorem IsMagicWord.isAlmostMagicWord {v w : W} {Q : List B} (h : cs.IsMagicWord v w Q) :
    cs.IsAlmostMagicWord v w Q := by
  obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_subexpr
  exact ⟨h.isReduced, h.wordProd_eq, σ,
    ⟨h.unique_subexpr_isReduced hσ, hσ⟩, fun τ hτ ↦ huniq τ hτ.2⟩

end

/-- The empty word is magic for `[v, w]` iff `v = 1` and `w = 1`. -/
@[simp, grind =]
theorem isMagicWord_nil_iff {v w : W} : cs.IsMagicWord v w [] ↔ v = 1 ∧ w = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hv, hw⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, -⟩ := h.existsUnique_subexpr
    exact ⟨by simpa using hσ.symm, by simpa using h.wordProd_eq.symm⟩
  · subst hv hw
    exact ⟨by simp [IsReduced], cs.wordProd_nil, Fin.elim0, by simp,
      fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩

/-- The empty word is almost magic for `[v, w]` iff `v = 1` and `w = 1`. -/
@[simp, grind =]
theorem isAlmostMagicWord_nil_iff {v w : W} : cs.IsAlmostMagicWord v w [] ↔ v = 1 ∧ w = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hv, hw⟩ ↦ (cs.isMagicWord_nil_iff.mpr ⟨hv, hw⟩).isAlmostMagicWord⟩
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := h.existsUnique_reduced_subexpr
  exact ⟨by simpa using hσ.symm, by simpa using h.wordProd_eq.symm⟩

/-- Every reduced word `Q` spelling `w` is magic for the trivial interval `[w, w]`. -/
theorem isMagicWord_self {Q : List B} (hQ : cs.IsReduced Q) :
    cs.IsMagicWord (cs.wordProd Q) (cs.wordProd Q) Q :=
  ⟨hQ, rfl, fun _ ↦ true, cs.subexprProd_true Q,
    fun σ hσ ↦ (cs.subexprProd_eq_wordProd_iff_of_isReduced hQ σ).mp hσ⟩

/-- Any one-letter word `[s]` is magic for `[1, cs.simple s]`. -/
theorem isMagicWord_singleton (s : B) : cs.IsMagicWord 1 (cs.simple s) [s] := by
  refine ⟨by simp [IsReduced], cs.wordProd_singleton s, fun _ ↦ false,
    cs.subexprProd_false [s], fun σ hσ ↦ ?_⟩
  change cs.subexprProd [s] σ = 1 at hσ
  ext i; fin_cases i
  by_contra hne
  have htrue : σ 0 = true := by cases h : σ 0 <;> simp_all
  rw [cs.subexprProd_cons_eq, htrue, cs.subexprProd_nil] at hσ
  simp only [↓reduceIte, mul_one] at hσ
  exact cs.simple_ne_one s hσ

/-- A one-letter word `[s]` is magic for `[v, cs.simple s]` iff `v = 1` or `v = cs.simple s`. -/
theorem isMagicWord_singleton_iff {v : W} {s : B} :
    cs.IsMagicWord v (cs.simple s) [s] ↔ v = 1 ∨ v = cs.simple s := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ, -⟩ := h.existsUnique_subexpr
    rw [cs.subexprProd_cons_eq, cs.subexprProd_nil] at hσ
    cases h0 : σ 0 <;> [exact Or.inl (by simpa [h0] using hσ.symm);
      exact Or.inr (by simpa [h0] using hσ.symm)]
  · rintro (rfl | rfl)
    · exact cs.isMagicWord_singleton s
    · simpa [cs.wordProd_singleton] using cs.isMagicWord_self (Q := [s]) (by simp [IsReduced])

end MagicWordDefs

/-! ### 3. Right-Descent Dichotomy and Inductive Criteria -/

section RightStep

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma eq_mul_simple {a b : W} {s : B} (h : a * cs.simple s = b) :
    a = b * cs.simple s := by
  rw [← h, mul_assoc, cs.simple_mul_simple_self, mul_one]

private lemma isRightDescent_mul_simple_iff {w : W} {s : B} :
    cs.IsRightDescent (w * cs.simple s) s ↔ ¬ cs.IsRightDescent w s := by
  rw [cs.isRightDescent_iff_not_isRightDescent_mul, mul_assoc, cs.simple_mul_simple_self, mul_one]

private lemma wordProd_prefix_of_append_singleton {Q : List B} {w : W} {s : B}
    (hw : cs.wordProd (Q ++ [s]) = w) : cs.wordProd Q = w * cs.simple s :=
  cs.eq_mul_simple (by simpa [cs.wordProd_append, cs.wordProd_singleton] using hw)

private lemma wordProd_append_singleton_eq {Q : List B} {w : W} {s : B}
    (hQ : cs.wordProd Q = w * cs.simple s) : cs.wordProd (Q ++ [s]) = w := by
  rw [cs.wordProd_append, cs.wordProd_singleton, hQ, mul_assoc, cs.simple_mul_simple_self, mul_one]

/-- A word `Q ++ [s]` is reduced iff `Q` is reduced and `s` is not a right descent of
`cs.wordProd Q`. -/
theorem isReduced_append_singleton_iff {Q : List B} {s : B} :
    cs.IsReduced (Q ++ [s]) ↔ cs.IsReduced Q ∧ ¬ cs.IsRightDescent (cs.wordProd Q) s := by
  refine ⟨fun h ↦ ?_, fun ⟨hQ, hnd⟩ ↦ ?_⟩
  · have hQ : cs.IsReduced Q := by simpa using h.take Q.length
    refine ⟨hQ, ?_⟩
    rw [cs.not_isRightDescent_iff, hQ.eq]
    simpa [IsReduced, cs.wordProd_append, cs.wordProd_singleton] using h
  · rw [IsReduced, cs.wordProd_append, cs.wordProd_singleton,
      cs.not_isRightDescent_iff.mp hnd, hQ.eq, List.length_append, List.length_singleton]

/-- If `Q ++ [s]` spells `w`, then `Q ++ [s]` is reduced iff `Q` is reduced and `s` is a right
descent of `w`. -/
theorem isReduced_append_singleton_iff_of_wordProd {Q : List B} {w : W} {s : B}
    (hw : cs.wordProd (Q ++ [s]) = w) :
    cs.IsReduced (Q ++ [s]) ↔ cs.IsReduced Q ∧ cs.IsRightDescent w s := by
  rw [cs.isReduced_append_singleton_iff, cs.wordProd_prefix_of_append_singleton hw,
    cs.isRightDescent_mul_simple_iff, not_not]

/-- If `Q` is a reduced word spelling `w * cs.simple s` and `v ≤ u` with `¬ (v ≤ w * cs.simple s)`,
then any subexpression of `Q ++ [s]` spelling `u` must have final bit `true`. -/
theorem subexprLast_eq_true_of_not_bruhatLE {Q : List B} {v u w : W} {s : B}
    (hQred : cs.IsReduced Q) (hQprod : cs.wordProd Q = w * cs.simple s)
    (hvu : cs.BruhatLE v u) (hnot : ¬ cs.BruhatLE v (w * cs.simple s))
    {σ : Fin (Q ++ [s]).length → Bool} (hσ : cs.subexprProd (Q ++ [s]) σ = u) :
    subexprLast σ = true := by
  cases hl : subexprLast σ with
  | true => rfl
  | false =>
    have hinit : cs.subexprProd Q (subexprInit σ) = u :=
      (cs.subexprProd_of_subexprLast_eq_false hl).symm.trans hσ
    exact absurd (hvu.trans (hinit ▸ hQprod ▸
      cs.bruhatLE_subexprProd_wordProd_of_isReduced hQred (subexprInit σ))) hnot

private lemma exists_reduced_subexpr_last_true {Q : List B} {v w : W} {s : B}
    (hred : cs.IsReduced (Q ++ [s])) (hw : cs.wordProd (Q ++ [s]) = w)
    (hvw : cs.BruhatLE v w) (hvs : cs.IsRightDescent v s) :
    ∃ σ : Fin Q.length → Bool,
      cs.IsReduced (subexprWord (Q ++ [s]) (subexprSnoc (s := s) σ true)) ∧
      cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) σ true) = v := by
  have hws := ((cs.isReduced_append_singleton_iff_of_wordProd hw).mp hred).2
  have hvsws := (hvw.mul_simple_of_isRightDescent s hws).bruhatLE_mul_simple
    (cs.isRightDescent_iff_not_isRightDescent_mul.mp hvs)
  obtain ⟨τ, hτsub, hτprod, hτlen⟩ :=
    hvsws.exists_sublist_wordProd_eq_length_eq Q (cs.wordProd_prefix_of_append_singleton hw)
  obtain ⟨σ, hσ⟩ := sublist_iff_exists_subexprWord.mp hτsub
  refine ⟨σ, ?_, ?_⟩
  · rw [subexprWord_append_singleton_true, hσ, IsReduced, cs.wordProd_append,
      cs.wordProd_singleton, hτprod, mul_assoc, cs.simple_mul_simple_self, mul_one,
      List.length_append, List.length_singleton, hτlen]
    exact (cs.isRightDescent_iff.mp hvs).symm
  · rw [cs.subexprProd_append_singleton_true, subexprProd_def, hσ, hτprod, mul_assoc,
      cs.simple_mul_simple_self, mul_one]

private lemma exists_reduced_subexpr_last_false {Q : List B} {v : W} {s : B}
    (hvQ : cs.BruhatLE v (cs.wordProd Q)) :
    ∃ σ : Fin Q.length → Bool,
      cs.IsReduced (subexprWord (Q ++ [s]) (subexprSnoc (s := s) σ false)) ∧
      cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) σ false) = v := by
  obtain ⟨τ, hτsub, hτprod, hτlen⟩ := hvQ.exists_sublist_wordProd_eq_length_eq Q rfl
  obtain ⟨σ, hσ⟩ := sublist_iff_exists_subexprWord.mp hτsub
  exact ⟨σ, by rw [subexprWord_append_singleton_false, hσ, IsReduced, hτprod, hτlen],
    by rw [cs.subexprProd_append_singleton_false, subexprProd_def, hσ, hτprod]⟩

private lemma subexprLast_eq_false_of_not_isRightDescent {Q : List B} {v : W} {s : B}
    (hv : ¬ cs.IsRightDescent v s) {σ : Fin (Q ++ [s]).length → Bool}
    (hred : cs.IsReduced (subexprWord (Q ++ [s]) σ)) (hprod : cs.subexprProd (Q ++ [s]) σ = v) :
    subexprLast σ = false := by
  by_contra hne
  have hl : subexprLast σ = true := by cases h : subexprLast σ <;> simp_all
  rw [subexprWord_of_subexprLast_eq_true hl] at hred
  have hprod' : cs.wordProd (subexprWord Q (subexprInit σ) ++ [s]) = v := by
    rw [← subexprWord_of_subexprLast_eq_true hl, ← subexprProd_def]; exact hprod
  exact hv ((cs.isReduced_append_singleton_iff_of_wordProd hprod').mp hred).2

/-- **Right-step dichotomy for almost magic words**: if `Q ++ [s]` is almost magic for `[v, w]`
with unique reduced subexpression `σ` for `v`, then either `s` is not a right descent of `v` and
`σ` skips `s`, or `s` is a right descent of `v`, `¬ cs.BruhatLE v (w * cs.simple s)`, and `σ`
uses `s`. -/
theorem IsAlmostMagicWord.append_singleton_cases {v w : W} {Q : List B} {s : B}
    (h : cs.IsAlmostMagicWord v w (Q ++ [s]))
    {σ : Fin (Q ++ [s]).length → Bool}
    (hσ : cs.IsReduced (subexprWord (Q ++ [s]) σ) ∧ cs.subexprProd (Q ++ [s]) σ = v) :
    (¬ cs.IsRightDescent v s ∧ subexprLast σ = false) ∨
      (cs.IsRightDescent v s ∧ ¬ cs.BruhatLE v (w * cs.simple s) ∧ subexprLast σ = true) := by
  have hQprod := cs.wordProd_prefix_of_append_singleton h.wordProd_eq
  obtain ⟨σ₀, -, huniq⟩ := h.existsUnique_reduced_subexpr
  by_cases hvs : cs.IsRightDescent v s
  · right
    obtain ⟨τ₁, hτ₁⟩ := cs.exists_reduced_subexpr_last_true h.isReduced h.wordProd_eq
      h.bruhatLE hvs
    have hnot : ¬ cs.BruhatLE v (w * cs.simple s) := fun hvws ↦ by
      obtain ⟨τ₀, hτ₀⟩ := cs.exists_reduced_subexpr_last_false (s := s) (hQprod.symm ▸ hvws)
      have hlast := congrArg subexprLast ((huniq _ hτ₁).trans (huniq _ hτ₀).symm)
      rw [subexprLast_subexprSnoc, subexprLast_subexprSnoc] at hlast
      exact Bool.noConfusion hlast
    exact ⟨hvs, hnot, by rw [(huniq σ hσ).trans (huniq _ hτ₁).symm, subexprLast_subexprSnoc]⟩
  · exact Or.inl ⟨hvs, cs.subexprLast_eq_false_of_not_isRightDescent hvs hσ.1 hσ.2⟩

/-- Prefix descent from an almost magic word `Q ++ [s]` when `s` is not a right descent of `v`. -/
theorem IsAlmostMagicWord.prefix_of_not_isRightDescent {v w : W} {Q : List B} {s : B}
    (h : cs.IsAlmostMagicWord v w (Q ++ [s])) (hv : ¬ cs.IsRightDescent v s) :
    cs.IsAlmostMagicWord v (w * cs.simple s) Q := by
  obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_reduced_subexpr
  have hl := cs.subexprLast_eq_false_of_not_isRightDescent hv hσ.1 hσ.2
  refine ⟨(cs.isReduced_append_singleton_iff.mp h.isReduced).1,
    cs.wordProd_prefix_of_append_singleton h.wordProd_eq, subexprInit σ,
    ⟨subexprWord_of_subexprLast_eq_false hl ▸ hσ.1,
      (cs.subexprProd_of_subexprLast_eq_false hl).symm.trans hσ.2⟩,
    fun τ hτ ↦ by
      simpa using congrArg subexprInit (huniq (subexprSnoc (s := s) τ false) (by simpa using hτ))⟩

/-- Prefix descent from a magic word `Q ++ [s]` when `s` is not a right descent of `v`. -/
theorem IsMagicWord.prefix_of_not_isRightDescent {v w : W} {Q : List B} {s : B}
    (h : cs.IsMagicWord v w (Q ++ [s])) (hv : ¬ cs.IsRightDescent v s) :
    cs.IsMagicWord v (w * cs.simple s) Q ∧ ¬ cs.BruhatLE (v * cs.simple s) (w * cs.simple s) := by
  have hQprod := cs.wordProd_prefix_of_append_singleton h.wordProd_eq
  obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_subexpr
  have hl := cs.subexprLast_eq_false_of_not_isRightDescent hv (h.unique_subexpr_isReduced hσ) hσ
  refine ⟨⟨(cs.isReduced_append_singleton_iff.mp h.isReduced).1, hQprod, subexprInit σ,
    (cs.subexprProd_of_subexprLast_eq_false hl).symm.trans hσ,
    fun τ hτ ↦ by simpa using congrArg subexprInit (huniq (subexprSnoc (s := s) τ false)
      (by simpa using hτ))⟩, fun hvsws ↦ ?_⟩
  obtain ⟨τ, hτsub, hτprod⟩ := hvsws.exists_sublist_wordProd_eq Q hQprod
  obtain ⟨ρ, hρ⟩ := sublist_iff_exists_subexprWord.mp hτsub
  have hρprod : cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) ρ true) = v := by
    rw [cs.subexprProd_append_singleton_true, subexprProd_def, hρ, hτprod, mul_assoc,
      cs.simple_mul_simple_self, mul_one]
  have hlast := congrArg subexprLast (huniq _ hρprod)
  rw [subexprLast_subexprSnoc, hl] at hlast
  exact Bool.noConfusion hlast

/-- **Inductive criterion for almost magic words at a non-descent of `v`**: if `s` is a right
descent of `w` and not a right descent of `v`, then `Q ++ [s]` is almost magic for `[v, w]` if and
only if `Q` is almost magic for `[v, w * cs.simple s]`. -/
theorem isAlmostMagicWord_append_singleton_iff_of_not_isRightDescent
    {v w : W} {Q : List B} {s : B}
    (hw : cs.IsRightDescent w s) (hv : ¬ cs.IsRightDescent v s) :
    cs.IsAlmostMagicWord v w (Q ++ [s]) ↔ cs.IsAlmostMagicWord v (w * cs.simple s) Q := by
  refine ⟨fun h ↦ h.prefix_of_not_isRightDescent cs hv, fun h ↦ ?_⟩
  have hprod := cs.wordProd_append_singleton_eq h.wordProd_eq
  obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_reduced_subexpr
  refine ⟨(cs.isReduced_append_singleton_iff_of_wordProd hprod).mpr ⟨h.isReduced, hw⟩,
    hprod, subexprSnoc (s := s) σ false, by simpa using hσ, fun τ hτ ↦ ?_⟩
  have hl := cs.subexprLast_eq_false_of_not_isRightDescent hv hτ.1 hτ.2
  have hi := huniq (subexprInit τ)
    ⟨subexprWord_of_subexprLast_eq_false hl ▸ hτ.1,
      (cs.subexprProd_of_subexprLast_eq_false hl).symm.trans hτ.2⟩
  rw [← subexprSnoc_subexprInit_subexprLast τ, hl, hi]

/-- **Sharp inductive criterion for magic words at a non-descent of `v`**: if `s` is a right
descent of `w` and not a right descent of `v`, then `Q ++ [s]` is magic for `[v, w]` iff
`Q` is magic for `[v, w * cs.simple s]` and `¬ cs.BruhatLE (v * cs.simple s) (w * cs.simple s)`. -/
theorem isMagicWord_append_singleton_iff_of_not_isRightDescent
    {v w : W} {Q : List B} {s : B}
    (hw : cs.IsRightDescent w s) (hv : ¬ cs.IsRightDescent v s) :
    cs.IsMagicWord v w (Q ++ [s]) ↔
      cs.IsMagicWord v (w * cs.simple s) Q ∧
        ¬ cs.BruhatLE (v * cs.simple s) (w * cs.simple s) := by
  refine ⟨fun h ↦ h.prefix_of_not_isRightDescent cs hv, fun ⟨h, hnot⟩ ↦ ?_⟩
  have hprod := cs.wordProd_append_singleton_eq h.wordProd_eq
  obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_subexpr
  refine ⟨(cs.isReduced_append_singleton_iff_of_wordProd hprod).mpr ⟨h.isReduced, hw⟩,
    hprod, subexprSnoc (s := s) σ false, by simpa using hσ, fun τ hτ ↦ ?_⟩
  change cs.subexprProd (Q ++ [s]) τ = v at hτ
  cases hl : subexprLast τ with
  | false =>
    have hi := huniq (subexprInit τ) ((cs.subexprProd_of_subexprLast_eq_false hl).symm.trans hτ)
    rw [← subexprSnoc_subexprInit_subexprLast τ, hl, hi]
  | true =>
    have hinit := cs.eq_mul_simple ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hτ)
    exact absurd (hinit ▸ h.wordProd_eq ▸
      cs.bruhatLE_subexprProd_wordProd_of_isReduced h.isReduced (subexprInit τ)) hnot

/-- **Interval right-descent criterion**: for a right descent `s` of `w`, every element of the
Bruhat interval `[v, w]` has `s` as a right descent iff `¬ cs.BruhatLE v (w * cs.simple s)`. -/
theorem forall_isRightDescent_of_bruhatLE_iff {v w : W} {s : B} (hw : cs.IsRightDescent w s) :
    (∀ u : W, cs.BruhatLE v u → cs.BruhatLE u w → cs.IsRightDescent u s) ↔
      ¬ cs.BruhatLE v (w * cs.simple s) := by
  refine ⟨fun hall hvws ↦ ?_, fun hnot u hvu huw ↦ ?_⟩
  · have hd := hall (w * cs.simple s) hvws
      (cs.bruhatStep_mul_simple_of_isRightDescent s hw).bruhatLE
    exact (cs.isRightDescent_mul_simple_iff.mp hd) hw
  · by_contra hu; exact hnot (hvu.trans (huw.bruhatLE_mul_simple hu))

private lemma bruhatPartialOrder_le_iff {x y : W} :
    @LE.le W cs.bruhatPartialOrder.toLE x y ↔ cs.BruhatLE x y := by
  rw [show (@LE.le W cs.bruhatPartialOrder.toLE x y) = cs.bruhatPartialOrder.le x y from rfl,
    cs.bruhatPartialOrder_le]

private lemma mem_Icc_bruhat_iff {a b x : W} :
    (let _ : PartialOrder W := cs.bruhatPartialOrder; x ∈ Set.Icc a b) ↔
      cs.BruhatLE a x ∧ cs.BruhatLE x b := by
  let _ : PartialOrder W := cs.bruhatPartialOrder
  simp only [Set.mem_Icc, cs.bruhatPartialOrder_le_iff]

/-- Right multiplication by a common descent `s` preserves Bruhat order on `[v, w]` when
`¬ cs.BruhatLE v (w * cs.simple s)`, inducing an order isomorphism
`Set.Icc v w ≃o Set.Icc (v * cs.simple s) (w * cs.simple s)`. -/
def bruhatIntervalOrderIsoMulSimple {v w : W} {s : B}
    (hw : cs.IsRightDescent w s) (hv : cs.IsRightDescent v s)
    (hnot : ¬ cs.BruhatLE v (w * cs.simple s)) :
    let _ : PartialOrder W := cs.bruhatPartialOrder
    Set.Icc v w ≃o Set.Icc (v * cs.simple s) (w * cs.simple s) := by
  let _ : PartialOrder W := cs.bruhatPartialOrder
  have hall := (cs.forall_isRightDescent_of_bruhatLE_iff (v := v) hw).mpr hnot
  have hws_not := cs.isRightDescent_iff_not_isRightDescent_mul.mp hw
  have hvs_not := cs.isRightDescent_iff_not_isRightDescent_mul.mp hv
  refine
    { toFun := fun u ↦ ⟨u.1 * cs.simple s, cs.mem_Icc_bruhat_iff.mpr <| by
        obtain ⟨hvu, huw⟩ := cs.mem_Icc_bruhat_iff.mp u.2
        have hus := hall u.1 hvu huw
        exact ⟨(hvu.mul_simple_of_isRightDescent s hus).bruhatLE_mul_simple hvs_not,
          (huw.mul_simple_of_isRightDescent s hw).bruhatLE_mul_simple
            (cs.isRightDescent_iff_not_isRightDescent_mul.mp hus)⟩⟩
      invFun := fun x ↦ ⟨x.1 * cs.simple s, cs.mem_Icc_bruhat_iff.mpr <| by
        obtain ⟨hvx, hxw⟩ := cs.mem_Icc_bruhat_iff.mp x.2
        have hxs : ¬ cs.IsRightDescent x.1 s := fun hxs ↦ by
          have hvx' : cs.BruhatLE v x.1 := by
            simpa [mul_assoc, cs.simple_mul_simple_self] using
              hvx.mul_simple_of_isRightDescent s hxs
          exact hnot (hvx'.trans hxw)
        exact ⟨by simpa [mul_assoc, cs.simple_mul_simple_self] using
            hvx.mul_simple_of_not_isRightDescent s hxs,
          by simpa [mul_assoc, cs.simple_mul_simple_self] using
            hxw.mul_simple_of_not_isRightDescent s hws_not⟩⟩
      left_inv := fun u ↦ Subtype.ext (by simp [mul_assoc, cs.simple_mul_simple_self])
      right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc, cs.simple_mul_simple_self])
      map_rel_iff' := fun {a b} ↦ ?_ }
  change @LE.le W cs.bruhatPartialOrder.toLE (a.1 * cs.simple s) (b.1 * cs.simple s) ↔
    @LE.le W cs.bruhatPartialOrder.toLE a.1 b.1
  rw [cs.bruhatPartialOrder_le_iff, cs.bruhatPartialOrder_le_iff]
  have has := hall a.1 (cs.mem_Icc_bruhat_iff.mp a.2).1 (cs.mem_Icc_bruhat_iff.mp a.2).2
  have hbs := hall b.1 (cs.mem_Icc_bruhat_iff.mp b.2).1 (cs.mem_Icc_bruhat_iff.mp b.2).2
  exact ⟨fun hab ↦ by
      simpa [mul_assoc, cs.simple_mul_simple_self] using
        hab.mul_simple_of_not_isRightDescent s
          (cs.isRightDescent_iff_not_isRightDescent_mul.mp hbs),
    fun hab ↦ (hab.mul_simple_of_isRightDescent s hbs).bruhatLE_mul_simple
      (cs.isRightDescent_iff_not_isRightDescent_mul.mp has)⟩

/-- Evaluation formula for `bruhatIntervalOrderIsoMulSimple`. -/
@[simp]
theorem bruhatIntervalOrderIsoMulSimple_apply {v w : W} {s : B}
    (hw : cs.IsRightDescent w s) (hv : cs.IsRightDescent v s)
    (hnot : ¬ cs.BruhatLE v (w * cs.simple s))
    (u : let _ : PartialOrder W := cs.bruhatPartialOrder; Set.Icc v w) :
    (cs.bruhatIntervalOrderIsoMulSimple hw hv hnot u : W) = u.1 * cs.simple s := by rfl

/-- Inverse evaluation formula for `bruhatIntervalOrderIsoMulSimple`. -/
@[simp]
theorem bruhatIntervalOrderIsoMulSimple_symm_apply {v w : W} {s : B}
    (hw : cs.IsRightDescent w s) (hv : cs.IsRightDescent v s)
    (hnot : ¬ cs.BruhatLE v (w * cs.simple s))
    (x : let _ : PartialOrder W := cs.bruhatPartialOrder;
      Set.Icc (v * cs.simple s) (w * cs.simple s)) :
    let _ : PartialOrder W := cs.bruhatPartialOrder
    ((cs.bruhatIntervalOrderIsoMulSimple hw hv hnot).symm x : W) = x.1 * cs.simple s := by rfl

/-- **Inductive criterion for magic words at a common descent `s`**: if `s` is a right descent of
`w` with `¬ cs.BruhatLE v (w * cs.simple s)`, then `Q ++ [s]` is magic for `[v, w]` iff `Q` is
magic for `[v * cs.simple s, w * cs.simple s]`. -/
theorem isMagicWord_append_singleton_iff_of_isRightDescent
    {v w : W} {Q : List B} {s : B}
    (hw : cs.IsRightDescent w s) (hnot : ¬ cs.BruhatLE v (w * cs.simple s)) :
    cs.IsMagicWord v w (Q ++ [s]) ↔
      cs.IsMagicWord (v * cs.simple s) (w * cs.simple s) Q := by
  constructor
  · intro h
    have hQred := (cs.isReduced_append_singleton_iff.mp h.isReduced).1
    have hQprod := cs.wordProd_prefix_of_append_singleton h.wordProd_eq
    obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_subexpr
    have hl := cs.subexprLast_eq_true_of_not_bruhatLE hQred hQprod (cs.bruhatLE_refl v) hnot hσ
    refine ⟨hQred, hQprod, subexprInit σ,
      cs.eq_mul_simple ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hσ), fun τ hτ ↦ ?_⟩
    have hτ' : cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) τ true) = v := by
      rw [cs.subexprProd_append_singleton_true, hτ, mul_assoc, cs.simple_mul_simple_self, mul_one]
    simpa using congrArg subexprInit (huniq _ hτ')
  · intro h
    have hprod := cs.wordProd_append_singleton_eq h.wordProd_eq
    obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_subexpr
    refine ⟨(cs.isReduced_append_singleton_iff_of_wordProd hprod).mpr ⟨h.isReduced, hw⟩,
      hprod, subexprSnoc (s := s) σ true, ?_, fun τ hτ ↦ ?_⟩
    · change cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) σ true) = v
      rw [cs.subexprProd_append_singleton_true, hσ, mul_assoc, cs.simple_mul_simple_self, mul_one]
    · change cs.subexprProd (Q ++ [s]) τ = v at hτ
      have hl := cs.subexprLast_eq_true_of_not_bruhatLE h.isReduced h.wordProd_eq
        (cs.bruhatLE_refl v) hnot hτ
      have hi := huniq (subexprInit τ)
        (cs.eq_mul_simple ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hτ))
      rw [← subexprSnoc_subexprInit_subexprLast τ, hl, hi]

/-- **Inductive criterion for almost magic words at a common descent `s`**: if `s` is a right
descent of both `v` and `w` with `¬ cs.BruhatLE v (w * cs.simple s)`, then `Q ++ [s]` is almost
magic for `[v, w]` iff `Q` is almost magic for `[v * cs.simple s, w * cs.simple s]`. -/
theorem isAlmostMagicWord_append_singleton_iff_of_isRightDescent
    {v w : W} {Q : List B} {s : B}
    (hw : cs.IsRightDescent w s) (hv : cs.IsRightDescent v s)
    (hnot : ¬ cs.BruhatLE v (w * cs.simple s)) :
    cs.IsAlmostMagicWord v w (Q ++ [s]) ↔
      cs.IsAlmostMagicWord (v * cs.simple s) (w * cs.simple s) Q := by
  have hvs_not := cs.isRightDescent_iff_not_isRightDescent_mul.mp hv
  have hlift : ∀ τ : Fin Q.length → Bool,
      cs.IsReduced (subexprWord Q τ) ∧ cs.subexprProd Q τ = v * cs.simple s →
      cs.IsReduced (subexprWord (Q ++ [s]) (subexprSnoc (s := s) τ true)) ∧
        cs.subexprProd (Q ++ [s]) (subexprSnoc (s := s) τ true) = v := fun τ hτ ↦
    ⟨by rw [subexprWord_append_singleton_true, cs.isReduced_append_singleton_iff]
        exact ⟨hτ.1, by rw [← subexprProd_def, hτ.2]; exact hvs_not⟩,
      by rw [cs.subexprProd_append_singleton_true, hτ.2, mul_assoc,
        cs.simple_mul_simple_self, mul_one]⟩
  constructor
  · intro h
    obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_reduced_subexpr
    have hl : subexprLast σ = true :=
      (h.append_singleton_cases cs hσ).elim (fun hvn ↦ absurd hv hvn.1) fun h2 ↦ h2.2.2
    refine ⟨(cs.isReduced_append_singleton_iff.mp h.isReduced).1,
      cs.wordProd_prefix_of_append_singleton h.wordProd_eq, subexprInit σ,
      ⟨(cs.isReduced_append_singleton_iff.mp (subexprWord_of_subexprLast_eq_true hl ▸ hσ.1)).1,
        cs.eq_mul_simple ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hσ.2)⟩,
      fun τ hτ ↦ by simpa using congrArg subexprInit (huniq _ (hlift τ hτ))⟩
  · intro h
    have hprod := cs.wordProd_append_singleton_eq h.wordProd_eq
    obtain ⟨σ, hσ, huniq⟩ := h.existsUnique_reduced_subexpr
    refine ⟨(cs.isReduced_append_singleton_iff_of_wordProd hprod).mpr ⟨h.isReduced, hw⟩,
      hprod, subexprSnoc (s := s) σ true, hlift σ hσ, fun τ hτ ↦ ?_⟩
    change cs.IsReduced (subexprWord (Q ++ [s]) τ) ∧ cs.subexprProd (Q ++ [s]) τ = v at hτ
    have hl := cs.subexprLast_eq_true_of_not_bruhatLE h.isReduced h.wordProd_eq
      (cs.bruhatLE_refl v) hnot hτ.2
    have hi := huniq (subexprInit τ)
      ⟨(cs.isReduced_append_singleton_iff.mp (subexprWord_of_subexprLast_eq_true hl ▸ hτ.1)).1,
        cs.eq_mul_simple ((cs.subexprProd_of_subexprLast_eq_true hl).symm.trans hτ.2)⟩
    rw [← subexprSnoc_subexprInit_subexprLast τ, hl, hi]

/-- Prefix descent from an almost magic word `Q ++ [s]` when `s` is a right descent of `v`. -/
theorem IsAlmostMagicWord.prefix_of_isRightDescent {v w : W} {Q : List B} {s : B}
    (h : cs.IsAlmostMagicWord v w (Q ++ [s])) (hv : cs.IsRightDescent v s) :
    ¬ cs.BruhatLE v (w * cs.simple s) ∧
      cs.IsAlmostMagicWord (v * cs.simple s) (w * cs.simple s) Q := by
  obtain ⟨σ, hσ, -⟩ := h.existsUnique_reduced_subexpr
  have hnot := (h.append_singleton_cases cs hσ).elim (fun hvn ↦ absurd hv hvn.1) fun h2 ↦ h2.2.1
  have hws := ((cs.isReduced_append_singleton_iff_of_wordProd h.wordProd_eq).mp h.isReduced).2
  exact ⟨hnot, (cs.isAlmostMagicWord_append_singleton_iff_of_isRightDescent hws hv hnot).mp h⟩

/-- Prefix descent from a magic word `Q ++ [s]` when `s` is a right descent of `v`. -/
theorem IsMagicWord.prefix_of_isRightDescent {v w : W} {Q : List B} {s : B}
    (h : cs.IsMagicWord v w (Q ++ [s])) (hv : cs.IsRightDescent v s) :
    ¬ cs.BruhatLE v (w * cs.simple s) ∧
      cs.IsMagicWord (v * cs.simple s) (w * cs.simple s) Q := by
  have hnot := (h.isAlmostMagicWord.prefix_of_isRightDescent cs hv).1
  have hws := ((cs.isReduced_append_singleton_iff_of_wordProd h.wordProd_eq).mp h.isReduced).2
  exact ⟨hnot, (cs.isMagicWord_append_singleton_iff_of_isRightDescent hws hnot).mp h⟩

end RightStep

end CoxeterSystem
