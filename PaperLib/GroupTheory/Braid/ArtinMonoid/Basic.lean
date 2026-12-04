module

public import PaperLib.GroupTheory.Braid.ArtinMonoid.Defs

import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Word Reversal, System Rigidity, Matsumoto Sections, and Simple Elements in Artin–Tits Monoids

Building on `PaperLib.GroupTheory.Braid.ArtinMonoid.Defs`, this module develops the word-reversal
anti-automorphism `ArtinMonoid.reverseSymm` and `ArtinMonoid.reverseOp` (with left/right
divisibility duality), reindexing isomorphisms `ArtinMonoid.reindexEquiv` and monoid system
rigidity (`ArtinMonoid.monoidSystemIso_range_gen_iff`), Matsumoto's positive braid section
`ArtinMonoid.simpleLift : W → ArtinMonoid M`, and the divisor-closed set
`ArtinMonoid.SimpleElements` with length, cancellation, and Coxeter descent divisibility criteria,
accompanied by concrete rank-two witnesses of type $A_2$.

## Main declarations

- `TauCeti.ArtinMonoid.reverseSymm`, `TauCeti.ArtinMonoid.reverseOp`,
  `TauCeti.ArtinMonoid.leftDvd_reverseSymm_iff`, `TauCeti.ArtinMonoid.rightDvd_reverseSymm_iff`:
  word-reversal involution and bundled anti-automorphism with left/right divisibility duality.
- `TauCeti.ArtinMonoid.symm_matrix_eq_of_equiv`, `TauCeti.ArtinMonoid.reindexEquiv`,
  `TauCeti.ArtinMonoid.isMonoidSystemIso_reindexEquiv`,
  `TauCeti.ArtinMonoid.monoidSystemIso_range_gen_iff`: reindexing isomorphism and monoid system
  isomorphism rigidity.
- `TauCeti.ArtinMonoid.simpleLift`, `TauCeti.ArtinMonoid.SimpleElements`,
  `TauCeti.ArtinMonoid.simpleLift_mul_iff_length_add`,
  `TauCeti.ArtinMonoid.mem_simpleElements_iff_wordLen_eq`,
  `TauCeti.ArtinMonoid.mem_simpleElements_of_leftDvd`,
  `TauCeti.ArtinMonoid.mem_simpleElements_of_rightDvd`,
  `TauCeti.ArtinMonoid.gen_leftDvd_simpleLift_iff`,
  `TauCeti.ArtinMonoid.gen_rightDvd_simpleLift_iff`: Matsumoto's positive braid section, the set of
  simple elements, length-additivity multiplicativity, divisor closure, and Coxeter descent
  divisibility criteria, accompanied by concrete rank-two witnesses of type $A_2$.
-/

@[expose] public section

namespace TauCeti

section WordReversal

namespace ArtinMonoid

variable {B W : Type*} [Group W]

private lemma isBraidMove_reverse {M : CoxeterMatrix B} {u v : List B}
    (h : CoxeterSystem.IsBraidMove M u v) : CoxeterSystem.IsBraidMove M u.reverse v.reverse := by
  cases h with
  | mk pre suf i j =>
    simp only [List.append_assoc, List.reverse_append, CoxeterSystem.braidWord,
      reverse_alternatingWord, M.symmetric j i]
    by_cases hev : Even (M i j)
    · simpa only [hev, ↓reduceIte, List.append_assoc, CoxeterSystem.braidWord,
        M.symmetric j i] using CoxeterSystem.IsBraidMove.mk (M := M) suf.reverse pre.reverse j i
    · simpa only [hev, ↓reduceIte, List.append_assoc, CoxeterSystem.braidWord,
        M.symmetric j i] using CoxeterSystem.IsBraidMove.mk (M := M) suf.reverse pre.reverse i j

/-- Reversing two braid-equivalent words produces braid-equivalent words. -/
theorem braidEquivalent_reverse {M : CoxeterMatrix B} {u v : List B}
    (h : CoxeterSystem.BraidEquivalent M u v) :
    CoxeterSystem.BraidEquivalent M u.reverse v.reverse :=
  h.induction_on (P := fun a b ↦ CoxeterSystem.BraidEquivalent M a.reverse b.reverse)
    (fun hm ↦ CoxeterSystem.BraidEquivalent.of_isBraidMove (isBraidMove_reverse hm))
    (fun _ ↦ CoxeterSystem.BraidEquivalent.refl _)
    (fun hab ↦ hab.symm) (fun hab hbc ↦ hab.trans hbc)

/-- Two words over `B` are braid equivalent if and only if their reversals are braid equivalent. -/
@[simp, grind =]
theorem braidEquivalent_reverse_iff {M : CoxeterMatrix B} {u v : List B} :
    CoxeterSystem.BraidEquivalent M u.reverse v.reverse ↔ CoxeterSystem.BraidEquivalent M u v :=
  ⟨fun h ↦ by simpa only [List.reverse_reverse] using braidEquivalent_reverse h,
    braidEquivalent_reverse⟩

/-- The word-reversal involution on `ArtinMonoid M`, sending `ofWord M w` to
`ofWord M w.reverse`. -/
def reverseSymm (M : CoxeterMatrix B) (x : ArtinMonoid M) : ArtinMonoid M :=
  Quotient.lift (fun w ↦ ofWord M w.reverse)
    (fun _ _ h ↦ ofWord_eq_iff.mpr (braidEquivalent_reverse h)) x

/-- Definitional formula for `reverseSymm M` via `Quotient.lift`. -/
theorem reverseSymm_def (M : CoxeterMatrix B) (x : ArtinMonoid M) :
    reverseSymm M x = Quotient.lift (fun w ↦ ofWord M w.reverse)
      (fun _ _ h ↦ ofWord_eq_iff.mpr (braidEquivalent_reverse h)) x := rfl

/-- Evaluating `reverseSymm M` on a word `ofWord M w` reverses the list `w`. -/
@[simp, grind =] theorem reverseSymm_ofWord (M : CoxeterMatrix B) (w : List B) :
    reverseSymm M (ofWord M w) = ofWord M w.reverse := rfl

/-- Word reversal fixes the identity element `1` in `ArtinMonoid M`. -/
@[simp, grind =] theorem reverseSymm_one (M : CoxeterMatrix B) : reverseSymm M 1 = 1 := rfl

/-- Word reversal fixes every standard generator `gen M i`. -/
@[simp, grind =] theorem reverseSymm_gen (M : CoxeterMatrix B) (i : B) :
    reverseSymm M (gen M i) = gen M i := rfl

/-- Word reversal reverses the order of multiplication in `ArtinMonoid M`. -/
@[simp, grind =]
theorem reverseSymm_mul {M : CoxeterMatrix B} (x y : ArtinMonoid M) :
    reverseSymm M (x * y) = reverseSymm M y * reverseSymm M x := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact congrArg (ofWord M) List.reverse_append

/-- Word reversal commutes with natural-number powers in `ArtinMonoid M`. -/
@[simp, grind =]
theorem reverseSymm_pow {M : CoxeterMatrix B} (x : ArtinMonoid M) (n : ℕ) :
    reverseSymm M (x ^ n) = reverseSymm M x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, reverseSymm_mul, ih, pow_succ']

/-- Word reversal on `ArtinMonoid M` is an involution. -/
@[simp, grind =]
theorem reverseSymm_reverseSymm {M : CoxeterMatrix B} (x : ArtinMonoid M) :
    reverseSymm M (reverseSymm M x) = x := by
  induction x using Quotient.ind; exact congrArg (ofWord M) (List.reverse_reverse _)

/-- `reverseSymm M` is involutive on `ArtinMonoid M`. -/
theorem reverseSymm_involutive (M : CoxeterMatrix B) : Function.Involutive (reverseSymm M) :=
  reverseSymm_reverseSymm

/-- `reverseSymm M` is injective on `ArtinMonoid M`. -/
theorem reverseSymm_injective (M : CoxeterMatrix B) : Function.Injective (reverseSymm M) :=
  (reverseSymm_involutive M).injective

/-- Two positive braids have equal reversals if and only if they are equal. -/
@[simp, grind =] theorem reverseSymm_inj {M : CoxeterMatrix B} {x y : ArtinMonoid M} :
    reverseSymm M x = reverseSymm M y ↔ x = y := (reverseSymm_injective M).eq_iff

/-- Word reversal preserves the positive word length `wordLen M`. -/
@[simp, grind =]
theorem wordLen_reverseSymm {M : CoxeterMatrix B} (x : ArtinMonoid M) :
    wordLen M (reverseSymm M x) = wordLen M x := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  rw [reverseSymm_ofWord, wordLen_ofWord, wordLen_ofWord, List.length_reverse]

/-- The bundled word-reversal anti-automorphism `ArtinMonoid M ≃* (ArtinMonoid M)ᵐᵒᵖ`. -/
def reverseOp (M : CoxeterMatrix B) : ArtinMonoid M ≃* (ArtinMonoid M)ᵐᵒᵖ where
  toFun x := MulOpposite.op (reverseSymm M x)
  invFun y := reverseSymm M (MulOpposite.unop y)
  left_inv := reverseSymm_reverseSymm
  right_inv y := MulOpposite.unop_injective (reverseSymm_reverseSymm (MulOpposite.unop y))
  map_mul' x y := MulOpposite.unop_injective (reverseSymm_mul x y)

/-- Evaluating `reverseOp M` applies `reverseSymm M` and wraps in `MulOpposite.op`. -/
@[simp, grind =] theorem reverseOp_apply (M : CoxeterMatrix B) (x : ArtinMonoid M) :
    reverseOp M x = MulOpposite.op (reverseSymm M x) := rfl

/-- Evaluating `(reverseOp M).symm` unwraps `MulOpposite.unop` and applies `reverseSymm M`. -/
@[simp, grind =] theorem reverseOp_symm_apply (M : CoxeterMatrix B) (y : (ArtinMonoid M)ᵐᵒᵖ) :
    (reverseOp M).symm y = reverseSymm M (MulOpposite.unop y) := rfl

/-- Word reversal exchanges left divisibility and right divisibility:
`reverseSymm M x` left-divides `reverseSymm M y` if and only if `x` right-divides `y`. -/
@[grind =]
theorem leftDvd_reverseSymm_iff {M : CoxeterMatrix B} {x y : ArtinMonoid M} :
    Monoid.LeftDvd (reverseSymm M x) (reverseSymm M y) ↔ Monoid.RightDvd y x := by
  rw [Monoid.leftDvd_iff, Monoid.rightDvd_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨reverseSymm M z, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨reverseSymm M z, ?_⟩⟩
  · apply reverseSymm_injective M; rw [reverseSymm_mul, reverseSymm_reverseSymm, hz]
  · rw [hz, reverseSymm_mul]

/-- Word reversal exchanges right divisibility and left divisibility. -/
@[grind =]
theorem rightDvd_reverseSymm_iff {M : CoxeterMatrix B} {x y : ArtinMonoid M} :
    Monoid.RightDvd (reverseSymm M x) (reverseSymm M y) ↔ Monoid.LeftDvd y x := by
  rw [← leftDvd_reverseSymm_iff, reverseSymm_reverseSymm, reverseSymm_reverseSymm]

/-- Under `toCoxeterGroup cs`, word reversal corresponds to group inversion in `W`. -/
@[simp, grind =]
theorem toCoxeterGroup_reverseSymm {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) : toCoxeterGroup cs (reverseSymm M x) = (toCoxeterGroup cs x)⁻¹ := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  rw [reverseSymm_ofWord, toCoxeterGroup_ofWord, toCoxeterGroup_ofWord, cs.wordProd_reverse]

end ArtinMonoid

end WordReversal

section ReindexAndSystemIso

namespace ArtinMonoid

variable {B B' B'' : Type*}

/-- Reindexing standard generators along a map `f : B → B'` preserving Coxeter matrix entries
preserves the defining `CoxeterSystem.braidWord` relations. -/
theorem prod_map_gen_braidWord_reindex {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (f : B → B') (hf : ∀ i j, M' (f i) (f j) = M i j) (i j : B) :
    ((CoxeterSystem.braidWord M i j).map (fun k ↦ gen M' (f k))).prod =
      ((CoxeterSystem.braidWord M j i).map (fun k ↦ gen M' (f k))).prod := by
  rw [prod_map_braidWord_eq_iff_alternatingProd, ← hf i j]
  exact alternatingProd_gen_eq M' (f i) (f j)

/-- Pulling back a Coxeter matrix equivalence hypothesis `∀ i j, M' (e i) (e j) = M i j` along
`e.symm` yields `M (e.symm i') (e.symm j') = M' i' j'`. -/
theorem symm_matrix_eq_of_equiv {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (e : B ≃ B') (he : ∀ i j, M' (e i) (e j) = M i j) (i' j' : B') :
    M (e.symm i') (e.symm j') = M' i' j' := by
  simpa only [Equiv.apply_symm_apply] using (he (e.symm i') (e.symm j')).symm

/-- Canonical multiplicative isomorphism `ArtinMonoid M ≃* ArtinMonoid M'` induced by a bijection
`e : B ≃ B'` preserving Coxeter matrix entries (`∀ i j, M' (e i) (e j) = M i j`). -/
def reindexEquiv {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (e : B ≃ B') (he : ∀ i j, M' (e i) (e j) = M i j) : ArtinMonoid M ≃* ArtinMonoid M' where
  toFun := lift M (fun i ↦ gen M' (e i)) (prod_map_gen_braidWord_reindex e he)
  invFun := lift M' (fun i' ↦ gen M (e.symm i'))
    (prod_map_gen_braidWord_reindex e.symm (symm_matrix_eq_of_equiv e he))
  left_inv x := DFunLike.congr_fun (hom_ext
    (φ := (lift M' (fun i' ↦ gen M (e.symm i'))
      (prod_map_gen_braidWord_reindex e.symm (symm_matrix_eq_of_equiv e he))).comp
      (lift M (fun i ↦ gen M' (e i)) (prod_map_gen_braidWord_reindex e he)))
    (ψ := MonoidHom.id (ArtinMonoid M)) fun i ↦ by simp) x
  right_inv x' := DFunLike.congr_fun (hom_ext
    (φ := (lift M (fun i ↦ gen M' (e i)) (prod_map_gen_braidWord_reindex e he)).comp
      (lift M' (fun i' ↦ gen M (e.symm i'))
        (prod_map_gen_braidWord_reindex e.symm (symm_matrix_eq_of_equiv e he))))
    (ψ := MonoidHom.id (ArtinMonoid M')) fun i' ↦ by simp) x'
  map_mul' := map_mul _

/-- `reindexEquiv e he` maps each standard generator `gen M i` to `gen M' (e i)`. -/
@[simp, grind =]
theorem reindexEquiv_gen {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (e : B ≃ B') (he : ∀ i j, M' (e i) (e j) = M i j) (i : B) :
    reindexEquiv e he (gen M i) = gen M' (e i) :=
  lift_gen M (fun k ↦ gen M' (e k)) (prod_map_gen_braidWord_reindex e he) i

/-- `reindexEquiv e he` maps a positive word `ofWord M w` to `ofWord M' (w.map e)`. -/
@[simp, grind =]
theorem reindexEquiv_ofWord {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (e : B ≃ B') (he : ∀ i j, M' (e i) (e j) = M i j) (w : List B) :
    reindexEquiv e he (ofWord M w) = ofWord M' (w.map e) := by
  induction w with
  | nil => exact map_one (reindexEquiv e he)
  | cons i w ih =>
    rw [ofWord_cons, map_mul, reindexEquiv_gen, ih, List.map_cons, ofWord_cons]

/-- The inverse of `reindexEquiv e he` is `reindexEquiv` along `e.symm`. -/
@[simp, grind =]
theorem reindexEquiv_symm {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (e : B ≃ B') (he : ∀ i j, M' (e i) (e j) = M i j) :
    (reindexEquiv e he).symm = reindexEquiv e.symm (symm_matrix_eq_of_equiv e he) := rfl

/-- Reindexing along `Equiv.refl B` yields the identity isomorphism `MulEquiv.refl`. -/
@[simp]
theorem reindexEquiv_refl (M : CoxeterMatrix B) :
    reindexEquiv (Equiv.refl B) (fun _ _ ↦ rfl : ∀ i j, M i j = M i j) =
      MulEquiv.refl (ArtinMonoid M) :=
  MulEquiv.toMonoidHom_injective <| hom_ext fun i ↦ by
    simpa using reindexEquiv_gen (Equiv.refl B) (fun _ _ ↦ rfl : ∀ i j, M i j = M i j) i

/-- Composing `reindexEquiv` along `e₁` and `e₂` agrees with `reindexEquiv` along `e₁.trans e₂`. -/
theorem reindexEquiv_trans {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} {M'' : CoxeterMatrix B''}
    (e₁ : B ≃ B') (he₁ : ∀ i j, M' (e₁ i) (e₁ j) = M i j)
    (e₂ : B' ≃ B'') (he₂ : ∀ i' j', M'' (e₂ i') (e₂ j') = M' i' j') :
    (reindexEquiv e₁ he₁).trans (reindexEquiv e₂ he₂) =
      reindexEquiv (e₁.trans e₂) (fun i j ↦ (he₂ (e₁ i) (e₁ j)).trans (he₁ i j)) :=
  MulEquiv.toMonoidHom_injective <| hom_ext fun i ↦ by
    simpa [reindexEquiv_gen] using
      (reindexEquiv_gen (e₁.trans e₂) (fun i j ↦ (he₂ (e₁ i) (e₁ j)).trans (he₁ i j)) i).symm

/-- `reindexEquiv` preserves the positive word length `wordLen`. -/
@[simp, grind =]
theorem wordLen_reindexEquiv {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (e : B ≃ B') (he : ∀ i j, M' (e i) (e j) = M i j) (x : ArtinMonoid M) :
    wordLen M' (reindexEquiv e he x) = wordLen M x := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  rw [reindexEquiv_ofWord, wordLen_ofWord, wordLen_ofWord, List.length_map]

/-- `reindexEquiv` commutes with word reversal `reverseSymm`. -/
theorem reverseSymm_reindexEquiv {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (e : B ≃ B') (he : ∀ i j, M' (e i) (e j) = M i j) (x : ArtinMonoid M) :
    reverseSymm M' (reindexEquiv e he x) = reindexEquiv e he (reverseSymm M x) := by
  obtain ⟨w, rfl⟩ := ofWord_surjective M x
  rw [reindexEquiv_ofWord, reverseSymm_ofWord, reverseSymm_ofWord, reindexEquiv_ofWord,
    List.map_reverse]

/-- `reindexEquiv e he` is a generator-preserving monoid system isomorphism between
`(ArtinMonoid M, Set.range (gen M))` and `(ArtinMonoid M', Set.range (gen M'))`. -/
theorem isMonoidSystemIso_reindexEquiv {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (e : B ≃ B') (he : ∀ i j, M' (e i) (e j) = M i j) :
    Monoid.IsMonoidSystemIso (Set.range (gen M)) (Set.range (gen M')) (reindexEquiv e he) := by
  rw [Monoid.isMonoidSystemIso_iff]; ext y
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, reindexEquiv_gen]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i', hi'⟩ ↦ ⟨e.symm i', by simpa using hi'⟩⟩

private lemma dvd_matrix_of_hom_gen_eq {M : CoxeterMatrix B} {M' : CoxeterMatrix B'}
    (φ : ArtinMonoid M →* ArtinMonoid M') (f : B → B')
    (hf : ∀ i : B, φ (gen M i) = gen M' (f i)) (i j : B) :
    M' (f i) (f j) ∣ M i j := by
  have hrel := congrArg ((toCoxeterGroup M'.toCoxeterSystem).comp φ) (alternatingProd_gen_eq M i j)
  rw [MonoidHom.map_alternatingProd, MonoidHom.map_alternatingProd] at hrel
  simp only [MonoidHom.comp_apply, hf, toCoxeterGroup_gen] at hrel
  have hword : M'.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord (f i) (f j) (M i j)) =
      M'.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord (f j) (f i) (M i j)) :=
    (prod_map_alternatingWord_eq_iff_alternatingProd M'.toCoxeterSystem.simple
      (f i) (f j) (M i j)).mpr hrel
  exact (M'.toCoxeterSystem.simple_mul_simple_pow_eq_one_iff (f i) (f j) (M i j)).mp
    ((M'.toCoxeterSystem.wordProd_alternatingWord_eq_comm_iff (f i) (f j) (M i j)).mp hword)

/-- Two positive Artin–Tits monoid systems `(ArtinMonoid M, Set.range (gen M))` and
`(ArtinMonoid M', Set.range (gen M'))` are isomorphic in the sense of `Monoid.MonoidSystemIso` if
and only if there exists a bijection `e : B ≃ B'` preserving all Coxeter matrix entries. -/
theorem monoidSystemIso_range_gen_iff {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} :
    Monoid.MonoidSystemIso (Set.range (gen M)) (Set.range (gen M')) ↔
      ∃ e : B ≃ B', ∀ i j : B, M' (e i) (e j) = M i j := by
  rw [Monoid.monoidSystemIso_iff]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨reindexEquiv e he, isMonoidSystemIso_reindexEquiv e he⟩⟩
  classical
  have hfwd : ∀ i : B, ∃ i' : B', φ (gen M i) = gen M' i' := fun i ↦ by
    rcases (hφ.mem_iff (gen M i)).mpr ⟨i, rfl⟩ with ⟨i', hi'⟩; exact ⟨i', hi'.symm⟩
  have hinv : ∀ i' : B', ∃ i : B, φ.symm (gen M' i') = gen M i := fun i' ↦ by
    rcases (hφ.symm.mem_iff (gen M' i')).mpr ⟨i', rfl⟩ with ⟨i, hi⟩; exact ⟨i, hi.symm⟩
  let e : B ≃ B' :=
    { toFun := fun i ↦ (hfwd i).choose
      invFun := fun i' ↦ (hinv i').choose
      left_inv := fun i ↦ gen_injective M <| by
        rw [← (hinv _).choose_spec, ← (hfwd i).choose_spec, φ.symm_apply_apply]
      right_inv := fun i' ↦ gen_injective M' <| by
        rw [← (hfwd _).choose_spec, ← (hinv i').choose_spec, φ.apply_symm_apply] }
  refine ⟨e, fun i j ↦ Nat.dvd_antisymm ?_ ?_⟩
  · exact dvd_matrix_of_hom_gen_eq φ.toMonoidHom e (fun k ↦ (hfwd k).choose_spec) i j
  · simpa only [Equiv.symm_apply_apply] using
      dvd_matrix_of_hom_gen_eq φ.symm.toMonoidHom e.symm
        (fun k' ↦ (hinv k').choose_spec) (e i) (e j)

end ArtinMonoid

end ReindexAndSystemIso

section MatsumotoSectionAndSimpleElements

namespace ArtinMonoid

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Matsumoto's positive braid section $W \to B^+(M)$, mapping each Coxeter group element `w : W`
to the positive braid represented by a reduced word for `w`. By Matsumoto's theorem
(`TauCeti.braidEquivalent_of_isReduced_wordProd_eq`), this is independent of the chosen reduced
word. -/
noncomputable def simpleLift (cs : CoxeterSystem M W) (w : W) : ArtinMonoid M :=
  ofWord M (cs.exists_isReduced w).choose

/-- Definitional formula for `simpleLift cs w` via `CoxeterSystem.exists_isReduced`. -/
theorem simpleLift_def (cs : CoxeterSystem M W) (w : W) :
    simpleLift cs w = ofWord M (cs.exists_isReduced w).choose := rfl

/-- Evaluating `simpleLift cs` at the Coxeter product of any reduced word `ω` gives `ofWord M ω`. -/
theorem simpleLift_wordProd_of_isReduced {cs : CoxeterSystem M W} {ω : List B}
    (hω : cs.IsReduced ω) : simpleLift cs (cs.wordProd ω) = ofWord M ω := by
  rw [simpleLift_def, ofWord_eq_iff]
  exact braidEquivalent_of_isReduced_wordProd_eq cs
    (cs.exists_isReduced (cs.wordProd ω)).choose_spec.1 hω
    (cs.exists_isReduced (cs.wordProd ω)).choose_spec.2.symm

/-- `simpleLift cs` is the unique map `W → ArtinMonoid M` sending `cs.wordProd ω` to `ofWord M ω`
for every reduced word `ω`. -/
theorem existsUnique_simpleLift (cs : CoxeterSystem M W) :
    ∃! s : W → ArtinMonoid M, ∀ ω : List B, cs.IsReduced ω → s (cs.wordProd ω) = ofWord M ω := by
  refine ⟨simpleLift cs, fun ω hω ↦ simpleLift_wordProd_of_isReduced hω, fun s hs ↦ ?_⟩
  funext w; obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  exact (hs ω hω).trans (simpleLift_wordProd_of_isReduced hω).symm

/-- Matsumoto's positive braid section maps the identity element `1 : W` to `1 : ArtinMonoid M`. -/
@[simp, grind =]
theorem simpleLift_one (cs : CoxeterSystem M W) : simpleLift cs 1 = 1 := by
  have hred : cs.IsReduced [] := by simp [CoxeterSystem.IsReduced]
  simpa using simpleLift_wordProd_of_isReduced hred

/-- Matsumoto's positive braid section maps each simple reflection `cs.simple i` to `gen M i`. -/
@[simp, grind =]
theorem simpleLift_simple (cs : CoxeterSystem M W) (i : B) :
    simpleLift cs (cs.simple i) = gen M i := by
  have hred : cs.IsReduced [i] := by simp [CoxeterSystem.IsReduced]
  simpa using simpleLift_wordProd_of_isReduced hred

/-- `toCoxeterGroup cs` is a left inverse to Matsumoto's section `simpleLift cs`. -/
@[simp, grind =]
theorem toCoxeterGroup_simpleLift (cs : CoxeterSystem M W) (w : W) :
    toCoxeterGroup cs (simpleLift cs w) = w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [simpleLift_wordProd_of_isReduced hω, toCoxeterGroup_ofWord]

/-- `toCoxeterGroup cs` is a `Function.LeftInverse` to `simpleLift cs`. -/
theorem leftInverse_toCoxeterGroup_simpleLift (cs : CoxeterSystem M W) :
    Function.LeftInverse (toCoxeterGroup cs) (simpleLift cs) := toCoxeterGroup_simpleLift cs

/-- Matsumoto's positive braid section `simpleLift cs : W → ArtinMonoid M` is injective. -/
theorem simpleLift_injective (cs : CoxeterSystem M W) : Function.Injective (simpleLift cs) :=
  (leftInverse_toCoxeterGroup_simpleLift cs).injective

/-- Two Coxeter group elements have equal Matsumoto lifts if and only if they are equal. -/
@[simp, grind =] theorem simpleLift_inj {cs : CoxeterSystem M W} {u v : W} :
    simpleLift cs u = simpleLift cs v ↔ u = v := (simpleLift_injective cs).eq_iff

/-- The positive word length of `simpleLift cs w` equals the Coxeter length `cs.length w`. -/
@[simp, grind =]
theorem wordLen_simpleLift (cs : CoxeterSystem M W) (w : W) :
    wordLen M (simpleLift cs w) = cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [simpleLift_wordProd_of_isReduced hω, wordLen_ofWord, hω.eq]

/-- Word reversal on `ArtinMonoid M` intertwines Matsumoto's section with group inversion on `W`. -/
@[simp, grind =]
theorem reverseSymm_simpleLift (cs : CoxeterSystem M W) (w : W) :
    reverseSymm M (simpleLift cs w) = simpleLift cs w⁻¹ := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [simpleLift_wordProd_of_isReduced hω, reverseSymm_ofWord, ← cs.wordProd_reverse,
    simpleLift_wordProd_of_isReduced hω.reverse]

/-- Whenever `cs.length (u * v) = cs.length u + cs.length v`, Matsumoto's section is multiplicative
on `(u, v)`. -/
theorem simpleLift_mul_of_length_add {cs : CoxeterSystem M W} {u v : W}
    (h : cs.length (u * v) = cs.length u + cs.length v) :
    simpleLift cs (u * v) = simpleLift cs u * simpleLift cs v := by
  obtain ⟨ω₁, hω₁, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω₂, hω₂, rfl⟩ := cs.exists_isReduced v
  have hω₁₂ : cs.IsReduced (ω₁ ++ ω₂) := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_append, h, hω₁.eq, hω₂.eq, List.length_append]
  rw [← cs.wordProd_append, simpleLift_wordProd_of_isReduced hω₁₂, ofWord_append,
    simpleLift_wordProd_of_isReduced hω₁, simpleLift_wordProd_of_isReduced hω₂]

/-- Matsumoto's positive braid section satisfies
`simpleLift cs (u * v) = simpleLift cs u * simpleLift cs v` if and only if
`cs.length (u * v) = cs.length u + cs.length v`. -/
theorem simpleLift_mul_iff_length_add (cs : CoxeterSystem M W) (u v : W) :
    simpleLift cs (u * v) = simpleLift cs u * simpleLift cs v ↔
      cs.length (u * v) = cs.length u + cs.length v := by
  refine ⟨fun h ↦ ?_, simpleLift_mul_of_length_add⟩
  simpa only [wordLen_simpleLift, wordLen_mul] using congrArg (wordLen M) h

/-- The set of *simple elements* (or reduced positive braids) in `ArtinMonoid M` associated with a
Coxeter system `cs : CoxeterSystem M W`, defined as `Set.range (simpleLift cs)`. -/
noncomputable def SimpleElements (cs : CoxeterSystem M W) : Set (ArtinMonoid M) :=
  Set.range (simpleLift cs)

/-- Definitional formula for `SimpleElements cs` as `Set.range (simpleLift cs)`. -/
theorem simpleElements_def (cs : CoxeterSystem M W) :
    SimpleElements cs = Set.range (simpleLift cs) := rfl

/-- Membership criterion for `SimpleElements cs`: `x` is simple if and only if it equals
`simpleLift cs w` for some `w : W`. -/
@[grind =] theorem mem_simpleElements_iff (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    x ∈ SimpleElements cs ↔ ∃ w : W, simpleLift cs w = x := Iff.rfl

/-- Every Matsumoto lift `simpleLift cs w` belongs to `SimpleElements cs`. -/
@[simp] theorem simpleLift_mem_simpleElements (cs : CoxeterSystem M W) (w : W) :
    simpleLift cs w ∈ SimpleElements cs := ⟨w, rfl⟩

/-- The identity element `1` belongs to `SimpleElements cs`. -/
@[simp] theorem one_mem_simpleElements (cs : CoxeterSystem M W) :
    (1 : ArtinMonoid M) ∈ SimpleElements cs := ⟨1, simpleLift_one cs⟩

/-- Every standard generator `gen M i` belongs to `SimpleElements cs`. -/
@[simp] theorem gen_mem_simpleElements (cs : CoxeterSystem M W) (i : B) :
    gen M i ∈ SimpleElements cs := ⟨cs.simple i, simpleLift_simple cs i⟩

/-- A word `ω : List B` represents a simple element of `ArtinMonoid M` iff `ω` is reduced. -/
@[simp, grind =]
theorem ofWord_mem_simpleElements_iff_isReduced (cs : CoxeterSystem M W) (ω : List B) :
    ofWord M ω ∈ SimpleElements cs ↔ cs.IsReduced ω := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hω ↦ ⟨cs.wordProd ω, simpleLift_wordProd_of_isReduced hω⟩⟩
  have hprod : cs.wordProd ω = w := by
    rw [← toCoxeterGroup_ofWord cs ω, ← hw, toCoxeterGroup_simpleLift]
  rw [CoxeterSystem.IsReduced, hprod, ← wordLen_simpleLift cs w, hw, wordLen_ofWord]

/-- Length characterization of simple elements: `x ∈ SimpleElements cs` if and only if
`wordLen M x = cs.length (toCoxeterGroup cs x)`. -/
theorem mem_simpleElements_iff_wordLen_eq (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    x ∈ SimpleElements cs ↔ wordLen M x = cs.length (toCoxeterGroup cs x) := by
  obtain ⟨ω, rfl⟩ := ofWord_surjective M x
  rw [ofWord_mem_simpleElements_iff_isReduced, CoxeterSystem.IsReduced, toCoxeterGroup_ofWord,
    wordLen_ofWord, eq_comm]

/-- Every simple element `x ∈ SimpleElements cs` is recovered from its Coxeter projection via
`simpleLift cs`. -/
theorem simpleLift_toCoxeterGroup_of_mem {cs : CoxeterSystem M W} {x : ArtinMonoid M}
    (hx : x ∈ SimpleElements cs) : simpleLift cs (toCoxeterGroup cs x) = x := by
  rcases hx with ⟨w, rfl⟩
  exact congrArg (simpleLift cs) (toCoxeterGroup_simpleLift cs w)

/-- Two simple elements of `ArtinMonoid M` with equal Coxeter projections are equal. -/
theorem eq_of_mem_simpleElements_of_toCoxeterGroup_eq {cs : CoxeterSystem M W}
    {x y : ArtinMonoid M} (hx : x ∈ SimpleElements cs) (hy : y ∈ SimpleElements cs)
    (heq : toCoxeterGroup cs x = toCoxeterGroup cs y) : x = y := by
  rw [← simpleLift_toCoxeterGroup_of_mem hx, ← simpleLift_toCoxeterGroup_of_mem hy, heq]

/-- Left cancellation onto simple elements: if `x, y ∈ SimpleElements cs` satisfy `z * x = z * y`,
then `x = y`. -/
theorem mul_left_cancel_of_mem_simpleElements {cs : CoxeterSystem M W} {x y : ArtinMonoid M}
    (z : ArtinMonoid M) (hx : x ∈ SimpleElements cs) (hy : y ∈ SimpleElements cs)
    (h : z * x = z * y) : x = y := by
  apply eq_of_mem_simpleElements_of_toCoxeterGroup_eq hx hy
  have hmap := congrArg (toCoxeterGroup cs) h
  rw [map_mul, map_mul] at hmap
  exact mul_left_cancel hmap

/-- Right cancellation onto simple elements: if `x, y ∈ SimpleElements cs` satisfy `x * z = y * z`,
then `x = y`. -/
theorem mul_right_cancel_of_mem_simpleElements {cs : CoxeterSystem M W} {x y : ArtinMonoid M}
    (z : ArtinMonoid M) (hx : x ∈ SimpleElements cs) (hy : y ∈ SimpleElements cs)
    (h : x * z = y * z) : x = y := by
  apply eq_of_mem_simpleElements_of_toCoxeterGroup_eq hx hy
  have hmap := congrArg (toCoxeterGroup cs) h
  rw [map_mul, map_mul] at hmap
  exact mul_right_cancel hmap

/-- `SimpleElements cs` is preserved by word reversal `reverseSymm M`. -/
@[simp, grind =]
theorem reverseSymm_mem_simpleElements_iff {cs : CoxeterSystem M W} {x : ArtinMonoid M} :
    reverseSymm M x ∈ SimpleElements cs ↔ x ∈ SimpleElements cs := by
  rw [mem_simpleElements_iff_wordLen_eq, mem_simpleElements_iff_wordLen_eq, wordLen_reverseSymm,
    toCoxeterGroup_reverseSymm, cs.length_inv]

private lemma mul_mem_simpleElements_aux {cs : CoxeterSystem M W} {x y : ArtinMonoid M}
    (hxy : x * y ∈ SimpleElements cs) :
    x ∈ SimpleElements cs ∧ y ∈ SimpleElements cs ∧
      cs.length (toCoxeterGroup cs (x * y)) =
        cs.length (toCoxeterGroup cs x) + cs.length (toCoxeterGroup cs y) := by
  rw [mem_simpleElements_iff_wordLen_eq, wordLen_mul] at hxy
  simp only [mem_simpleElements_iff_wordLen_eq]
  have hx := length_toCoxeterGroup_le cs x
  have hy := length_toCoxeterGroup_le cs y
  have hmul : cs.length (toCoxeterGroup cs (x * y)) ≤
      cs.length (toCoxeterGroup cs x) + cs.length (toCoxeterGroup cs y) := by
    rw [map_mul]; exact cs.length_mul_le (toCoxeterGroup cs x) (toCoxeterGroup cs y)
  omega

/-- If `x * y ∈ SimpleElements cs`, then the left factor `x` belongs to `SimpleElements cs`. -/
theorem mem_simpleElements_left_of_mul_mem {cs : CoxeterSystem M W} {x y : ArtinMonoid M}
    (hxy : x * y ∈ SimpleElements cs) : x ∈ SimpleElements cs :=
  (mul_mem_simpleElements_aux hxy).1

/-- If `x * y ∈ SimpleElements cs`, then the right factor `y` belongs to `SimpleElements cs`. -/
theorem mem_simpleElements_right_of_mul_mem {cs : CoxeterSystem M W} {x y : ArtinMonoid M}
    (hxy : x * y ∈ SimpleElements cs) : y ∈ SimpleElements cs :=
  (mul_mem_simpleElements_aux hxy).2.1

/-- If `x * y ∈ SimpleElements cs`, the Coxeter length of `toCoxeterGroup cs (x * y)` splits
additively across `x` and `y`. -/
theorem length_toCoxeterGroup_mul_of_mul_mem_simpleElements {cs : CoxeterSystem M W}
    {x y : ArtinMonoid M} (hxy : x * y ∈ SimpleElements cs) :
    cs.length (toCoxeterGroup cs (x * y)) =
      cs.length (toCoxeterGroup cs x) + cs.length (toCoxeterGroup cs y) :=
  (mul_mem_simpleElements_aux hxy).2.2

/-- Left-divisor closure of simple elements: any left divisor of a simple element in
`ArtinMonoid M` is again a simple element. -/
theorem mem_simpleElements_of_leftDvd {cs : CoxeterSystem M W} {x y : ArtinMonoid M}
    (hy : y ∈ SimpleElements cs) (h : Monoid.LeftDvd x y) : x ∈ SimpleElements cs := by
  rcases h with ⟨z, rfl⟩; exact mem_simpleElements_left_of_mul_mem hy

/-- Right-divisor closure of simple elements: any right divisor of a simple element in
`ArtinMonoid M` is again a simple element. -/
theorem mem_simpleElements_of_rightDvd {cs : CoxeterSystem M W} {x y : ArtinMonoid M}
    (hy : y ∈ SimpleElements cs) (h : Monoid.RightDvd y x) : x ∈ SimpleElements cs := by
  rcases h with ⟨z, rfl⟩; exact mem_simpleElements_right_of_mul_mem hy

/-- For `u, w : W`, `simpleLift cs u` left-divides `simpleLift cs w` iff
`cs.length w = cs.length u + cs.length (u⁻¹ * w)`. -/
theorem simpleLift_leftDvd_simpleLift_iff (cs : CoxeterSystem M W) (u w : W) :
    Monoid.LeftDvd (simpleLift cs u) (simpleLift cs w) ↔
      cs.length w = cs.length u + cs.length (u⁻¹ * w) := by
  rw [Monoid.leftDvd_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hz_mem : z ∈ SimpleElements cs :=
      mem_simpleElements_right_of_mul_mem (hz ▸ simpleLift_mem_simpleElements cs w)
    have hproj : toCoxeterGroup cs z = u⁻¹ * w := by
      have hw := congrArg (toCoxeterGroup cs) hz
      rw [toCoxeterGroup_simpleLift, map_mul, toCoxeterGroup_simpleLift] at hw
      rw [hw, inv_mul_cancel_left]
    have hlen := congrArg (wordLen M) hz
    rwa [wordLen_simpleLift, wordLen_mul, wordLen_simpleLift,
      (mem_simpleElements_iff_wordLen_eq cs z).mp hz_mem, hproj] at hlen
  · intro hlen
    refine ⟨simpleLift cs (u⁻¹ * w), ?_⟩
    have hmul : u * (u⁻¹ * w) = w := mul_inv_cancel_left u w
    have hadd : cs.length (u * (u⁻¹ * w)) = cs.length u + cs.length (u⁻¹ * w) := by rw [hmul, hlen]
    simpa only [hmul] using simpleLift_mul_of_length_add hadd

/-- For `w, u : W`, `simpleLift cs u` right-divides `simpleLift cs w` iff
`cs.length w = cs.length (w * u⁻¹) + cs.length u`. -/
theorem simpleLift_rightDvd_simpleLift_iff (cs : CoxeterSystem M W) (w u : W) :
    Monoid.RightDvd (simpleLift cs w) (simpleLift cs u) ↔
      cs.length w = cs.length (w * u⁻¹) + cs.length u := by
  rw [← leftDvd_reverseSymm_iff, reverseSymm_simpleLift, reverseSymm_simpleLift,
    simpleLift_leftDvd_simpleLift_iff, inv_inv, ← cs.length_inv (u * w⁻¹), mul_inv_rev, inv_inv,
    cs.length_inv, cs.length_inv, Nat.add_comm]

/-- Left descent divisibility criterion: `gen M i` left-divides `simpleLift cs w` in
`ArtinMonoid M` if and only if `i` is a left descent of `w` in `cs`. -/
theorem gen_leftDvd_simpleLift_iff (cs : CoxeterSystem M W) (w : W) (i : B) :
    Monoid.LeftDvd (gen M i) (simpleLift cs w) ↔ cs.IsLeftDescent w i := by
  rw [← simpleLift_simple cs i, simpleLift_leftDvd_simpleLift_iff, cs.inv_simple,
    cs.length_simple, cs.isLeftDescent_iff]
  omega

/-- Right descent divisibility criterion: `gen M i` right-divides `simpleLift cs w` in
`ArtinMonoid M` if and only if `i` is a right descent of `w` in `cs`. -/
theorem gen_rightDvd_simpleLift_iff (cs : CoxeterSystem M W) (w : W) (i : B) :
    Monoid.RightDvd (simpleLift cs w) (gen M i) ↔ cs.IsRightDescent w i := by
  rw [← leftDvd_reverseSymm_iff, reverseSymm_gen, reverseSymm_simpleLift,
    gen_leftDvd_simpleLift_iff, cs.isLeftDescent_inv_iff]

/-- For `z ∈ SimpleElements cs` and `i : B`, `gen M i` left-divides `z` iff `i` is a left descent
of `toCoxeterGroup cs z`. -/
theorem gen_leftDvd_iff_isLeftDescent {cs : CoxeterSystem M W} {z : ArtinMonoid M}
    (hz : z ∈ SimpleElements cs) (i : B) :
    Monoid.LeftDvd (gen M i) z ↔ cs.IsLeftDescent (toCoxeterGroup cs z) i := by
  conv_lhs => rw [← simpleLift_toCoxeterGroup_of_mem hz]
  exact gen_leftDvd_simpleLift_iff cs (toCoxeterGroup cs z) i

/-- For `z ∈ SimpleElements cs` and `i : B`, `gen M i` right-divides `z` iff `i` is a right descent
of `toCoxeterGroup cs z`. -/
theorem gen_rightDvd_iff_isRightDescent {cs : CoxeterSystem M W} {z : ArtinMonoid M}
    (hz : z ∈ SimpleElements cs) (i : B) :
    Monoid.RightDvd z (gen M i) ↔ cs.IsRightDescent (toCoxeterGroup cs z) i := by
  conv_lhs => rw [← simpleLift_toCoxeterGroup_of_mem hz]
  exact gen_rightDvd_simpleLift_iff cs (toCoxeterGroup cs z) i

/-- Right ascent criterion: `simpleLift cs w * gen M i ∈ SimpleElements cs` iff `¬ cs.IsRightDescent
w i`. -/
theorem simpleLift_mul_gen_mem_simpleElements_iff (cs : CoxeterSystem M W) (w : W) (i : B) :
    simpleLift cs w * gen M i ∈ SimpleElements cs ↔ ¬ cs.IsRightDescent w i := by
  rw [mem_simpleElements_iff_wordLen_eq, wordLen_mul, wordLen_simpleLift, wordLen_gen, map_mul,
    toCoxeterGroup_simpleLift, toCoxeterGroup_gen, cs.not_isRightDescent_iff, eq_comm]

/-- Left ascent criterion: `gen M i * simpleLift cs w ∈ SimpleElements cs` iff `¬ cs.IsLeftDescent
w i`. -/
theorem gen_mul_simpleLift_mem_simpleElements_iff (cs : CoxeterSystem M W) (w : W) (i : B) :
    gen M i * simpleLift cs w ∈ SimpleElements cs ↔ ¬ cs.IsLeftDescent w i := by
  rw [mem_simpleElements_iff_wordLen_eq, wordLen_mul, wordLen_gen, wordLen_simpleLift, map_mul,
    toCoxeterGroup_gen, toCoxeterGroup_simpleLift, cs.not_isLeftDescent_iff]
  omega

end ArtinMonoid

end MatsumotoSectionAndSimpleElements

section RankTwoWitnesses

namespace ArtinMonoid

/-- In `ArtinMonoid (CoxeterMatrix.A 2)`, the two standard generators `0` and `1` are distinct. -/
theorem gen_zero_ne_gen_one_A2 : gen (CoxeterMatrix.A 2) 0 ≠ gen (CoxeterMatrix.A 2) 1 := by simp

/-- In `ArtinMonoid (CoxeterMatrix.A 2)`, $\sigma_0^+ \sigma_1^+ \sigma_0^+ =
\sigma_1^+ \sigma_0^+ \sigma_1^+$. -/
theorem gen_zero_one_zero_eq_one_zero_one_A2 :
    gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0 =
      gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 :=
  gen_braid (by decide : CoxeterMatrix.A 2 0 1 = 3)

/-- Positive witness for `SimpleElements` on `CoxeterMatrix.A 2`: the length-three braid element
$\sigma_0^+ \sigma_1^+ \sigma_0^+$ lies in `SimpleElements (CoxeterMatrix.A 2).toCoxeterSystem`. -/
theorem gen_zero_one_zero_mem_simpleElements_A2 :
    gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0 ∈
      SimpleElements (CoxeterMatrix.A 2).toCoxeterSystem := by
  have hm : CoxeterMatrix.A 2 1 0 = 3 := by decide
  have hword : ofWord (CoxeterMatrix.A 2) (CoxeterSystem.braidWord (CoxeterMatrix.A 2) 1 0) =
      gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0 := by
    rw [← prod_map_gen, CoxeterSystem.braidWord, hm, prod_map_alternatingWord_three]
  rw [← hword, ofWord_mem_simpleElements_iff_isReduced]
  exact (CoxeterMatrix.A 2).toCoxeterSystem.isReduced_braidWord 1 0

/-- Negative witness for `SimpleElements` on `CoxeterMatrix.A 2`: $(\sigma_0^+)^2$ does not belong
to `SimpleElements (CoxeterMatrix.A 2).toCoxeterSystem`. -/
theorem gen_zero_sq_notMem_simpleElements_A2 :
    gen (CoxeterMatrix.A 2) 0 ^ 2 ∉ SimpleElements (CoxeterMatrix.A 2).toCoxeterSystem := by
  rw [mem_simpleElements_iff_wordLen_eq, wordLen_pow, wordLen_gen, map_pow, toCoxeterGroup_gen,
    (CoxeterMatrix.A 2).toCoxeterSystem.simple_sq, CoxeterSystem.length_one]
  decide

/-- Positive witness for `Monoid.LeftDvd` in `ArtinMonoid (CoxeterMatrix.A 2)`: $\sigma_1^+$
left-divides $\sigma_0^+ \sigma_1^+ \sigma_0^+$ via the braid relation. -/
theorem gen_one_leftDvd_gen_zero_one_zero_A2 :
    Monoid.LeftDvd (gen (CoxeterMatrix.A 2) 1)
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 * gen (CoxeterMatrix.A 2) 0) :=
  ⟨gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1, by
    rw [gen_zero_one_zero_eq_one_zero_one_A2, mul_assoc]⟩

/-- Negative witness for `Monoid.LeftDvd` in `ArtinMonoid (CoxeterMatrix.A 2)`: $\sigma_1^+$ does
not left-divide $\sigma_0^+$. -/
theorem not_gen_one_leftDvd_gen_zero_A2 :
    ¬ Monoid.LeftDvd (gen (CoxeterMatrix.A 2) 1) (gen (CoxeterMatrix.A 2) 0) := by
  rintro ⟨z, hz⟩
  have hlen := congrArg (wordLen (CoxeterMatrix.A 2)) hz
  rw [wordLen_mul, wordLen_gen, wordLen_gen] at hlen
  have hz0 : wordLen (CoxeterMatrix.A 2) z = 0 := by omega
  rw [wordLen_eq_zero_iff.mp hz0, mul_one] at hz
  exact gen_zero_ne_gen_one_A2 hz

end ArtinMonoid

end RankTwoWitnesses

end TauCeti
