module

public import PaperLib.Combinatorics.Young.SemistandardRows
public import PaperLib.Combinatorics.Young.TableauReading

/-!
# The Plactic Monoid

This module defines the plactic monoid `FreeMonoid.Plactic α` over an arbitrary linearly ordered
alphabet `α` as the monoid presented by generators `α` modulo the Knuth relations
`FreeMonoid.KnuthRel α`. It develops the universal property, Schensted normal forms (row and column
readings, plus bridges to `SemistandardYoungTableau` and `TauCeti.BoundedSSYT`), the commutative
content homomorphism into `α →₀ ℕ`, functorial embeddings induced by order embeddings (including
`Fin m ↪ Fin n ↪ ℕ`), finite-rank exhaustion of `FreeMonoid.Plactic ℕ`, and the equivalence
between `FreeMonoid.Plactic ℕ` and the presentation by the union of all finite-rank Knuth
relations.

## Main declarations

* `FreeMonoid.Plactic`, `FreeMonoid.Plactic.def_eq`, `FreeMonoid.Plactic.instMonoid`,
  `FreeMonoid.Plactic.mk`, `FreeMonoid.Plactic.of`, `FreeMonoid.Plactic.lift`,
  `FreeMonoid.Plactic.ext`, `FreeMonoid.Plactic.inductionOn`: definition, monoid structure,
  presentation quotient maps, and universal property of the plactic monoid.
* `FreeMonoid.Plactic.tableauOf`, `FreeMonoid.Plactic.tableauEquiv`,
  `FreeMonoid.Plactic.existsUnique_rowReading`, `FreeMonoid.Plactic.existsUnique_colReading`,
  `FreeMonoid.Plactic.ssytEquiv`, `FreeMonoid.Plactic.boundedSSYTEquiv`: unique row- and
  column-reading normal forms and equivalences with semistandard Young tableaux.
* `FreeMonoid.Plactic.contentHom`, `FreeMonoid.Plactic.content`,
  `FreeMonoid.Plactic.content_ssytEquiv`, `FreeMonoid.Plactic.content_boundedSSYTEquiv`: the
  Knuth-invariant content monoid homomorphism.
* `FreeMonoid.Plactic.mapEmb`, `FreeMonoid.Plactic.mapEmb_injective`,
  `FreeMonoid.Plactic.finEmbed`, `FreeMonoid.Plactic.finEmbed_injective`,
  `FreeMonoid.Plactic.finNatEmbed`, `FreeMonoid.Plactic.finNatEmbed_injective`,
  `FreeMonoid.Plactic.exists_finRank_lift`, `FreeMonoid.Plactic.KnuthUnionRel`,
  `FreeMonoid.Plactic.natUnionPresentationEquiv`: order-embedding functoriality, rank embeddings,
  finite-rank lifting, and the union-of-relations presentation of `FreeMonoid.Plactic ℕ`.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* A. Lascoux and M.-P. Schützenberger, *Le monoïde plaxique*, in *Noncommutative structures in
  algebra and geometric combinatorics* (Naples, 1978), Quad. Ricerca Sci. 109 (1981), 129--156.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and its
  Applications 90, Cambridge University Press (2002), Chapter 5.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Chapter 2.
-/

public section

universe u v

open List TauCeti FreeMonoid.KnuthRel

namespace FreeMonoid

/-- The **plactic monoid** over a linearly ordered alphabet `α`: the monoid presented by generators
`α` modulo the elementary Knuth relations `KnuthRel α`. -/
def Plactic (α : Type u) [LinearOrder α] : Type u :=
  PresentedMonoid (KnuthRel α)

namespace Plactic

section Presentation

variable {α : Type u} [LinearOrder α]

/-- Definitional equality of `Plactic α` with `PresentedMonoid (KnuthRel α)`. -/
theorem def_eq : Plactic α = PresentedMonoid (KnuthRel α) := by
  dsimp only [Plactic]

/-- The monoid structure on `Plactic α` inherited from `PresentedMonoid (KnuthRel α)`. -/
instance instMonoid : Monoid (Plactic α) :=
  inferInstanceAs <| Monoid (PresentedMonoid (KnuthRel α))

/-- The canonical quotient monoid homomorphism `FreeMonoid α →* Plactic α`. -/
def mk : FreeMonoid α →* Plactic α :=
  PresentedMonoid.mk (KnuthRel α)

/-- The canonical generator map `α → Plactic α`. -/
def of (a : α) : Plactic α :=
  PresentedMonoid.of (KnuthRel α) a

/-- Applying `Plactic.mk` to a single-letter free word yields `Plactic.of`. -/
@[simp]
theorem mk_of (a : α) : mk (FreeMonoid.of a) = of a := by
  dsimp only [mk, of]
  rfl

/-- Two words in `FreeMonoid α` represent the same element of `Plactic α` if and only if they
are Knuth-equivalent. -/
theorem mk_eq_mk_iff {u v : FreeMonoid α} : mk u = mk v ↔ knuthCon α u v :=
  PresentedMonoid.mk_eq_mk_iff

/-- An elementary Knuth relation yields equality in `Plactic α`. -/
theorem mk_eq_mk_of_rel {u v : FreeMonoid α} (h : KnuthRel α u v) : mk u = mk v :=
  PresentedMonoid.mk_eq_mk_of_rel h

/-- Eliminator for `Plactic α` by reduction to representatives in `FreeMonoid α`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : Plactic α → Prop} (x : Plactic α)
    (h : ∀ w : FreeMonoid α, C (mk w)) : C x :=
  PresentedMonoid.inductionOn x h

/-- Binary eliminator for `Plactic α` and `Plactic β`. -/
@[elab_as_elim]
protected theorem inductionOn₂ {β : Type v} [LinearOrder β] {C : Plactic α → Plactic β → Prop}
    (x : Plactic α) (y : Plactic β) (h : ∀ u : FreeMonoid α, ∀ v : FreeMonoid β, C (mk u) (mk v)) :
    C x y :=
  PresentedMonoid.inductionOn₂ x y h

/-- The canonical quotient map `Plactic.mk` is surjective. -/
theorem surjective_mk : Function.Surjective (mk (α := α)) :=
  PresentedMonoid.surjective_mk

/-- The generators `Plactic.of` generate `Plactic α` as a monoid. -/
@[simp]
theorem closure_range_of : Submonoid.closure (Set.range (of (α := α))) = ⊤ :=
  PresentedMonoid.closure_range_of (KnuthRel α)

/-- Two monoid homomorphisms out of `Plactic α` agree if and only if they agree on generators. -/
@[ext]
theorem ext {M : Type v} [Monoid M] {φ ψ : Plactic α →* M}
    (h : ∀ a : α, φ (of a) = ψ (of a)) : φ = ψ :=
  PresentedMonoid.ext (KnuthRel α) h

/-- Universal lift of a map `f : α → M` respecting Knuth relations to a monoid homomorphism
`Plactic α →* M`. -/
def lift {M : Type v} [Monoid M] (f : α → M)
    (hf : ∀ u v : FreeMonoid α, KnuthRel α u v → FreeMonoid.lift f u = FreeMonoid.lift f v) :
    Plactic α →* M :=
  PresentedMonoid.lift f hf

/-- Evaluating `Plactic.lift` on a word representative `mk w`. -/
@[simp]
theorem lift_mk {M : Type v} [Monoid M] (f : α → M)
    (hf : ∀ u v : FreeMonoid α, KnuthRel α u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (w : FreeMonoid α) : lift f hf (mk w) = FreeMonoid.lift f w := by
  dsimp only [lift, mk]
  rfl

/-- Evaluating `Plactic.lift` on a generator `of a`. -/
@[simp]
theorem lift_of {M : Type v} [Monoid M] (f : α → M)
    (hf : ∀ u v : FreeMonoid α, KnuthRel α u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (a : α) : lift f hf (of a) = f a := by
  dsimp only [lift, of]
  exact PresentedMonoid.lift_of _ _

/-- Uniqueness of the monoid homomorphism lifted from `f : α → M`. -/
theorem lift_unique {M : Type v} [Monoid M] (f : α → M)
    (hf : ∀ u v : FreeMonoid α, KnuthRel α u v → FreeMonoid.lift f u = FreeMonoid.lift f v)
    (g : Plactic α →* M) (hg : ∀ a : α, g (of a) = f a) : g = lift f hf :=
  ext fun a => by rw [hg, lift_of]

/-- Criterion verifying the Knuth relation invariance hypothesis of `Plactic.lift` directly on
three-letter products in `M`. -/
theorem lift_of_rel {M : Type v} [Monoid M] (f : α → M)
    (h1 : ∀ x y z : α, x ≤ y → y < z → f x * f z * f y = f z * f x * f y)
    (h2 : ∀ x y z : α, x < y → y ≤ z → f y * f x * f z = f y * f z * f x) :
    ∀ u v : FreeMonoid α, KnuthRel α u v → FreeMonoid.lift f u = FreeMonoid.lift f v := by
  intro u v huv
  rcases huv with @⟨x, y, z, hxy, hyz⟩ | @⟨x, y, z, hxy, hyz⟩
  · simpa only [map_mul, FreeMonoid.lift_eval_of] using h1 x y z hxy hyz
  · simpa only [map_mul, FreeMonoid.lift_eval_of] using h2 x y z hxy hyz

end Presentation

section NormalForms

variable {α : Type u} [LinearOrder α]

/-- The canonical Schensted insertion tableau `P(x)` associated to an element `x : Plactic α`. -/
def tableauOf (x : Plactic α) : {T : List (List α) // T.IsTableauRows} :=
  Quotient.liftOn x
    (fun w : FreeMonoid α =>
      ⟨(robinsonSchensted w.toList).1, isTableauRows_robinsonSchensted_fst w.toList⟩)
    (fun _ _ huv => Subtype.ext (robinsonSchensted_fst_eq_of_knuthCon huv))

/-- The underlying row list of `tableauOf (mk w)` is `(TauCeti.robinsonSchensted w.toList).1`. -/
@[simp]
theorem tableauOf_mk (w : FreeMonoid α) :
    (tableauOf (mk w)).1 = (robinsonSchensted w.toList).1 := by
  dsimp only [tableauOf, mk]
  rfl

/-- The insertion tableau of `1 : Plactic α` is empty. -/
@[simp]
theorem tableauOf_one : (tableauOf (1 : Plactic α)).1 = [] := by
  rw [← map_one mk, tableauOf_mk, FreeMonoid.toList_one, robinsonSchensted_nil]

/-- The insertion tableau of a generator `of a` is the single-cell tableau `[[a]]`. -/
@[simp]
theorem tableauOf_of (a : α) : (tableauOf (of a)).1 = [[a]] := by
  rw [← mk_of, tableauOf_mk, FreeMonoid.toList_of, ← rowInsertWord_nil_eq_robinsonSchensted,
    rowInsertWord_cons, rowInsert_nil, rowInsertWord_nil]

/-- The plactic class of the French row reading of `tableauOf x` equals `x`. -/
theorem mk_rowReading_tableauOf (x : Plactic α) :
    mk (FreeMonoid.ofList (tableauOf x).1.rowReading) = x := by
  induction x with
  | h w => exact mk_eq_mk_iff.mpr (KnuthRel.knuthCon_rowReading_robinsonSchensted w).symm

/-- The plactic class of the French column reading of `tableauOf x` equals `x`. -/
theorem mk_colReading_tableauOf (x : Plactic α) :
    mk (FreeMonoid.ofList (tableauOf x).1.colReading) = x := by
  have hc : knuthCon α (FreeMonoid.ofList (tableauOf x).1.rowReading)
      (FreeMonoid.ofList (tableauOf x).1.colReading) :=
    knuthCon_rowReading_colReading (tableauOf x).2
  exact (mk_eq_mk_iff.mpr hc).symm.trans (mk_rowReading_tableauOf x)

/-- Recovering a valid tableau from the row reading inside `Plactic α`. -/
@[simp]
theorem tableauOf_mk_rowReading (T : {T : List (List α) // T.IsTableauRows}) :
    tableauOf (mk (FreeMonoid.ofList T.1.rowReading)) = T := by
  apply Subtype.ext
  rw [tableauOf_mk]
  exact T.2.robinsonSchensted_rowReading

/-- Recovering a valid tableau from the column reading inside `Plactic α`. -/
@[simp]
theorem tableauOf_mk_colReading (T : {T : List (List α) // T.IsTableauRows}) :
    tableauOf (mk (FreeMonoid.ofList T.1.colReading)) = T := by
  apply Subtype.ext
  rw [tableauOf_mk]
  exact T.2.robinsonSchensted_colReading

/-- Right-multiplying `x : Plactic α` by `mk w` inserts the letters of `w.toList` into
`tableauOf x` via Schensted row insertion. -/
theorem tableauOf_mul_mk (x : Plactic α) (w : FreeMonoid α) :
    (tableauOf (x * mk w)).1 = rowInsertWord (tableauOf x).1 w.toList := by
  induction x with
  | h u =>
    rw [← map_mul mk, tableauOf_mk, tableauOf_mk, ← rowInsertWord_nil_eq_robinsonSchensted,
      ← rowInsertWord_nil_eq_robinsonSchensted, FreeMonoid.toList_mul, rowInsertWord_append]

/-- Right-multiplying `x : Plactic α` by a generator `of a` performs a single Schensted row
insertion `TauCeti.rowInsert a` on `tableauOf x`. -/
theorem tableauOf_mul_of (x : Plactic α) (a : α) :
    (tableauOf (x * of a)).1 = rowInsert a (tableauOf x).1 := by
  rw [← mk_of, tableauOf_mul_mk, FreeMonoid.toList_of, rowInsertWord_cons, rowInsertWord_nil]

/-- Multiplying two elements of `Plactic α` inserts the row reading of the right factor into the
insertion tableau of the left factor. -/
theorem tableauOf_mul (x y : Plactic α) :
    (tableauOf (x * y)).1 = rowInsertWord (tableauOf x).1 (tableauOf y).1.rowReading := by
  have hy := mk_rowReading_tableauOf y
  conv_lhs => rw [← hy]
  rw [tableauOf_mul_mk, FreeMonoid.toList_ofList]

/-- Canonical bijection between `Plactic α` and valid row-list tableaux
`{T : List (List α) // T.IsTableauRows}`. -/
def tableauEquiv : Plactic α ≃ {T : List (List α) // T.IsTableauRows} where
  toFun := tableauOf
  invFun T := mk (FreeMonoid.ofList T.1.rowReading)
  left_inv := mk_rowReading_tableauOf
  right_inv := tableauOf_mk_rowReading

/-- Evaluating `Plactic.tableauEquiv` coincides with `Plactic.tableauOf`. -/
@[simp]
theorem tableauEquiv_apply (x : Plactic α) : tableauEquiv x = tableauOf x := by
  dsimp only [tableauEquiv]
  rfl

/-- The inverse of `Plactic.tableauEquiv` sends a tableau to the plactic class of its row
reading. -/
@[simp]
theorem tableauEquiv_symm_rowReading (T : {T : List (List α) // T.IsTableauRows}) :
    tableauEquiv.symm T = mk (FreeMonoid.ofList T.1.rowReading) := by
  dsimp only [tableauEquiv]
  rfl

/-- The inverse of `Plactic.tableauEquiv` also equals the plactic class of the column reading. -/
theorem tableauEquiv_symm_colReading (T : {T : List (List α) // T.IsTableauRows}) :
    tableauEquiv.symm T = mk (FreeMonoid.ofList T.1.colReading) := by
  rw [tableauEquiv_symm_rowReading]
  exact mk_eq_mk_iff.mpr (knuthCon_rowReading_colReading T.2)

/-- Every element of `Plactic α` has a unique valid tableau whose row reading represents it. -/
theorem existsUnique_rowReading (x : Plactic α) :
    ∃! T : {T : List (List α) // T.IsTableauRows},
      mk (FreeMonoid.ofList T.1.rowReading) = x :=
  ⟨tableauOf x, mk_rowReading_tableauOf x, fun _ h => by
    rw [← h, tableauOf_mk_rowReading]⟩

/-- Every element of `Plactic α` has a unique valid tableau whose column reading represents it. -/
theorem existsUnique_colReading (x : Plactic α) :
    ∃! T : {T : List (List α) // T.IsTableauRows},
      mk (FreeMonoid.ofList T.1.colReading) = x :=
  ⟨tableauOf x, mk_colReading_tableauOf x, fun _ h => by
    rw [← h, tableauOf_mk_colReading]⟩

/-- Canonical bijection between `Plactic ℕ` and pairs `⟨μ, S⟩` of a Young diagram and a
`SemistandardYoungTableau μ`. -/
def ssytEquiv : Plactic ℕ ≃ Σ μ : YoungDiagram, SemistandardYoungTableau μ :=
  tableauEquiv.trans List.tableauRowsEquivSSYT

/-- Canonical bijection between the rank-`n` plactic monoid `Plactic (Fin n)` and pairs `⟨μ, S⟩`
of a Young diagram and a `TauCeti.BoundedSSYT n μ`. -/
def boundedSSYTEquiv (n : ℕ) : Plactic (Fin n) ≃ Σ μ : YoungDiagram, TauCeti.BoundedSSYT n μ :=
  tableauEquiv.trans (List.tableauRowsEquivBoundedSSYT n)

end NormalForms

section Content

variable {α : Type u} [LinearOrder α]

/-- The content monoid homomorphism `Plactic α →* Multiplicative (α →₀ ℕ)`, recording letter
multiplicities invariantly under Knuth equivalence. -/
noncomputable def contentHom : Plactic α →* Multiplicative (α →₀ ℕ) :=
  lift (fun a => Multiplicative.ofAdd (Finsupp.single a 1)) fun u v huv => by
    rcases huv with @⟨x, y, z, _, _⟩ | @⟨x, y, z, _, _⟩ <;>
      simp only [map_mul, FreeMonoid.lift_eval_of] <;> ac_rfl

/-- The content `Plactic.content x : α →₀ ℕ` of an element `x : Plactic α`. -/
noncomputable def content (x : Plactic α) : α →₀ ℕ :=
  Multiplicative.toAdd (contentHom x)

/-- Definitional unfolding of `Plactic.content`. -/
theorem content_def (x : Plactic α) : content x = Multiplicative.toAdd (contentHom x) := by
  dsimp only [content]

/-- The content of the identity element is `0`. -/
@[simp]
theorem content_one : content (1 : Plactic α) = 0 :=
  map_one contentHom

/-- Content is additive with respect to multiplication in `Plactic α`. -/
@[simp]
theorem content_mul (x y : Plactic α) : content (x * y) = content x + content y :=
  map_mul contentHom x y

/-- The content of a generator `of a` is `Finsupp.single a 1`. -/
@[simp]
theorem content_of (a : α) : content (of a) = Finsupp.single a 1 := by
  rw [content_def, contentHom, lift_of]
  rfl

/-- Content scales multiplicatively on powers. -/
@[simp]
theorem content_pow (x : Plactic α) (k : ℕ) : content (x ^ k) = k • content x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, content_mul, ih, succ_nsmul]

/-- The content of `mk w` at `a` equals the multiplicity `w.toList.count a`. -/
theorem content_mk_apply (w : FreeMonoid α) (a : α) :
    content (mk w) a = w.toList.count a := by
  rcases w with ⟨l⟩
  induction l with
  | nil => simp
  | cons b l ih =>
    change content (of b * mk (FreeMonoid.ofList l)) a = (b :: l).count a
    rw [content_mul, Finsupp.add_apply, content_of, ih, List.count_cons, Finsupp.single_apply]
    by_cases hba : b = a
    · subst hba
      simp [Nat.add_comm]
    · simp [hba]

/-- Two words in `FreeMonoid α` have equal plactic content if and only if they are permutations
of one another. -/
theorem content_eq_iff_perm {u v : FreeMonoid α} :
    content (mk u) = content (mk v) ↔ u.toList.Perm v.toList := by
  classical
  rw [List.perm_iff_count]
  simp_rw [Finsupp.ext_iff, content_mk_apply]

/-- For `x : Plactic ℕ`, `Plactic.content x` agrees with `SemistandardYoungTableau.content` on
`Plactic.ssytEquiv x`. -/
theorem content_ssytEquiv (x : Plactic ℕ) : (ssytEquiv x).2.content = content x := by
  ext a
  change (List.tableauRowsEquivSSYT (tableauOf x)).2.content a = content x a
  rw [List.count_flatten_tableauRowsEquivSSYT]
  have hperm : (tableauOf x).1.flatten.Perm ((tableauOf x).1.rowReading) :=
    (List.rowReading_perm_flatten (tableauOf x).1).symm
  rw [hperm.count_eq, ← content_mk_apply (FreeMonoid.ofList (tableauOf x).1.rowReading) a,
    mk_rowReading_tableauOf]

/-- For `x : Plactic (Fin n)`, the `SemistandardYoungTableau.content` of `boundedSSYTEquiv n x` at
`i.val` equals `Plactic.content x i`. -/
theorem content_boundedSSYTEquiv (n : ℕ) (x : Plactic (Fin n)) (i : Fin n) :
    (boundedSSYTEquiv n x).2.1.content i.val = content x i := by
  classical
  rw [SemistandardYoungTableau.content_apply]
  have hfst : (boundedSSYTEquiv n x).1 = (tableauOf x).1.tableauShape (tableauOf x).2 := by
    change (List.tableauRowsEquivBoundedSSYT n (tableauOf x)).1 = _
    exact List.tableauRowsEquivBoundedSSYT_fst n (tableauOf x)
  let Tnat : {T : List (List ℕ) // T.IsTableauRows} :=
    ⟨(tableauOf x).1.map (List.map Fin.val),
      (tableauOf x).2.map_orderEmbedding (OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono)⟩
  have hcnt := List.count_flatten_tableauRowsEquivSSYT Tnat i.val
  rw [SemistandardYoungTableau.content_apply] at hcnt
  have hshape_eq : (tableauOf x).1.tableauShape (tableauOf x).2 = Tnat.1.tableauShape Tnat.2 := by
    apply YoungDiagram.rowLen_injective
    funext r
    rw [← YoungDiagram.getD_rowLens, ← YoungDiagram.getD_rowLens,
      List.rowLens_tableauShape, List.rowLens_tableauShape]
    by_cases hr : r < (tableauOf x).1.length
    · rw [List.getD_eq_getElem _ _ (by simp [hr]),
        List.getD_eq_getElem _ _ (by simp [Tnat, hr]),
        List.getElem_map, List.getElem_map]
      simp [Tnat]
    · have hrle : (tableauOf x).1.length ≤ r := Nat.le_of_not_lt hr
      rw [List.getD_eq_default _ _ (by simp [hrle]),
        List.getD_eq_default _ _ (by simp [Tnat, hrle])]
  have hcard : ((boundedSSYTEquiv n x).1.cells.filter fun c =>
      (boundedSSYTEquiv n x).2.1 c.1 c.2 = i.val).card =
      Tnat.1.flatten.count i.val := by
    rw [← hcnt]
    congr 1
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells]
    by_cases hm : (r, c) ∈ (boundedSSYTEquiv n x).1
    · have hm1 : (r, c) ∈ (tableauOf x).1.tableauShape (tableauOf x).2 := hfst ▸ hm
      have hm2 : (r, c) ∈ Tnat.1.tableauShape Tnat.2 := hshape_eq ▸ hm1
      have hm2' : (r, c) ∈ (List.tableauRowsEquivSSYT Tnat).1 :=
        (List.tableauRowsEquivSSYT_fst Tnat).symm ▸ hm2
      simp only [hm, hm2', true_and]
      change (List.tableauRowsEquivBoundedSSYT n (tableauOf x)).2.1 r c = i.val ↔
        (List.tableauRowsEquivSSYT Tnat).2 r c = i.val
      rw [List.tableauRowsEquivBoundedSSYT_entry, ite_eq_left hm1,
        List.tableauRowsEquivSSYT_entry, ite_eq_left hm2]
      by_cases hr : r < (tableauOf x).1.length
      · have hrow : Tnat.1.getD r [] = ((tableauOf x).1.getD r []).map Fin.val := by
          rw [List.getD_eq_getElem _ _ (by simp [Tnat, hr]), List.getD_eq_getElem _ _ hr]
          dsimp only [Tnat]
          simp only [List.getElem_map]
        rw [hrow]
      · have hrle : (tableauOf x).1.length ≤ r := Nat.le_of_not_lt hr
        have hrow1 : (tableauOf x).1.getD r [] = [] := List.getD_eq_default _ _ hrle
        have hrow2 : Tnat.1.getD r [] = [] := List.getD_eq_default _ _ (by simp [Tnat, hrle])
        rw [hrow1, hrow2, List.map_nil]
    · have hm1 : (r, c) ∉ (tableauOf x).1.tableauShape (tableauOf x).2 := by rwa [← hfst]
      have hm2 : (r, c) ∉ Tnat.1.tableauShape Tnat.2 := by rwa [← hshape_eq]
      simp [hm, hm2]
  rw [hcard]
  have hflat : Tnat.1.flatten = (tableauOf x).1.flatten.map Fin.val := by
    change ((tableauOf x).1.map (List.map Fin.val)).flatten = _
    induction (tableauOf x).1 with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
  rw [hflat, List.count_map_of_injective _ Fin.val Fin.val_injective]
  have hperm : (tableauOf x).1.flatten.Perm (tableauOf x).1.rowReading :=
    (List.rowReading_perm_flatten (tableauOf x).1).symm
  rw [hperm.count_eq, ← content_mk_apply (FreeMonoid.ofList (tableauOf x).1.rowReading) i,
    mk_rowReading_tableauOf]

end Content

section Embeddings

private lemma rowBump_map_orderEmbedding {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (a : α) (row : List α) :
    rowBump (e a) (row.map e) = ((rowBump a row).1.map e, (rowBump a row).2.map e) := by
  induction row with
  | nil => simp [rowBump_nil]
  | cons y row ih =>
    rcases lt_or_ge a y with hay | hay
    · have he : e a < e y := e.lt_iff_lt.mpr hay
      simp [rowBump_cons_of_lt, hay, he]
    · have he : e y ≤ e a := e.map_rel_iff.mpr hay
      simp [rowBump_cons_of_le, hay, he, ih]

private lemma rowInsert_map_orderEmbedding {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (a : α) (T : List (List α)) :
    rowInsert (e a) (T.map (List.map e)) = (rowInsert a T).map (List.map e) := by
  induction T generalizing a with
  | nil => simp [rowInsert_nil]
  | cons row rows ih =>
    cases hb : (rowBump a row).2 with
    | none =>
      have hb' : (rowBump (e a) (row.map e)).2 = none := by
        rw [rowBump_map_orderEmbedding, hb]; rfl
      rw [List.map_cons, rowInsert_cons_of_eq_none _ hb, rowInsert_cons_of_eq_none _ hb',
        List.map_cons, rowBump_map_orderEmbedding]
    | some b =>
      have hb' : (rowBump (e a) (row.map e)).2 = some (e b) := by
        rw [rowBump_map_orderEmbedding, hb]; rfl
      rw [List.map_cons, rowInsert_cons_of_eq_some _ hb, rowInsert_cons_of_eq_some _ hb',
        List.map_cons, rowBump_map_orderEmbedding, ih b]

private lemma robinsonSchensted_fst_map_orderEmbedding {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] (e : α ↪o β) (l : List α) :
    (robinsonSchensted (l.map e)).1 = (robinsonSchensted l).1.map (List.map e) := by
  induction l using List.reverseRecOn with
  | nil => simp [robinsonSchensted_nil]
  | append_singleton l a ih =>
    rw [List.map_append, List.map_singleton, robinsonSchensted_append_singleton,
      robinsonSchensted_append_singleton, ih, rowInsert_map_orderEmbedding]

private lemma knuthRel_map_orderEmbedding {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) {u v : FreeMonoid α} (h : KnuthRel α u v) :
    KnuthRel β (FreeMonoid.map e u) (FreeMonoid.map e v) := by
  rcases h with @⟨x, y, z, hxy, hyz⟩ | @⟨x, y, z, hxy, hyz⟩
  · simpa only [map_mul, FreeMonoid.map_of] using
      KnuthRel.xzy (e.map_rel_iff.mpr hxy) (e.lt_iff_lt.mpr hyz)
  · simpa only [map_mul, FreeMonoid.map_of] using
      KnuthRel.yxz (e.lt_iff_lt.mpr hxy) (e.map_rel_iff.mpr hyz)

private lemma freeMonoid_lift_of_comp {α : Type u} {β : Type v} [LinearOrder β] (f : α → β)
    (w : FreeMonoid α) : FreeMonoid.lift (fun a => of (f a)) w = mk (FreeMonoid.map f w) := by
  induction w with
  | one => simp
  | of a => simp [FreeMonoid.lift_eval_of]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]

/-- Functorial monoid homomorphism `Plactic α →* Plactic β` induced by an order embedding
`e : α ↪o β`. -/
def mapEmb {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β] (e : α ↪o β) :
    Plactic α →* Plactic β :=
  lift (fun a => of (e a)) fun u v huv => by
    rw [freeMonoid_lift_of_comp, freeMonoid_lift_of_comp]
    exact mk_eq_mk_of_rel (knuthRel_map_orderEmbedding e huv)

/-- Evaluating `Plactic.mapEmb e` on a generator `of a`. -/
@[simp]
theorem mapEmb_of {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β] (e : α ↪o β) (a : α) :
    mapEmb e (of a) = of (e a) := by
  dsimp only [mapEmb]
  exact lift_of _ _ a

/-- Evaluating `Plactic.mapEmb e` on a word representative `mk w`. -/
@[simp]
theorem mapEmb_mk {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (w : FreeMonoid α) : mapEmb e (mk w) = mk (FreeMonoid.map e w) := by
  dsimp only [mapEmb]
  rw [lift_mk, freeMonoid_lift_of_comp]

/-- Applying `Plactic.mapEmb e` maps `tableauOf` entrywise by `e`. -/
theorem tableauOf_mapEmb {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (x : Plactic α) : (tableauOf (mapEmb e x)).1 = (tableauOf x).1.map (List.map e) := by
  induction x with
  | h w =>
    rw [mapEmb_mk, tableauOf_mk, tableauOf_mk, FreeMonoid.toList_map]
    exact robinsonSchensted_fst_map_orderEmbedding e w.toList

/-- Every order embedding `e : α ↪o β` induces an injective monoid homomorphism
`Plactic.mapEmb e : Plactic α →* Plactic β`. -/
theorem mapEmb_injective {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β] (e : α ↪o β) :
    Function.Injective (mapEmb e) := by
  intro x y hxy
  have htab := congrArg (fun z => (tableauOf z).1) hxy
  rw [tableauOf_mapEmb, tableauOf_mapEmb] at htab
  have hlist : (tableauOf x).1 = (tableauOf y).1 :=
    (List.map_injective_iff.mpr (List.map_injective_iff.mpr e.injective)) htab
  exact tableauEquiv.injective (Subtype.ext hlist)

/-- Canonical injective monoid embedding `Plactic (Fin m) →* Plactic (Fin n)` for `m ≤ n`. -/
def finEmbed {m n : ℕ} (h : m ≤ n) : Plactic (Fin m) →* Plactic (Fin n) :=
  mapEmb (OrderEmbedding.ofStrictMono (Fin.castLE h) fun _ _ hab => hab)

/-- Evaluating `Plactic.finEmbed h` on a generator `of i`. -/
@[simp]
theorem finEmbed_of {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    finEmbed h (of i) = of (Fin.castLE h i) := by
  dsimp only [finEmbed]
  exact mapEmb_of _ i

/-- The embedding `Plactic.finEmbed h` is injective. -/
theorem finEmbed_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (finEmbed h) :=
  mapEmb_injective _

/-- Canonical injective monoid embedding `Plactic (Fin n) →* Plactic ℕ`. -/
def finNatEmbed (n : ℕ) : Plactic (Fin n) →* Plactic ℕ :=
  mapEmb (OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono)

/-- Evaluating `Plactic.finNatEmbed n` on a generator `of i`. -/
@[simp]
theorem finNatEmbed_of (n : ℕ) (i : Fin n) :
    finNatEmbed n (of i) = of i.val := by
  dsimp only [finNatEmbed]
  exact mapEmb_of _ i

/-- The embedding `Plactic.finNatEmbed n` is injective. -/
theorem finNatEmbed_injective (n : ℕ) : Function.Injective (finNatEmbed n) :=
  mapEmb_injective _

private lemma exists_list_fin_lift (l : List ℕ) :
    ∃ n : ℕ, ∃ l₀ : List (Fin n), l₀.map Fin.val = l := by
  induction l with
  | nil => exact ⟨0, [], rfl⟩
  | cons a l ih =>
    obtain ⟨n, l₀, hl⟩ := ih
    let m := max n (a + 1)
    refine ⟨m, ⟨a, by omega⟩ :: l₀.map (Fin.castLE (le_max_left n (a + 1))), ?_⟩
    simp [List.map_map, Function.comp_def, hl]

/-- Every element of `Plactic ℕ` lies in the image of `Plactic.finNatEmbed n` for some `n`. -/
theorem exists_finRank_lift (x : Plactic ℕ) :
    ∃ n : ℕ, ∃ x₀ : Plactic (Fin n), finNatEmbed n x₀ = x := by
  induction x with
  | h w =>
    obtain ⟨n, l₀, hl⟩ := exists_list_fin_lift w.toList
    refine ⟨n, mk (FreeMonoid.ofList l₀), ?_⟩
    rw [finNatEmbed, mapEmb_mk]
    congr 1
    ext1
    simpa [FreeMonoid.toList_map] using hl

/-- Any two elements of `Plactic ℕ` simultaneously lift into `Plactic (Fin n)` for some common
finite rank `n`. -/
theorem exists_finRank_lift₂ (x y : Plactic ℕ) :
    ∃ n : ℕ, ∃ x₀ y₀ : Plactic (Fin n), finNatEmbed n x₀ = x ∧ finNatEmbed n y₀ = y := by
  obtain ⟨m, x₀, hx⟩ := exists_finRank_lift x
  obtain ⟨k, y₀, hy⟩ := exists_finRank_lift y
  refine ⟨max m k, finEmbed (le_max_left m k) x₀, finEmbed (le_max_right m k) y₀, ?_, ?_⟩
  · rw [← hx]
    induction x₀ with
    | h w =>
      simp only [finNatEmbed, finEmbed, mapEmb_mk]
      congr 1
      ext1
      simp only [FreeMonoid.toList_map, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro _ _
      rfl
  · rw [← hy]
    induction y₀ with
    | h w =>
      simp only [finNatEmbed, finEmbed, mapEmb_mk]
      congr 1
      ext1
      simp only [FreeMonoid.toList_map, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro _ _
      rfl

/-- The union over all `n : ℕ` of the finite-rank Knuth relations pushed forward along `Fin.val`
into `FreeMonoid ℕ`. -/
def KnuthUnionRel (u v : FreeMonoid ℕ) : Prop :=
  ∃ n : ℕ, ∃ u' v' : FreeMonoid (Fin n),
    u = FreeMonoid.map Fin.val u' ∧ v = FreeMonoid.map Fin.val v' ∧ KnuthRel (Fin n) u' v'

/-- The union of all finite-rank Knuth relations coincides with `KnuthRel ℕ`. -/
theorem knuthUnionRel_iff_knuthRel {u v : FreeMonoid ℕ} :
    KnuthUnionRel u v ↔ KnuthRel ℕ u v := by
  constructor
  · rintro ⟨n, u', v', rfl, rfl, hrel⟩
    exact knuthRel_map_orderEmbedding
      (OrderEmbedding.ofStrictMono Fin.val Fin.val_strictMono) hrel
  · intro huv
    rcases huv with @⟨x, y, z, hxy, hyz⟩ | @⟨x, y, z, hxy, hyz⟩
    · let n := max x (max y z) + 1
      let x' : Fin n := ⟨x, by omega⟩
      let y' : Fin n := ⟨y, by omega⟩
      let z' : Fin n := ⟨z, by omega⟩
      refine ⟨n, FreeMonoid.of x' * FreeMonoid.of z' * FreeMonoid.of y',
        FreeMonoid.of z' * FreeMonoid.of x' * FreeMonoid.of y', ?_, ?_, .xzy hxy hyz⟩
      · simp [map_mul, x', y', z']
      · simp [map_mul, x', y', z']
    · let n := max x (max y z) + 1
      let x' : Fin n := ⟨x, by omega⟩
      let y' : Fin n := ⟨y, by omega⟩
      let z' : Fin n := ⟨z, by omega⟩
      refine ⟨n, FreeMonoid.of y' * FreeMonoid.of x' * FreeMonoid.of z',
        FreeMonoid.of y' * FreeMonoid.of z' * FreeMonoid.of x', ?_, ?_, .yxz hxy hyz⟩
      · simp [map_mul, x', y', z']
      · simp [map_mul, x', y', z']

private lemma freeMonoid_lift_presented_of (rels : FreeMonoid ℕ → FreeMonoid ℕ → Prop)
    (w : FreeMonoid ℕ) :
    FreeMonoid.lift (PresentedMonoid.of rels) w = PresentedMonoid.mk rels w := by
  induction w with
  | one => simp
  | of a =>
    rw [FreeMonoid.lift_eval_of]
    rfl
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]

private lemma freeMonoid_lift_plactic_of (w : FreeMonoid ℕ) :
    FreeMonoid.lift (of (α := ℕ)) w = mk w := by
  induction w with
  | one => simp
  | of a => simp [FreeMonoid.lift_eval_of]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]

/-- Canonical monoid isomorphism identifying `Plactic ℕ` with the presentation of `ℕ` modulo the
union of all finite-rank Knuth relations `Plactic.KnuthUnionRel`. -/
def natUnionPresentationEquiv : Plactic ℕ ≃* PresentedMonoid KnuthUnionRel where
  toFun := lift (PresentedMonoid.of KnuthUnionRel) fun u v huv => by
    rw [freeMonoid_lift_presented_of, freeMonoid_lift_presented_of]
    exact PresentedMonoid.mk_eq_mk_of_rel (knuthUnionRel_iff_knuthRel.mpr huv)
  invFun := PresentedMonoid.lift of fun u v huv => by
    rw [freeMonoid_lift_plactic_of, freeMonoid_lift_plactic_of]
    exact mk_eq_mk_of_rel (knuthUnionRel_iff_knuthRel.mp huv)
  left_inv x := by
    induction x with
    | h w =>
      induction w with
      | one => simp
      | of a =>
        change PresentedMonoid.lift of _ (lift (PresentedMonoid.of KnuthUnionRel) _ (of a)) = of a
        rw [lift_of, PresentedMonoid.lift_of]
      | mul u v ihu ihv =>
        change PresentedMonoid.lift of _
          (lift (PresentedMonoid.of KnuthUnionRel) _ (mk u * mk v)) = mk u * mk v
        rw [map_mul, map_mul]
        exact congrArg₂ (· * ·) ihu ihv
  right_inv y := by
    induction y with
    | h w =>
      induction w with
      | one => simp
      | of a =>
        change lift (PresentedMonoid.of KnuthUnionRel) _
          (PresentedMonoid.lift of _ (PresentedMonoid.of KnuthUnionRel a)) =
          PresentedMonoid.of KnuthUnionRel a
        rw [PresentedMonoid.lift_of, lift_of]
      | mul u v ihu ihv =>
        change lift (PresentedMonoid.of KnuthUnionRel) _
          (PresentedMonoid.lift of _ (PresentedMonoid.mk KnuthUnionRel u *
            PresentedMonoid.mk KnuthUnionRel v)) =
          PresentedMonoid.mk KnuthUnionRel u * PresentedMonoid.mk KnuthUnionRel v
        rw [map_mul, map_mul]
        exact congrArg₂ (· * ·) ihu ihv
  map_mul' := map_mul _

end Embeddings

end Plactic

end FreeMonoid
