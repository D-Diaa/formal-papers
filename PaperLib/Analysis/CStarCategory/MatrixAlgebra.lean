module

public import PaperLib.Analysis.CStarCategory.AdditiveHull
public import PaperLib.Analysis.CStarCategory.Unitization
public import TauCeti.Analysis.CStarAlgebra.Completion

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Matrix $C^*$-Algebra of a $C^*$-Category

This module constructs the matrix $C^*$-algebra `A.matrixCStarAlgebra` of a (possibly non-unital)
complex $C^*$-category `A`, realized both as the $C^*$-algebra norm completion of
`FinitelySupportedMatrix A` and as the inductive limit
$\varinjlim_{\mathbf{x}} M_{\mathbf{x}}(\mathcal{A})$ of `A.endMatrixAlgebra xs`.

## Main declarations

* `CStarCategory.endMatrixAlgebra`, `CStarCategory.endMatrixEmbed`,
  `CStarCategory.norm_endMatrixEmbed`, `CStarCategory.endMatrixEmbedOfSubset`,
  `CStarCategory.norm_endMatrixEmbedOfSubset`
* `CStarCategory.FinitelySupportedMatrix`,
  `CStarCategory.FinitelySupportedMatrix.endMatrixToPreMat`,
  `CStarCategory.FinitelySupportedMatrix.norm_endMatrixToPreMat`,
  `CStarCategory.FinitelySupportedMatrix.norm_single`
* `CStarCategory.matrixCStarAlgebra`, `CStarCategory.instNonUnitalCStarAlgebraMatrixCStarAlgebra`,
  `CStarCategory.toMatrixCStarAlgebra`, `CStarCategory.endMatrixToMat`,
  `CStarCategory.norm_endMatrixToMat`, `CStarCategory.endMatrixToMat_comp_embed`,
* `CStarCategory.liftMatrixCStarAlgebra`,
  `CStarCategory.liftMatrixCStarAlgebra_comp_endMatrixToMat`,
  `CStarCategory.liftMatrixCStarAlgebra_unique`
* `CStarCategory.entryToMat`, `CStarCategory.norm_entryToMat`, `CStarCategory.entryToMat_mul_same`,
  `CStarCategory.entryToMat_mul_of_ne`, `CStarCategory.star_entryToMat`,
  `CStarCategory.dense_span_range_entryToMat`, `CStarCategory.entryMat`
* `CStarCategory.matrixCStarAlgebra_exists_unit_iff`,
  `CStarCategory.matrixCStarAlgebra_exists_unit_iff_of_nontrivial`
* `CStarCategory.matrixCStarAlgebraComplexEquiv`,
  `CStarCategory.not_exists_unit_matrixCStarAlgebra_discrete_nat`,
  `CStarCategory.exists_unit_matrixCStarAlgebra_infinite_zero_objs`
-/

@[expose] public section

universe u v w

namespace CStarCategory

/-! ### Finite endomorphism matrix $C^*$-algebras and list-inclusion monomorphisms -/

section EndMatrixAlgebra

/-- The finite endomorphism matrix $C^*$-algebra `M_xs(A) = A.additiveHull.Hom xs xs` attached to
a finite list `xs : List A.Obj`. -/
abbrev endMatrixAlgebra (A : CStarCategory.{u, v}) (xs : List A.Obj) : Type v :=
  AdditiveHullHom A xs xs

/-- Non-unital normed ring structure on `AdditiveHullHom A xs xs`. -/
noncomputable instance instNonUnitalNormedRingEndMatrix (A : CStarCategory.{u, v})
    (xs : List A.Obj) : NonUnitalNormedRing (A.endMatrixAlgebra xs) :=
  { AdditiveHullHom.instNormedAddCommGroup xs xs with
    mul := AdditiveHullHom.comp A
    left_distrib := AdditiveHullHom.comp_add
    right_distrib := AdditiveHullHom.add_comp
    zero_mul := fun _ ↦ by ext k i; change (AdditiveHullHom.comp A 0 _).entry k i = 0; simp
    mul_zero := fun _ ↦ by ext k i; change (AdditiveHullHom.comp A _ 0).entry k i = 0; simp
    mul_assoc := AdditiveHullHom.comp_assoc
    norm_mul_le := AdditiveHullHom.norm_comp_le }

/-- $*$-ring structure on `AdditiveHullHom A xs xs`. -/
instance instStarRingEndMatrix (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    StarRing (A.endMatrixAlgebra xs) where
  star := AdditiveHullHom.starHom A
  star_involutive := AdditiveHullHom.starHom_involutive
  star_mul := AdditiveHullHom.starHom_comp
  star_add := AdditiveHullHom.starHom_add

/-- Scalar tower `ℂ` on `AdditiveHullHom A xs xs`. -/
instance instIsScalarTowerEndMatrix (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    IsScalarTower ℂ (A.endMatrixAlgebra xs) (A.endMatrixAlgebra xs) :=
  ⟨AdditiveHullHom.smul_comp⟩

/-- Scalar commutativity `ℂ` on `AdditiveHullHom A xs xs`. -/
instance instSMulCommClassEndMatrix (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    SMulCommClass ℂ (A.endMatrixAlgebra xs) (A.endMatrixAlgebra xs) :=
  ⟨fun c f g ↦ (AdditiveHullHom.comp_smul c f g).symm⟩

/-- Complex $*$-module structure on `AdditiveHullHom A xs xs`. -/
instance instStarModuleEndMatrix (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    StarModule ℂ (A.endMatrixAlgebra xs) :=
  ⟨AdditiveHullHom.starHom_smul⟩

/-- $C^*$-ring structure on `AdditiveHullHom A xs xs`. -/
instance instCStarRingEndMatrix (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    CStarRing (A.endMatrixAlgebra xs) where
  norm_mul_self_le f := by
    change ‖f‖ * ‖f‖ ≤ ‖AdditiveHullHom.comp A (AdditiveHullHom.starHom A f) f‖
    rw [AdditiveHullHom.norm_star_comp_self, sq]

/-- Non-unital $C^*$-algebra structure on `AdditiveHullHom A xs xs`. -/
noncomputable instance instNonUnitalCStarAlgebraEndMatrix (A : CStarCategory.{u, v})
    (xs : List A.Obj) : NonUnitalCStarAlgebra (A.endMatrixAlgebra xs) where

/-- Unital normed ring structure on `AdditiveHullHom A xs xs` when `[A.HasIdentities]`. -/
noncomputable instance instNormedRingEndMatrix (A : CStarCategory.{u, v}) [A.HasIdentities]
    (xs : List A.Obj) : NormedRing (A.endMatrixAlgebra xs) :=
  { instNonUnitalNormedRingEndMatrix A xs with
    one := AdditiveHullHom.idHom xs
    one_mul := AdditiveHullHom.idHom_comp
    mul_one := AdditiveHullHom.comp_idHom
    natCast := fun n ↦ (n : ℂ) • AdditiveHullHom.idHom xs
    natCast_zero := by simp
    natCast_succ := fun n ↦ by simp [add_smul]; rfl
    intCast := fun n ↦ (n : ℂ) • AdditiveHullHom.idHom xs
    intCast_ofNat := fun n ↦ by simp; rfl
    intCast_negSucc := fun n ↦ by
      change (Int.negSucc n : ℂ) • _ = -(((n + 1 : ℕ) : ℂ) • _); rw [Int.cast_negSucc, neg_smul] }

/-- Unital normed complex algebra structure on `AdditiveHullHom A xs xs` when
`[A.HasIdentities]`. -/
noncomputable instance instNormedAlgebraEndMatrix (A : CStarCategory.{u, v}) [A.HasIdentities]
    (xs : List A.Obj) : NormedAlgebra ℂ (A.endMatrixAlgebra xs) :=
  { Algebra.ofModule AdditiveHullHom.smul_comp AdditiveHullHom.comp_smul with
    norm_smul_le := norm_smul_le }

/-- Unital $C^*$-algebra structure on `AdditiveHullHom A xs xs` when `[A.HasIdentities]`. -/
noncomputable instance instCStarAlgebraEndMatrix (A : CStarCategory.{u, v}) [A.HasIdentities]
    (xs : List A.Obj) : CStarAlgebra (A.endMatrixAlgebra xs) where

variable {A : CStarCategory.{u, v}}

lemma endMatrixAlgebra_mul_def {xs : List A.Obj} (f g : A.endMatrixAlgebra xs) :
    f * g = AdditiveHullHom.comp A f g := rfl
lemma endMatrixAlgebra_star_def {xs : List A.Obj} (f : A.endMatrixAlgebra xs) :
    star f = AdditiveHullHom.starHom A f := rfl
lemma endMatrixAlgebra_one_def [A.HasIdentities] {xs : List A.Obj} :
    (1 : A.endMatrixAlgebra xs) = AdditiveHullHom.idHom xs := rfl

/-- Isometric $*$-algebra monomorphism `A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] A.endMatrixAlgebra ys`
induced by an object-preserving index injection `emb : Fin xs.length ↪ Fin ys.length`. -/
noncomputable def endMatrixEmbed {xs ys : List A.Obj}
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i) :
    A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] A.endMatrixAlgebra ys where
  toFun := AdditiveHullHom.embedHom emb h emb h
  map_zero' := AdditiveHullHom.embedHom_zero emb h emb h
  map_add' := AdditiveHullHom.embedHom_add emb h emb h
  map_smul' := AdditiveHullHom.embedHom_smul emb h emb h
  map_mul' f g := (AdditiveHullHom.embedHom_comp emb h emb h emb h f g).symm
  map_star' f := (AdditiveHullHom.embedHom_starHom emb h emb h f).symm

lemma endMatrixEmbed_def {xs ys : List A.Obj} (emb : Fin xs.length ↪ Fin ys.length)
    (h : ∀ i, ys.get (emb i) = xs.get i) (f : A.endMatrixAlgebra xs) :
    endMatrixEmbed emb h f = AdditiveHullHom.embedHom emb h emb h f := rfl
@[simp, grind =] lemma endMatrixEmbed_apply {xs ys : List A.Obj}
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i)
    (f : A.endMatrixAlgebra xs) (j i : Fin xs.length) :
    (endMatrixEmbed emb h f).entry (emb j) (emb i) =
      AdditiveHullHom.castHom (h i).symm (h j).symm (f.entry j i) :=
  AdditiveHullHom.embedHom_apply emb h emb h f j i
@[simp] lemma endMatrixEmbed_apply_of_not_mem_left {xs ys : List A.Obj}
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i)
    (f : A.endMatrixAlgebra xs) {l : Fin ys.length} (k : Fin ys.length)
    (hl : ¬ ∃ j : Fin xs.length, emb j = l) : (endMatrixEmbed emb h f).entry l k = 0 :=
  AdditiveHullHom.embedHom_apply_of_not_mem_left emb h emb h f k hl
@[simp] lemma endMatrixEmbed_apply_of_not_mem_right {xs ys : List A.Obj}
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i)
    (f : A.endMatrixAlgebra xs) (l : Fin ys.length) {k : Fin ys.length}
    (hk : ¬ ∃ i : Fin xs.length, emb i = k) : (endMatrixEmbed emb h f).entry l k = 0 :=
  AdditiveHullHom.embedHom_apply_of_not_mem_right emb h emb h f l hk

/-- Every list-inclusion embedding `endMatrixEmbed emb h` is injective. -/
theorem endMatrixEmbed_injective {xs ys : List A.Obj}
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i) :
    Function.Injective (endMatrixEmbed (A := A) emb h) :=
  AdditiveHullHom.embedHom_injective emb h emb h

/-- Every list-inclusion embedding `endMatrixEmbed emb h` is isometric. -/
@[simp, grind =] theorem norm_endMatrixEmbed {xs ys : List A.Obj}
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i)
    (f : A.endMatrixAlgebra xs) : ‖endMatrixEmbed emb h f‖ = ‖f‖ :=
  NonUnitalStarAlgHom.norm_map (endMatrixEmbed emb h) (endMatrixEmbed_injective emb h) f

/-- Every list-inclusion embedding `endMatrixEmbed emb h` is an isometry. -/
theorem isometry_endMatrixEmbed {xs ys : List A.Obj}
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i) :
    Isometry (endMatrixEmbed (A := A) emb h) :=
  AddMonoidHomClass.isometry_of_norm (endMatrixEmbed emb h) (norm_endMatrixEmbed emb h)

private lemma castHom_trans {a b c d e f' : A.Obj} (hab : a = b) (hbc : b = c)
    (hde : d = e) (hef : e = f') (m : A.Hom a d) :
    AdditiveHullHom.castHom hbc hef (AdditiveHullHom.castHom hab hde m) =
      AdditiveHullHom.castHom (hab.trans hbc) (hde.trans hef) m := by subst hab hbc hde hef; rfl

/-- Composition law for list-inclusion embeddings `endMatrixEmbed`. -/
theorem endMatrixEmbed_comp {xs ys zs : List A.Obj}
    (emb₁ : Fin xs.length ↪ Fin ys.length) (h₁ : ∀ i, ys.get (emb₁ i) = xs.get i)
    (emb₂ : Fin ys.length ↪ Fin zs.length) (h₂ : ∀ j, zs.get (emb₂ j) = ys.get j)
    (f : A.endMatrixAlgebra xs) :
    endMatrixEmbed emb₂ h₂ (endMatrixEmbed emb₁ h₁ f) =
      endMatrixEmbed (emb₁.trans emb₂) (fun i ↦ (h₂ (emb₁ i)).trans (h₁ i)) f := by
  let emb₁₂ := emb₁.trans emb₂
  let h₁₂ : ∀ i, zs.get (emb₁₂ i) = xs.get i := fun i ↦ (h₂ (emb₁ i)).trans (h₁ i)
  change _ = endMatrixEmbed emb₁₂ h₁₂ f; ext l k
  rcases Classical.em (∃ j, emb₂ j = l) with ⟨j, rfl⟩ | hl
  · rcases Classical.em (∃ i, emb₂ i = k) with ⟨i, rfl⟩ | hk
    · rcases Classical.em (∃ j', emb₁ j' = j) with ⟨j', rfl⟩ | hj'
      · rcases Classical.em (∃ i', emb₁ i' = i) with ⟨i', rfl⟩ | hi'
        · rw [endMatrixEmbed_apply, endMatrixEmbed_apply]
          exact (castHom_trans _ _ _ _ _).trans (endMatrixEmbed_apply emb₁₂ h₁₂ f j' i').symm
        · rw [endMatrixEmbed_apply, endMatrixEmbed_apply_of_not_mem_right _ _ _ _ hi',
            AdditiveHullHom.castHom_zero, endMatrixEmbed_apply_of_not_mem_right _ _ _ _
              (fun ⟨i', hi''⟩ ↦ hi' ⟨i', emb₂.injective hi''⟩)]
      · rw [endMatrixEmbed_apply, endMatrixEmbed_apply_of_not_mem_left _ _ _ _ hj',
          AdditiveHullHom.castHom_zero, endMatrixEmbed_apply_of_not_mem_left _ _ _ _
            (fun ⟨j', hj''⟩ ↦ hj' ⟨j', emb₂.injective hj''⟩)]
    · rw [endMatrixEmbed_apply_of_not_mem_right _ _ _ _ hk,
        endMatrixEmbed_apply_of_not_mem_right _ _ _ _ (fun ⟨i', hi'⟩ ↦ hk ⟨emb₁ i', hi'⟩)]
  · rw [endMatrixEmbed_apply_of_not_mem_left _ _ _ _ hl,
      endMatrixEmbed_apply_of_not_mem_left _ _ _ _ (fun ⟨j', hj'⟩ ↦ hl ⟨emb₁ j', hj'⟩)]

/-- Canonical index embedding `Fin xs.length ↪ Fin ys.length` induced by `xs ⊆ ys` when
`xs.Nodup`. -/
noncomputable def subsetEmb {α : Type u} {xs ys : List α} (hxs : xs.Nodup) (hsub : xs ⊆ ys) :
    Fin xs.length ↪ Fin ys.length := by
  classical
  exact ⟨fun i ↦ Classical.choose (List.mem_iff_get.mp (hsub (xs.get_mem i))), fun i j hij ↦
    hxs.get_inj_iff.mp
      ((Classical.choose_spec (List.mem_iff_get.mp (hsub (xs.get_mem i)))).symm.trans
        ((congrArg ys.get hij).trans
          (Classical.choose_spec (List.mem_iff_get.mp (hsub (xs.get_mem j))))))⟩

lemma subsetEmb_get {α : Type u} {xs ys : List α} (hxs : xs.Nodup)
    (hsub : xs ⊆ ys) (i : Fin xs.length) : ys.get (subsetEmb hxs hsub i) = xs.get i :=
  Classical.choose_spec (List.mem_iff_get.mp (hsub (xs.get_mem i)))

@[simp, grind =] lemma subsetEmb_getElem {α : Type u} {xs ys : List α} (hxs : xs.Nodup)
    (hsub : xs ⊆ ys) (i : Fin xs.length) : ys[(subsetEmb hxs hsub i : ℕ)] = xs[(i : ℕ)] := by
  simpa only [← List.get_eq_getElem] using subsetEmb_get hxs hsub i

/-- Canonical isometric $*$-algebra monomorphism
`A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] A.endMatrixAlgebra ys` for non-repeating lists `xs ⊆ ys`. -/
noncomputable def endMatrixEmbedOfSubset {xs ys : List A.Obj} (hxs : xs.Nodup) (hsub : xs ⊆ ys) :
    A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] A.endMatrixAlgebra ys :=
  endMatrixEmbed (subsetEmb hxs hsub) (subsetEmb_get hxs hsub)

lemma endMatrixEmbedOfSubset_def {xs ys : List A.Obj} (hxs : xs.Nodup) (hsub : xs ⊆ ys) :
    endMatrixEmbedOfSubset (A := A) hxs hsub =
      endMatrixEmbed (subsetEmb hxs hsub) (subsetEmb_get hxs hsub) := rfl

theorem endMatrixEmbedOfSubset_injective {xs ys : List A.Obj} (hxs : xs.Nodup) (hsub : xs ⊆ ys) :
    Function.Injective (endMatrixEmbedOfSubset (A := A) hxs hsub) := endMatrixEmbed_injective _ _

@[simp, grind =] theorem norm_endMatrixEmbedOfSubset {xs ys : List A.Obj}
    (hxs : xs.Nodup) (hsub : xs ⊆ ys) (f : A.endMatrixAlgebra xs) :
    ‖endMatrixEmbedOfSubset hxs hsub f‖ = ‖f‖ := norm_endMatrixEmbed _ _ f

theorem endMatrixEmbedOfSubset_eq_endMatrixEmbed {xs ys : List A.Obj}
    (hxs : xs.Nodup) (hys : ys.Nodup) (hsub : xs ⊆ ys)
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i) :
    endMatrixEmbed emb h = endMatrixEmbedOfSubset hxs hsub := by
  have hemb : emb = subsetEmb hxs hsub := DFunLike.ext emb (subsetEmb hxs hsub) fun i ↦
    hys.get_inj_iff.mp ((h i).trans (subsetEmb_get hxs hsub i).symm)
  subst hemb; rfl

/-- Transitivity of subset embeddings `endMatrixEmbedOfSubset` on duplicate-free lists. -/
theorem endMatrixEmbedOfSubset_comp {xs ys zs : List A.Obj}
    (hxs : xs.Nodup) (hys : ys.Nodup) (hzs : zs.Nodup)
    (hsub₁ : xs ⊆ ys) (hsub₂ : ys ⊆ zs) (f : A.endMatrixAlgebra xs) :
    endMatrixEmbedOfSubset hys hsub₂ (endMatrixEmbedOfSubset hxs hsub₁ f) =
      endMatrixEmbedOfSubset hxs (fun _ hx ↦ hsub₂ (hsub₁ hx)) f := by
  change endMatrixEmbed _ _ (endMatrixEmbed _ _ f) = _; rw [endMatrixEmbed_comp]
  exact congrArg (fun φ : A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] A.endMatrixAlgebra zs ↦ φ f)
    (endMatrixEmbedOfSubset_eq_endMatrixEmbed hxs hzs (fun _ hx ↦ hsub₂ (hsub₁ hx)) _ _)

end EndMatrixAlgebra

/-! ### Pre-$C^*$-algebra of finitely supported matrices -/

/-- Finitely supported `(A.Obj × A.Obj)`-indexed matrices with `(x, y)`-entry in `A.Hom x y`. -/
@[ext]
structure FinitelySupportedMatrix (A : CStarCategory.{u, v}) : Type (max u v) where
  /-- Underlying finitely supported dependent function on `A.Obj × A.Obj`. -/
  toDFinsupp : Π₀ p : A.Obj × A.Obj, A.Hom p.1 p.2

namespace FinitelySupportedMatrix
section Algebraic
variable {A : CStarCategory.{u, v}}

/-- The `(x, y)`-entry of a finitely supported matrix `M` in `A.Hom x y`. -/
def entry (M : FinitelySupportedMatrix A) (x y : A.Obj) : A.Hom x y := M.toDFinsupp (x, y)

lemma entry_def (M : FinitelySupportedMatrix A) (x y : A.Obj) :
    M.entry x y = M.toDFinsupp (x, y) := rfl
@[ext] lemma ext_entry {M N : FinitelySupportedMatrix A}
    (h : ∀ x y : A.Obj, M.entry x y = N.entry x y) : M = N :=
  FinitelySupportedMatrix.ext (DFinsupp.ext fun p ↦ h p.1 p.2)

/-- Finitely supported matrix with a single nonzero entry `a : A.Hom x y` at `(x, y)`. -/
noncomputable def single (x y : A.Obj) (a : A.Hom x y) : FinitelySupportedMatrix A := by
  classical exact ⟨DFinsupp.single (β := fun p : A.Obj × A.Obj ↦ A.Hom p.1 p.2) (x, y) a⟩

lemma single_entry (x y x' y' : A.Obj) (a : A.Hom x y) :
    (single x y a).entry x' y' =
      @dite _ (x = x' ∧ y = y') (Classical.propDecidable _)
        (fun h ↦ AdditiveHullHom.castHom h.1 h.2 a) (fun _ ↦ 0) := by
  classical
  change DFinsupp.single (β := fun p : A.Obj × A.Obj ↦ A.Hom p.1 p.2) (x, y) a (x', y') = _
  rw [DFinsupp.single_apply]; split_ifs with h₁ h₂ h₃
  · rcases h₂ with ⟨rfl, rfl⟩; rfl
  · exact absurd ⟨congrArg Prod.fst h₁, congrArg Prod.snd h₁⟩ h₂
  · exact absurd (Prod.ext h₃.1 h₃.2) h₁
  · rfl
@[simp, grind =] lemma single_entry_self (x y : A.Obj) (a : A.Hom x y) :
    (single x y a).entry x y = a := by
  rw [single_entry]; split_ifs with h; exacts [rfl, absurd ⟨rfl, rfl⟩ h]
@[simp] lemma single_entry_of_ne {x y x' y' : A.Obj} (h : (x, y) ≠ (x', y'))
    (a : A.Hom x y) : (single x y a).entry x' y' = 0 := by
  rw [single_entry]; split_ifs with h'; exacts [absurd (Prod.ext h'.1 h'.2) h, rfl]

instance : Zero (FinitelySupportedMatrix A) := ⟨⟨0⟩⟩
instance : Add (FinitelySupportedMatrix A) := ⟨fun M N ↦ ⟨M.toDFinsupp + N.toDFinsupp⟩⟩
instance : Neg (FinitelySupportedMatrix A) := ⟨fun M ↦ ⟨-M.toDFinsupp⟩⟩
instance : SMul ℂ (FinitelySupportedMatrix A) := ⟨fun c M ↦ ⟨c • M.toDFinsupp⟩⟩

/-- Additive commutative group structure on `FinitelySupportedMatrix A`. -/
instance instAddCommGroup : AddCommGroup (FinitelySupportedMatrix A) where
  add_assoc _ _ _ := FinitelySupportedMatrix.ext (add_assoc _ _ _)
  zero_add _ := FinitelySupportedMatrix.ext (zero_add _)
  add_zero _ := FinitelySupportedMatrix.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := FinitelySupportedMatrix.ext (neg_add_cancel _)
  add_comm _ _ := FinitelySupportedMatrix.ext (add_comm _ _)

/-- Complex vector space structure on `FinitelySupportedMatrix A`. -/
instance instModule : Module ℂ (FinitelySupportedMatrix A) where
  one_smul _ := FinitelySupportedMatrix.ext (one_smul ℂ _)
  mul_smul _ _ _ := FinitelySupportedMatrix.ext (mul_smul _ _ _)
  smul_zero _ := FinitelySupportedMatrix.ext (smul_zero _)
  smul_add _ _ _ := FinitelySupportedMatrix.ext (smul_add _ _ _)
  add_smul _ _ _ := FinitelySupportedMatrix.ext (add_smul _ _ _)
  zero_smul _ := FinitelySupportedMatrix.ext (zero_smul ℂ _)

@[simp, grind =] lemma zero_entry (x y : A.Obj) :
    (0 : FinitelySupportedMatrix A).entry x y = 0 := rfl
@[simp, grind =] lemma add_entry (M N : FinitelySupportedMatrix A) (x y : A.Obj) :
    (M + N).entry x y = M.entry x y + N.entry x y := rfl
@[simp, grind =] lemma neg_entry (M : FinitelySupportedMatrix A) (x y : A.Obj) :
    (-M).entry x y = -M.entry x y := rfl
@[simp, grind =] lemma sub_entry (M N : FinitelySupportedMatrix A) (x y : A.Obj) :
    (M - N).entry x y = M.entry x y - N.entry x y := by
  rw [sub_eq_add_neg, add_entry, neg_entry, sub_eq_add_neg]
@[simp, grind =] lemma smul_entry (c : ℂ) (M : FinitelySupportedMatrix A) (x y : A.Obj) :
    (c • M).entry x y = c • M.entry x y := rfl
@[simp, grind =] lemma sum_entry {ι : Type*} (s : Finset ι)
    (M : ι → FinitelySupportedMatrix A) (x y : A.Obj) :
    (∑ i ∈ s, M i).entry x y = ∑ i ∈ s, (M i).entry x y := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma single_zero (x y : A.Obj) : single x y (0 : A.Hom x y) = 0 := by
  ext u v; by_cases h : (x, y) = (u, v)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; simp
  · simp [single_entry_of_ne h]
@[simp, grind =] lemma single_add (x y : A.Obj) (a b : A.Hom x y) :
    single x y (a + b) = single x y a + single x y b := by
  ext u v; by_cases h : (x, y) = (u, v)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; simp
  · simp [single_entry_of_ne h]
@[simp, grind =] lemma single_smul (c : ℂ) (x y : A.Obj) (a : A.Hom x y) :
    single x y (c • a) = c • single x y a := by
  ext u v; by_cases h : (x, y) = (u, v)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; simp
  · simp [single_entry_of_ne h]

/-- Finite set of objects occurring as source or target of a nonzero entry of `M`. -/
noncomputable def objFinset (M : FinitelySupportedMatrix A) : Finset A.Obj := by
  classical exact M.toDFinsupp.support.image Prod.fst ∪ M.toDFinsupp.support.image Prod.snd

lemma mem_objFinset_of_entry_ne_zero {M : FinitelySupportedMatrix A} {x y : A.Obj}
    (h : M.entry x y ≠ 0) : x ∈ M.objFinset ∧ y ∈ M.objFinset := by
  classical
  have hmem : (x, y) ∈ M.toDFinsupp.support := DFinsupp.mem_support_iff.mpr h
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩)⟩

/-- Predicate asserting that every nonzero entry of `M` has both source and target in `xs`. -/
def IsSupportedOn (M : FinitelySupportedMatrix A) (xs : List A.Obj) : Prop :=
  ∀ x y : A.Obj, M.entry x y ≠ 0 → x ∈ xs ∧ y ∈ xs

lemma isSupportedOn_def (M : FinitelySupportedMatrix A) (xs : List A.Obj) :
    M.IsSupportedOn xs = ∀ x y : A.Obj, M.entry x y ≠ 0 → x ∈ xs ∧ y ∈ xs := rfl
@[simp, grind =] lemma isSupportedOn_iff (M : FinitelySupportedMatrix A) (xs : List A.Obj) :
    M.IsSupportedOn xs ↔ ∀ x y : A.Obj, M.entry x y ≠ 0 → x ∈ xs ∧ y ∈ xs := Iff.rfl
lemma isSupportedOn_objFinset_toList (M : FinitelySupportedMatrix A) :
    M.IsSupportedOn M.objFinset.toList := fun _ _ h ↦ by
  simpa [Finset.mem_toList] using mem_objFinset_of_entry_ne_zero h
lemma isSupportedOn_of_subset {M : FinitelySupportedMatrix A} {xs ys : List A.Obj}
    (hsupp : M.IsSupportedOn xs) (hsub : xs ⊆ ys) : M.IsSupportedOn ys :=
  fun x y h ↦ ⟨hsub (hsupp x y h).1, hsub (hsupp x y h).2⟩
lemma isSupportedOn_add {M N : FinitelySupportedMatrix A} {xs : List A.Obj}
    (hM : M.IsSupportedOn xs) (hN : N.IsSupportedOn xs) : (M + N).IsSupportedOn xs := fun x y h ↦ by
  by_cases h1 : M.entry x y = 0; · rw [add_entry, h1, zero_add] at h; exact hN x y h
  · exact hM x y h1

/-- Conjugate-transpose involution on `FinitelySupportedMatrix A`. -/
instance : Star (FinitelySupportedMatrix A) where
  star M := ⟨⟨fun p ↦ A.starHom (M.toDFinsupp (p.2, p.1)),
    M.toDFinsupp.support'.map fun s ↦ ⟨s.1.map Prod.swap, fun p ↦
      (s.2 (p.2, p.1)).imp (fun hm ↦ Multiset.mem_map.mpr ⟨(p.2, p.1), hm, rfl⟩) (fun h0 ↦ by
        change A.starHom (M.toDFinsupp.toFun (p.2, p.1)) = 0; rw [h0, A.starHom_zero])⟩⟩⟩

@[simp, grind =] lemma star_entry (M : FinitelySupportedMatrix A) (x y : A.Obj) :
    (star M).entry x y = A.starHom (M.entry y x) := rfl
lemma isSupportedOn_star {M : FinitelySupportedMatrix A} {xs : List A.Obj}
    (hM : M.IsSupportedOn xs) : (star M).IsSupportedOn xs := fun x y h ↦ by
  rw [star_entry] at h; exact (hM y x (fun h0 ↦ h (by rw [h0, A.starHom_zero]))).symm

/-- Matrix multiplication on `FinitelySupportedMatrix A` matching `AdditiveHullHom.comp`. -/
noncomputable instance : Mul (FinitelySupportedMatrix A) where
  mul M N := by
    classical
    refine ⟨⟨fun p ↦
        ∑ y ∈ N.toDFinsupp.support.image Prod.snd, A.comp (M.entry y p.2) (N.entry p.1 y),
      Trunc.mk ⟨((N.toDFinsupp.support.image Prod.fst) ×ˢ
        (M.toDFinsupp.support.image Prod.snd)).1, fun p ↦ ?_⟩⟩⟩
    by_cases hp : p ∈ (N.toDFinsupp.support.image Prod.fst) ×ˢ (M.toDFinsupp.support.image Prod.snd)
    · exact Or.inl hp
    · right; refine Finset.sum_eq_zero fun y _ ↦ ?_
      rcases not_and_or.mp (Finset.mem_product.not.mp hp) with hx | hz
      · rw [show N.entry p.1 y = 0 from by_contra fun h ↦ hx (Finset.mem_image.mpr
          ⟨(p.1, y), DFinsupp.mem_support_iff.mpr h, rfl⟩), A.comp_zero]
      · rw [show M.entry y p.2 = 0 from by_contra fun h ↦ hz (Finset.mem_image.mpr
          ⟨(y, p.2), DFinsupp.mem_support_iff.mpr h, rfl⟩), A.zero_comp]

lemma mul_entry_eq_sum (M N : FinitelySupportedMatrix A) (x z : A.Obj) (s : Finset A.Obj)
    (hs : ∀ y, M.entry y z ≠ 0 → N.entry x y ≠ 0 → y ∈ s) :
    (M * N).entry x z = ∑ y ∈ s, A.comp (M.entry y z) (N.entry x y) := by
  classical
  change ∑ y ∈ N.toDFinsupp.support.image Prod.snd, A.comp (M.entry y z) (N.entry x y) = _
  refine (Finset.sum_subset_zero_on_sdiff Finset.subset_union_right (fun y hy ↦ ?_)
    fun _ _ ↦ rfl).trans (Finset.sum_subset_zero_on_sdiff Finset.subset_union_left (fun y hy ↦ ?_)
      fun _ _ ↦ rfl).symm
  · rw [show N.entry x y = 0 from by_contra fun h ↦ (Finset.mem_sdiff.mp hy).2
      (Finset.mem_image.mpr ⟨(x, y), DFinsupp.mem_support_iff.mpr h, rfl⟩), A.comp_zero]
  · by_cases hM : M.entry y z = 0; · rw [hM, A.zero_comp]
    · by_cases hN : N.entry x y = 0; · rw [hN, A.comp_zero]
      · exact absurd (hs y hM hN) (Finset.mem_sdiff.mp hy).2

private lemma mul_entry_eq_sum_left {M N : FinitelySupportedMatrix A} {x z : A.Obj}
    {s : Finset A.Obj} (hs : M.objFinset ⊆ s) :
    (M * N).entry x z = ∑ y ∈ s, A.comp (M.entry y z) (N.entry x y) :=
  mul_entry_eq_sum M N x z s fun _ h _ ↦ hs (mem_objFinset_of_entry_ne_zero h).1
private lemma mul_entry_eq_sum_right {M N : FinitelySupportedMatrix A} {x z : A.Obj}
    {s : Finset A.Obj} (hs : N.objFinset ⊆ s) :
    (M * N).entry x z = ∑ y ∈ s, A.comp (M.entry y z) (N.entry x y) :=
  mul_entry_eq_sum M N x z s fun _ _ h ↦ hs (mem_objFinset_of_entry_ne_zero h).2

lemma isSupportedOn_mul {M N : FinitelySupportedMatrix A} {xs : List A.Obj}
    (hM : M.IsSupportedOn xs) (hN : N.IsSupportedOn xs) : (M * N).IsSupportedOn xs := by
  classical
  intro x z h
  rw [mul_entry_eq_sum_right (Finset.subset_union_right (s₁ := M.objFinset))] at h
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨(hN x y (fun h0 ↦ hy (by rw [h0, A.comp_zero]))).1,
    (hM y z (fun h0 ↦ hy (by rw [h0, A.zero_comp]))).2⟩

/-- Non-unital ring structure on `FinitelySupportedMatrix A`. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (FinitelySupportedMatrix A) where
  zero_mul M := by ext x z; rw [mul_entry_eq_sum 0 M x z ∅ (fun _ h _ ↦ absurd rfl h)]; simp
  mul_zero M := by ext x z; rw [mul_entry_eq_sum M 0 x z ∅ (fun _ _ h ↦ absurd rfl h)]; simp
  left_distrib M N K := by
    classical
    ext x z
    have hm : M.objFinset ⊆ M.objFinset ∪ N.objFinset ∪ K.objFinset :=
      Finset.subset_union_left.trans Finset.subset_union_left
    rw [mul_entry_eq_sum_left hm, add_entry, mul_entry_eq_sum_left hm, mul_entry_eq_sum_left hm]
    simp [A.comp_add, Finset.sum_add_distrib]
  right_distrib M N K := by
    classical
    ext x z
    have hk : K.objFinset ⊆ M.objFinset ∪ N.objFinset ∪ K.objFinset := Finset.subset_union_right
    rw [mul_entry_eq_sum_right hk, add_entry, mul_entry_eq_sum_right hk, mul_entry_eq_sum_right hk]
    simp [A.add_comp, Finset.sum_add_distrib]
  mul_assoc M N K := by
    classical
    ext w z; let s := M.objFinset ∪ N.objFinset ∪ K.objFinset
    have hm : M.objFinset ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
    have hk : K.objFinset ⊆ s := Finset.subset_union_right
    rw [mul_entry_eq_sum_right hk, mul_entry_eq_sum_left hm]
    simp_rw [mul_entry_eq_sum_left hm, mul_entry_eq_sum_right hk, sum_comp, comp_sum, A.comp_assoc]
    exact Finset.sum_comm

/-- $*$-ring structure on `FinitelySupportedMatrix A`. -/
noncomputable instance instStarRing : StarRing (FinitelySupportedMatrix A) where
  star_involutive M := by ext x y; rw [star_entry, star_entry, A.starHom_involutive]
  star_add M N := by ext x y; simp [A.starHom_add]
  star_mul M N := by
    classical
    ext z x; let s := M.objFinset ∪ N.objFinset
    rw [star_entry, mul_entry_eq_sum_left (s := s) Finset.subset_union_left,
      mul_entry_eq_sum (star N) (star M) z x s (fun _ _ h ↦ Finset.mem_union_left _
        (mem_objFinset_of_entry_ne_zero (fun h0 ↦ h (by rw [star_entry, h0, A.starHom_zero]))).1),
      starHom_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [A.starHom_comp]

instance instIsScalarTower :
    IsScalarTower ℂ (FinitelySupportedMatrix A) (FinitelySupportedMatrix A) where
  smul_assoc c M N := by
    classical
    ext x z; change ((c • M) * N).entry x z = (c • (M * N)).entry x z
    rw [smul_entry, mul_entry_eq_sum_right (s := M.objFinset ∪ N.objFinset)
      Finset.subset_union_right, mul_entry_eq_sum_right (s := M.objFinset ∪ N.objFinset)
      Finset.subset_union_right]
    simp [A.smul_comp, Finset.smul_sum]

instance instSMulCommClass :
    SMulCommClass ℂ (FinitelySupportedMatrix A) (FinitelySupportedMatrix A) where
  smul_comm c M N := by
    classical
    ext x z; change (c • (M * N)).entry x z = (M * (c • N)).entry x z
    rw [smul_entry, mul_entry_eq_sum_left (s := M.objFinset ∪ N.objFinset)
      Finset.subset_union_left, mul_entry_eq_sum_left (s := M.objFinset ∪ N.objFinset)
      Finset.subset_union_left]
    simp [A.comp_smul, Finset.smul_sum]

instance instStarModule : StarModule ℂ (FinitelySupportedMatrix A) where
  star_smul c M := by ext x y; simp [A.starHom_smul]

lemma mul_single_entry (M : FinitelySupportedMatrix A) {x y : A.Obj} (a : A.Hom x y)
    (p q : A.Obj) : (M * single x y a).entry p q = @dite _ (p = x) (Classical.propDecidable _)
      (fun h ↦ A.comp (M.entry y q) (AdditiveHullHom.castHom h.symm rfl a)) (fun _ ↦ 0) := by
  classical
  rw [mul_entry_eq_sum M (single x y a) p q {y} (fun w _ h ↦ Finset.mem_singleton.mpr
    (by_contra fun hwy ↦ h (single_entry_of_ne (fun h' ↦ hwy (congrArg Prod.snd h').symm) a))),
    Finset.sum_singleton]
  by_cases hpx : p = x
  · subst hpx; split_ifs with h; exacts [by rw [single_entry_self]; rfl, absurd rfl h]
  · rw [single_entry_of_ne (fun h' ↦ hpx (congrArg Prod.fst h').symm) a, A.comp_zero]; simp [hpx]

lemma single_mul_entry {x y : A.Obj} (a : A.Hom x y) (M : FinitelySupportedMatrix A)
    (p q : A.Obj) : (single x y a * M).entry p q = @dite _ (q = y) (Classical.propDecidable _)
      (fun h ↦ A.comp (AdditiveHullHom.castHom rfl h.symm a) (M.entry p x)) (fun _ ↦ 0) := by
  classical
  rw [mul_entry_eq_sum (single x y a) M p q {x} (fun w h _ ↦ Finset.mem_singleton.mpr
    (by_contra fun hwx ↦ h (single_entry_of_ne (fun h' ↦ hwx (congrArg Prod.fst h').symm) a))),
    Finset.sum_singleton]
  by_cases hqy : q = y
  · subst hqy; split_ifs with h; exacts [by rw [single_entry_self]; rfl, absurd rfl h]
  · rw [single_entry_of_ne (fun h' ↦ hqy (congrArg Prod.snd h').symm) a, A.zero_comp]; simp [hqy]

@[simp] lemma single_mul_single_same {x y z : A.Obj} (f : A.Hom y z) (g : A.Hom x y) :
    single y z f * single x y g = single x z (A.comp f g) := by
  ext u v; rw [single_mul_entry]
  by_cases hvz : v = z
  · subst hvz; by_cases hux : u = x
    · subst hux; simp
    · simp [single_entry_of_ne (fun h ↦ hux (congrArg Prod.fst h).symm)]
  · rw [single_entry_of_ne (fun h ↦ hvz (congrArg Prod.snd h).symm)]; simp [hvz]

@[simp] lemma single_mul_single_of_ne {x y y' z : A.Obj} (hy : y ≠ y')
    (f : A.Hom y' z) (g : A.Hom x y) : single y' z f * single x y g = 0 := by
  ext u v; rw [single_mul_entry, zero_entry]; split_ifs with hvz
  · subst hvz; simp [single_entry_of_ne (fun h ↦ hy (congrArg Prod.snd h))]
  · rfl

@[simp, grind =] lemma star_single (x y : A.Obj) (a : A.Hom x y) :
    star (single x y a) = single y x (A.starHom a) := by
  ext u v; rw [star_entry]; by_cases huv : (u, v) = (y, x)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp huv; simp
  · rw [single_entry_of_ne
        (fun h ↦ huv (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)).symm),
      single_entry_of_ne (Ne.symm huv), A.starHom_zero]

end Algebraic

section Norm
variable {A : CStarCategory.{u, v}}

/-- Linear restriction map from `FinitelySupportedMatrix A` to `A.endMatrixAlgebra xs`. -/
def preMatToEndMatrix (xs : List A.Obj) :
    FinitelySupportedMatrix A →ₗ[ℂ] A.endMatrixAlgebra xs where
  toFun M := ⟨fun j i ↦ M.entry (xs.get i) (xs.get j)⟩
  map_add' _ _ := by ext j i; rfl
  map_smul' _ _ := by ext j i; rfl

lemma preMatToEndMatrix_def (xs : List A.Obj) (M : FinitelySupportedMatrix A) :
    preMatToEndMatrix xs M = ⟨fun j i ↦ M.entry (xs.get i) (xs.get j)⟩ := rfl
@[simp, grind =] lemma preMatToEndMatrix_apply (xs : List A.Obj) (M : FinitelySupportedMatrix A)
    (j i : Fin xs.length) :
    (preMatToEndMatrix xs M).entry j i = M.entry (xs.get i) (xs.get j) := rfl
lemma preMatToEndMatrix_star (xs : List A.Obj) (M : FinitelySupportedMatrix A) :
    preMatToEndMatrix xs (star M) = star (preMatToEndMatrix xs M) := by ext j i; rfl

lemma preMatToEndMatrix_mul {xs : List A.Obj} (hxs : xs.Nodup)
    {M N : FinitelySupportedMatrix A} (hM : M.IsSupportedOn xs) :
    preMatToEndMatrix xs (M * N) = preMatToEndMatrix xs M * preMatToEndMatrix xs N := by
  classical
  ext k i
  rw [preMatToEndMatrix_apply, mul_entry_eq_sum M N (xs.get i) (xs.get k) xs.toFinset
    (fun _ hy _ ↦ List.mem_toFinset.mpr (hM _ (xs.get k) hy).1)]
  change _ = (AdditiveHullHom.comp A (preMatToEndMatrix xs M) (preMatToEndMatrix xs N)).entry k i
  rw [AdditiveHullHom.comp_entry, show xs.toFinset = Finset.univ.image xs.get from
    by ext y; simp [List.mem_iff_get], Finset.sum_image (fun _ _ _ _ h ↦ hxs.get_inj_iff.mp h)]
  rfl

private lemma castHom_choose_get {xs : List A.Obj} (hxs : xs.Nodup) {i j : Fin xs.length}
    (h1 : ∃ i', xs.get i' = xs.get i) (h2 : ∃ j', xs.get j' = xs.get j)
    (f : A.endMatrixAlgebra xs) :
    AdditiveHullHom.castHom (Classical.choose_spec h1) (Classical.choose_spec h2)
      (f.entry (Classical.choose h2) (Classical.choose h1)) = f.entry j i := by
  have aux : ∀ {i' j'} (hi' : xs.get i' = xs.get i) (hj' : xs.get j' = xs.get j),
      i' = i → j' = j → AdditiveHullHom.castHom hi' hj' (f.entry j' i') = f.entry j i := by
    rintro _ _ _ _ rfl rfl; rfl
  exact aux _ _ (hxs.get_inj_iff.mp (Classical.choose_spec h1))
    (hxs.get_inj_iff.mp (Classical.choose_spec h2))

/-- Canonical $*$-algebra embedding `A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] FinitelySupportedMatrix A` for a
non-repeating list `xs`. -/
noncomputable def endMatrixToPreMat {xs : List A.Obj} (hxs : xs.Nodup) :
    A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] FinitelySupportedMatrix A where
  toFun f := by
    classical
    refine ⟨⟨fun p ↦ if hp : p.1 ∈ xs ∧ p.2 ∈ xs then
        AdditiveHullHom.castHom (Classical.choose_spec (List.mem_iff_get.mp hp.1))
          (Classical.choose_spec (List.mem_iff_get.mp hp.2))
          (f.entry (Classical.choose (List.mem_iff_get.mp hp.2))
            (Classical.choose (List.mem_iff_get.mp hp.1))) else 0,
      Trunc.mk ⟨(xs.toFinset ×ˢ xs.toFinset).1, fun p ↦ by
        by_cases hp : p.1 ∈ xs ∧ p.2 ∈ xs
        · exact Or.inl (Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hp.1,
            List.mem_toFinset.mpr hp.2⟩)
        · right; simp [hp]⟩⟩⟩
  map_zero' := by classical ext x y; dsimp [entry]; split_ifs <;> simp
  map_add' f g := by classical ext x y; dsimp [entry]; split_ifs <;> simp
  map_smul' c f := by classical ext x y; dsimp [entry]; split_ifs <;> simp
  map_star' f := by
    classical
    ext x y; dsimp [entry]; split_ifs with h₁ h₂ h₃
    exacts [by simp [AdditiveHullHom.castHom_starHom]; rfl,
      absurd ⟨h₁.2, h₁.1⟩ h₂, absurd ⟨h₃.2, h₃.1⟩ h₁, by simp]
  map_mul' g f := by
    classical
    let mkM (k : A.endMatrixAlgebra xs) s : FinitelySupportedMatrix A := ⟨⟨fun p ↦
      if hp : p.1 ∈ xs ∧ p.2 ∈ xs then
        AdditiveHullHom.castHom (Classical.choose_spec (List.mem_iff_get.mp hp.1))
          (Classical.choose_spec (List.mem_iff_get.mp hp.2))
          (k.entry (Classical.choose (List.mem_iff_get.mp hp.2))
            (Classical.choose (List.mem_iff_get.mp hp.1))) else 0, s⟩⟩
    have hget : ∀ (k : A.endMatrixAlgebra xs) {s} (j i : Fin xs.length),
        (mkM k s).entry (xs.get i) (xs.get j) = k.entry j i := fun k {s} j i ↦ by
      dsimp only [mkM, entry]; rw [DFinsupp.coe_mk']
      split_ifs with h; exacts [castHom_choose_get hxs _ _ k, absurd ⟨xs.get_mem i, xs.get_mem j⟩ h]
    have hnot : ∀ (k : A.endMatrixAlgebra xs) {s} {x y : A.Obj}, ¬ (x ∈ xs ∧ y ∈ xs) →
        (mkM k s).entry x y = 0 := fun k {s} x y h ↦ by
      dsimp only [mkM, entry]; rw [DFinsupp.coe_mk']; split_ifs with hp; exacts [absurd hp h, rfl]
    ext x z; change (mkM (g * f) _).entry x z = (mkM g _ * mkM f _).entry x z
    rw [mul_entry_eq_sum _ _ x z xs.toFinset (fun y hy _ ↦ List.mem_toFinset.mpr (by
      by_contra hyx; exact hy (hnot g (fun h ↦ hyx h.1))))]
    by_cases hxz : x ∈ xs ∧ z ∈ xs
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hxz.1; obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hxz.2
      rw [hget]; change (AdditiveHullHom.comp A g f).entry k i = _
      have hset : xs.toFinset = Finset.univ.image xs.get := by ext y; simp [List.mem_iff_get]
      rw [AdditiveHullHom.comp_entry, Finset.sum_congr hset fun _ _ ↦ rfl,
        Finset.sum_image (fun _ _ _ _ h ↦ hxs.get_inj_iff.mp h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hget, hget]
    · rw [hnot _ hxz]; refine (Finset.sum_eq_zero fun y _ ↦ ?_).symm
      rcases not_and_or.mp hxz with hx | hz
      · rw [hnot f (fun h ↦ hx h.1), A.comp_zero]
      · rw [hnot g (fun h ↦ hz h.2), A.zero_comp]

@[grind =] lemma endMatrixToPreMat_entry_get {xs : List A.Obj} (hxs : xs.Nodup)
    (f : A.endMatrixAlgebra xs) (j i : Fin xs.length) :
    (endMatrixToPreMat hxs f).entry (xs.get i) (xs.get j) = f.entry j i := by
  classical
  dsimp only [endMatrixToPreMat, entry]; simp only [NonUnitalStarAlgHom.coe_mk]
  rw [DFinsupp.coe_mk']; split_ifs with h
  exacts [castHom_choose_get hxs _ _ f, absurd ⟨xs.get_mem i, xs.get_mem j⟩ h]

lemma endMatrixToPreMat_entry_of_not_mem {xs : List A.Obj} (hxs : xs.Nodup)
    (f : A.endMatrixAlgebra xs) {x y : A.Obj} (h : ¬ (x ∈ xs ∧ y ∈ xs)) :
    (endMatrixToPreMat hxs f).entry x y = 0 := by
  classical
  dsimp only [endMatrixToPreMat, entry]; simp only [NonUnitalStarAlgHom.coe_mk]
  rw [DFinsupp.coe_mk']; split_ifs with hp; exacts [absurd hp h, rfl]

lemma isSupportedOn_endMatrixToPreMat {xs : List A.Obj} (hxs : xs.Nodup)
    (f : A.endMatrixAlgebra xs) : (endMatrixToPreMat hxs f).IsSupportedOn xs :=
  fun _ _ h ↦ by_contra fun hnot ↦ h (endMatrixToPreMat_entry_of_not_mem hxs f hnot)

@[simp] lemma preMatToEndMatrix_endMatrixToPreMat {xs : List A.Obj} (hxs : xs.Nodup)
    (f : A.endMatrixAlgebra xs) : preMatToEndMatrix xs (endMatrixToPreMat hxs f) = f := by
  ext j i; exact endMatrixToPreMat_entry_get hxs f j i

lemma endMatrixToPreMat_preMatToEndMatrix {xs : List A.Obj} (hxs : xs.Nodup)
    {M : FinitelySupportedMatrix A} (hsupp : M.IsSupportedOn xs) :
    endMatrixToPreMat hxs (preMatToEndMatrix xs M) = M := by
  ext x y; by_cases hxy : x ∈ xs ∧ y ∈ xs
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hxy.1; obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hxy.2
    exact endMatrixToPreMat_entry_get hxs (preMatToEndMatrix xs M) j i
  · rw [endMatrixToPreMat_entry_of_not_mem hxs _ hxy]
    exact (by_contra fun hne ↦ hxy (hsupp x y hne) : M.entry x y = 0).symm

lemma endMatrixEmbed_preMatToEndMatrix {xs ys : List A.Obj}
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i)
    (hys : ys.Nodup) {M : FinitelySupportedMatrix A} (hsupp : M.IsSupportedOn xs) :
    endMatrixEmbed emb h (preMatToEndMatrix xs M) = preMatToEndMatrix ys M := by
  ext l k; rcases Classical.em (∃ j, emb j = l) with ⟨j, rfl⟩ | hl
  · rcases Classical.em (∃ i, emb i = k) with ⟨i, rfl⟩ | hk
    · rw [endMatrixEmbed_apply, preMatToEndMatrix_apply, preMatToEndMatrix_apply]
      generalize_proofs h1 h2; revert h1 h2; rw [h i, h j]; intro _ _; rfl
    · rw [endMatrixEmbed_apply_of_not_mem_right emb h _ _ hk, preMatToEndMatrix_apply]
      symm; by_contra hne; obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hsupp _ _ hne).1
      exact hk ⟨i, hys.get_inj_iff.mp ((h i).trans hi)⟩
  · rw [endMatrixEmbed_apply_of_not_mem_left emb h _ k hl, preMatToEndMatrix_apply]
    symm; by_contra hne; obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hsupp _ _ hne).2
    exact hl ⟨j, hys.get_inj_iff.mp ((h j).trans hj)⟩

lemma endMatrixToPreMat_comp_embed {xs ys : List A.Obj} (hxs : xs.Nodup) (hys : ys.Nodup)
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i)
    (f : A.endMatrixAlgebra xs) :
    endMatrixToPreMat hys (endMatrixEmbed emb h f) = endMatrixToPreMat hxs f := by
  have hsupp := isSupportedOn_endMatrixToPreMat hxs f
  rw [show endMatrixEmbed emb h f = preMatToEndMatrix ys (endMatrixToPreMat hxs f) from by
      nth_rw 1 [← preMatToEndMatrix_endMatrixToPreMat hxs f]
      exact endMatrixEmbed_preMatToEndMatrix emb h hys hsupp,
    endMatrixToPreMat_preMatToEndMatrix hys (isSupportedOn_of_subset hsupp fun _ hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx; exact h i ▸ ys.get_mem (emb i))]

private lemma common_support (M N : FinitelySupportedMatrix A) :
    ∃ zs : List A.Obj, zs.Nodup ∧ M.IsSupportedOn zs ∧ N.IsSupportedOn zs := by
  classical exact ⟨(M.objFinset ∪ N.objFinset).toList, Finset.nodup_toList _,
    isSupportedOn_of_subset M.isSupportedOn_objFinset_toList fun _ hx ↦
      Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_toList.mp hx)),
    isSupportedOn_of_subset N.isSupportedOn_objFinset_toList fun _ hx ↦
      Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_toList.mp hx))⟩

private lemma norm_preMatToEndMatrix_indep {xs ys : List A.Obj} (hxs : xs.Nodup) (hys : ys.Nodup)
    {M : FinitelySupportedMatrix A} (hx : M.IsSupportedOn xs) (hy : M.IsSupportedOn ys) :
    ‖preMatToEndMatrix xs M‖ = ‖preMatToEndMatrix ys M‖ := by
  classical
  let zs : List A.Obj := (xs.toFinset ∪ ys.toFinset).toList
  have hsub : ∀ {us : List A.Obj}, us.Nodup → M.IsSupportedOn us → us ⊆ zs →
      ‖preMatToEndMatrix us M‖ = ‖preMatToEndMatrix zs M‖ := fun hus hsupp hmem ↦ by
    rw [← norm_endMatrixEmbedOfSubset hus hmem, endMatrixEmbedOfSubset_def,
      endMatrixEmbed_preMatToEndMatrix _ _ (Finset.nodup_toList _) hsupp]
  rw [hsub hxs hx fun _ h ↦ Finset.mem_toList.mpr (Finset.mem_union_left _
        (List.mem_toFinset.mpr h)),
    ← hsub hys hy fun _ h ↦ Finset.mem_toList.mpr (Finset.mem_union_right _
      (List.mem_toFinset.mpr h))]

private lemma norm_entry_le_preMat (M : FinitelySupportedMatrix A) (x y : A.Obj) :
    ‖M.entry x y‖ ≤ ‖preMatToEndMatrix M.objFinset.toList M‖ := by
  by_cases hxy : M.entry x y = 0; · rw [hxy, norm_zero]; exact norm_nonneg _
  · obtain ⟨hx, hy⟩ := mem_objFinset_of_entry_ne_zero hxy
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hx)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hy)
    have hle := AdditiveHullHom.norm_entry_le (preMatToEndMatrix M.objFinset.toList M) j i
    rwa [preMatToEndMatrix_apply, hi, hj] at hle

/-- Additive group norm on `FinitelySupportedMatrix A` induced by finite endomorphism matrix
algebras. -/
noncomputable def addGroupNorm : AddGroupNorm (FinitelySupportedMatrix A) where
  toFun M := ‖preMatToEndMatrix M.objFinset.toList M‖
  map_zero' := by simp
  add_le' M N := by
    obtain ⟨zs, hzs, hM, hN⟩ := common_support M N
    change ‖preMatToEndMatrix (M + N).objFinset.toList (M + N)‖ ≤
      ‖preMatToEndMatrix M.objFinset.toList M‖ + ‖preMatToEndMatrix N.objFinset.toList N‖
    rw [norm_preMatToEndMatrix_indep (Finset.nodup_toList _) hzs
        (M + N).isSupportedOn_objFinset_toList (isSupportedOn_add hM hN),
      norm_preMatToEndMatrix_indep (Finset.nodup_toList _) hzs M.isSupportedOn_objFinset_toList hM,
      norm_preMatToEndMatrix_indep (Finset.nodup_toList _) hzs N.isSupportedOn_objFinset_toList hN,
      map_add]
    exact norm_add_le _ _
  neg' M := by
    change ‖preMatToEndMatrix (-M).objFinset.toList (-M)‖ = ‖preMatToEndMatrix M.objFinset.toList M‖
    rw [norm_preMatToEndMatrix_indep (Finset.nodup_toList _) (Finset.nodup_toList _)
        (-M).isSupportedOn_objFinset_toList (fun x y h ↦
          M.isSupportedOn_objFinset_toList x y (by simpa [neg_entry] using h)), map_neg]
    exact norm_neg _
  eq_zero_of_map_eq_zero' M h := by
    ext x y; exact norm_eq_zero.mp (le_antisymm ((norm_entry_le_preMat M x y).trans_eq h)
      (norm_nonneg _))

/-- Normed additive commutative group structure on `FinitelySupportedMatrix A`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (FinitelySupportedMatrix A) :=
  addGroupNorm.toNormedAddCommGroup

lemma norm_def (M : FinitelySupportedMatrix A) :
    ‖M‖ = ‖preMatToEndMatrix M.objFinset.toList M‖ := rfl

/-- Norm independence: `‖M‖ = ‖preMatToEndMatrix xs M‖` for any duplicate-free list `xs`
supporting `M`. -/
theorem norm_eq_norm_preMatToEndMatrix {xs : List A.Obj} (hxs : xs.Nodup)
    {M : FinitelySupportedMatrix A} (hsupp : M.IsSupportedOn xs) :
    ‖M‖ = ‖preMatToEndMatrix xs M‖ :=
  norm_preMatToEndMatrix_indep (Finset.nodup_toList _) hxs M.isSupportedOn_objFinset_toList hsupp

/-- The canonical embedding `endMatrixToPreMat` is isometric. -/
@[simp, grind =] theorem norm_endMatrixToPreMat {xs : List A.Obj} (hxs : xs.Nodup)
    (f : A.endMatrixAlgebra xs) : ‖endMatrixToPreMat hxs f‖ = ‖f‖ := by
  rw [norm_eq_norm_preMatToEndMatrix hxs (isSupportedOn_endMatrixToPreMat hxs f),
    preMatToEndMatrix_endMatrixToPreMat hxs f]

/-- Norm of a single-entry matrix `single x y a` equals `‖a‖`. -/
@[simp, grind =] theorem norm_single (x y : A.Obj) (a : A.Hom x y) : ‖single x y a‖ = ‖a‖ := by
  have hsupp : ∀ {xs : List A.Obj}, x ∈ xs → y ∈ xs → (single x y a).IsSupportedOn xs :=
    fun hx hy u v h ↦ by
      by_cases huv : (x, y) = (u, v)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp huv; exact ⟨hx, hy⟩
      · exact absurd (single_entry_of_ne huv a) h
  by_cases hxy : x = y
  · subst hxy
    rw [norm_eq_norm_preMatToEndMatrix (List.nodup_singleton x) (hsupp (by simp) (by simp)),
      show preMatToEndMatrix [x] (single x x a) = A.toAdditiveHull.map a from by
        ext j i; rw [Fin.eq_zero j, Fin.eq_zero i]; exact (single_entry_self x x a).trans (by simp)]
    exact A.toAdditiveHull_norm_map a
  · rw [norm_eq_norm_preMatToEndMatrix (by simp [hxy] : ([x, y] : List A.Obj).Nodup)
      (hsupp (by simp) (by simp))]
    let f := preMatToEndMatrix [x, y] (single x y a)
    have hf10 : f.entry 1 0 = a := single_entry_self x y a
    have hz : ∀ j i : Fin 2, (j, i) ≠ (1, 0) → f.entry j i = 0 := fun j i hji ↦ by
      fin_cases j <;> fin_cases i
      exacts [single_entry_of_ne (by simp [Ne.symm hxy]) a, single_entry_of_ne (by simp [hxy]) a,
        absurd rfl hji, single_entry_of_ne (by simp [hxy]) a]
    refine le_antisymm ((AdditiveHullHom.norm_le_sum_norm_entry f).trans_eq ?_)
      (by have := AdditiveHullHom.norm_entry_le f 1 0; rwa [hf10] at this)
    change ∑ j : Fin 2, ∑ i : Fin 2, ‖f.entry j i‖ = ‖a‖
    simp only [Fin.sum_univ_two, Fin.isValue, hz 0 0 (by decide), hz 0 1 (by decide),
      hz 1 1 (by decide), hf10, norm_zero, zero_add, add_zero]

/-- Entrywise norm bound `‖M.entry x y‖ ≤ ‖M‖`. -/
theorem norm_entry_le (M : FinitelySupportedMatrix A) (x y : A.Obj) : ‖M.entry x y‖ ≤ ‖M‖ :=
  norm_entry_le_preMat M x y

/-- Complex normed space structure on `FinitelySupportedMatrix A`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (FinitelySupportedMatrix A) where
  norm_smul_le c M := by
    rw [norm_eq_norm_preMatToEndMatrix (Finset.nodup_toList _) (fun x y h ↦
      M.isSupportedOn_objFinset_toList x y (fun h0 ↦ h (by simp [h0]))),
      map_smul, norm_smul, ← norm_def]

/-- Non-unital normed ring structure on `FinitelySupportedMatrix A`. -/
noncomputable instance instNonUnitalNormedRing :
    NonUnitalNormedRing (FinitelySupportedMatrix A) where
  __ := instNormedAddCommGroup
  __ := instNonUnitalRing
  norm_mul_le M N := by
    obtain ⟨zs, hzs, hM, hN⟩ := common_support M N
    rw [norm_eq_norm_preMatToEndMatrix hzs (isSupportedOn_mul hM hN), preMatToEndMatrix_mul hzs hM,
      norm_eq_norm_preMatToEndMatrix hzs hM, norm_eq_norm_preMatToEndMatrix hzs hN]
    exact norm_mul_le _ _

/-- Isometric star group structure on `FinitelySupportedMatrix A`. -/
noncomputable instance instNormedStarGroup : NormedStarGroup (FinitelySupportedMatrix A) where
  norm_star_le M := by
    rw [norm_eq_norm_preMatToEndMatrix (Finset.nodup_toList _)
      (isSupportedOn_star M.isSupportedOn_objFinset_toList),
      preMatToEndMatrix_star, norm_star, ← norm_def]

/-- $C^*$-ring structure on `FinitelySupportedMatrix A`. -/
noncomputable instance instCStarRing : CStarRing (FinitelySupportedMatrix A) where
  norm_mul_self_le M := by
    rw [norm_eq_norm_preMatToEndMatrix (Finset.nodup_toList _)
        (isSupportedOn_mul (isSupportedOn_star M.isSupportedOn_objFinset_toList)
          M.isSupportedOn_objFinset_toList),
      preMatToEndMatrix_mul (Finset.nodup_toList _)
        (isSupportedOn_star M.isSupportedOn_objFinset_toList),
      preMatToEndMatrix_star, CStarRing.norm_star_mul_self, ← norm_def]

end Norm
end FinitelySupportedMatrix

/-! ### Matrix $C^*$-algebra completion, universal property, and coordinate entry maps -/

section MatrixCStarAlgebra
open FinitelySupportedMatrix

/-- The matrix $C^*$-algebra `A.matrixCStarAlgebra` of a $C^*$-category `A`, defined as the
$C^*$-algebra norm completion of `FinitelySupportedMatrix A`. -/
abbrev matrixCStarAlgebra (A : CStarCategory.{u, v}) : Type (max u v) :=
  UniformSpace.Completion (FinitelySupportedMatrix A)

lemma matrixCStarAlgebra_def (A : CStarCategory.{u, v}) :
    A.matrixCStarAlgebra = UniformSpace.Completion (FinitelySupportedMatrix A) := rfl

/-- $C^*$-ring structure on `A.matrixCStarAlgebra`. -/
noncomputable instance instCStarRingMatrixCStarAlgebra (A : CStarCategory.{u, v}) :
    CStarRing A.matrixCStarAlgebra :=
  UniformSpace.Completion.cstarRing (E := FinitelySupportedMatrix A) CStarRing.norm_mul_self_le

/-- Non-unital $C^*$-algebra structure on `A.matrixCStarAlgebra`. -/
noncomputable instance instNonUnitalCStarAlgebraMatrixCStarAlgebra (A : CStarCategory.{u, v}) :
    NonUnitalCStarAlgebra A.matrixCStarAlgebra where

/-- Canonical dense isometric $*$-algebra embedding
`FinitelySupportedMatrix A →⋆ₙₐ[ℂ] A.matrixCStarAlgebra`. -/
noncomputable def toMatrixCStarAlgebra (A : CStarCategory.{u, v}) :
    FinitelySupportedMatrix A →⋆ₙₐ[ℂ] A.matrixCStarAlgebra where
  toFun := (↑)
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' _ _ := UniformSpace.Completion.coe_add _ _
  map_smul' _ _ := UniformSpace.Completion.coe_smul _ _
  map_mul' _ _ := UniformSpace.Completion.coe_mul' _ _
  map_star' _ := UniformSpace.Completion.coe_star _

@[simp, grind =] lemma toMatrixCStarAlgebra_apply (A : CStarCategory.{u, v})
    (M : FinitelySupportedMatrix A) : toMatrixCStarAlgebra A M = (M : A.matrixCStarAlgebra) := rfl
@[grind =] theorem norm_toMatrixCStarAlgebra (A : CStarCategory.{u, v})
    (M : FinitelySupportedMatrix A) : ‖toMatrixCStarAlgebra A M‖ = ‖M‖ :=
  UniformSpace.Completion.norm_coe M
lemma denseRange_toMatrixCStarAlgebra (A : CStarCategory.{u, v}) :
    DenseRange (toMatrixCStarAlgebra A) := UniformSpace.Completion.denseRange_coe

@[elab_as_elim]
theorem matrixCStarAlgebra_induction_on {A : CStarCategory.{u, v}}
    {P : A.matrixCStarAlgebra → Prop} (m : A.matrixCStarAlgebra) (hp : IsClosed { x | P x })
    (ih : ∀ M : FinitelySupportedMatrix A, P (toMatrixCStarAlgebra A M)) : P m :=
  UniformSpace.Completion.induction_on m hp ih

variable {A : CStarCategory.{u, v}}

/-- Canonical isometric $*$-algebra embedding `A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] A.matrixCStarAlgebra`
for any non-repeating list `xs : List A.Obj`. -/
noncomputable def endMatrixToMat {xs : List A.Obj} (hxs : xs.Nodup) :
    A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] A.matrixCStarAlgebra :=
  (toMatrixCStarAlgebra A).comp (endMatrixToPreMat hxs)

lemma endMatrixToMat_def {xs : List A.Obj} (hxs : xs.Nodup) :
    endMatrixToMat (A := A) hxs = (toMatrixCStarAlgebra A).comp (endMatrixToPreMat hxs) := rfl

/-- Every canonical inclusion `endMatrixToMat hxs` is isometric. -/
@[simp, grind =] theorem norm_endMatrixToMat {xs : List A.Obj} (hxs : xs.Nodup)
    (f : A.endMatrixAlgebra xs) : ‖endMatrixToMat hxs f‖ = ‖f‖ := by simp [endMatrixToMat]

/-- Every canonical inclusion `endMatrixToMat hxs` is injective. -/
theorem endMatrixToMat_injective {xs : List A.Obj} (hxs : xs.Nodup) :
    Function.Injective (endMatrixToMat (A := A) hxs) := fun f g h ↦ by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_endMatrixToMat hxs (f - g), map_sub, h, sub_self,
    norm_zero]

/-- Every canonical inclusion `endMatrixToMat hxs` is an isometry. -/
theorem isometry_endMatrixToMat {xs : List A.Obj} (hxs : xs.Nodup) :
    Isometry (endMatrixToMat (A := A) hxs) :=
  AddMonoidHomClass.isometry_of_norm (endMatrixToMat hxs) (norm_endMatrixToMat hxs)

/-- Coherence of `endMatrixToMat` with object-preserving index embeddings `emb`. -/
@[simp] theorem endMatrixToMat_comp_embed {xs ys : List A.Obj} (hxs : xs.Nodup) (hys : ys.Nodup)
    (emb : Fin xs.length ↪ Fin ys.length) (h : ∀ i, ys.get (emb i) = xs.get i)
    (f : A.endMatrixAlgebra xs) :
    endMatrixToMat hys (endMatrixEmbed emb h f) = endMatrixToMat hxs f := by
  simp [endMatrixToMat, endMatrixToPreMat_comp_embed hxs hys emb h f]

/-- Coherence of `endMatrixToMat` with non-repeating list inclusions `xs ⊆ ys`. -/
@[simp] theorem endMatrixToMat_comp_embedOfSubset {xs ys : List A.Obj}
    (hxs : xs.Nodup) (hys : ys.Nodup) (hsub : xs ⊆ ys) (f : A.endMatrixAlgebra xs) :
    endMatrixToMat hys (endMatrixEmbedOfSubset hxs hsub f) = endMatrixToMat hxs f :=
  endMatrixToMat_comp_embed hxs hys (subsetEmb hxs hsub) (subsetEmb_get hxs hsub) f

section UniversalProperty
variable {C : Type w} [NonUnitalCStarAlgebra C]
  (φ : ∀ (xs : List A.Obj), xs.Nodup → (A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] C))
  (hφ : ∀ {xs ys : List A.Obj} (hxs : xs.Nodup) (hys : ys.Nodup) (hsub : xs ⊆ ys)
    (f : A.endMatrixAlgebra xs), φ ys hys (endMatrixEmbedOfSubset hxs hsub f) = φ xs hxs f)
include φ hφ

private lemma liftPreMat_eq_of_isSupportedOn {M : FinitelySupportedMatrix A} {xs : List A.Obj}
    (hxs : xs.Nodup) (hsupp : M.IsSupportedOn xs) :
    φ M.objFinset.toList (Finset.nodup_toList _) (preMatToEndMatrix M.objFinset.toList M) =
      φ xs hxs (preMatToEndMatrix xs M) := by
  classical
  let zs : List A.Obj := (M.objFinset ∪ xs.toFinset).toList
  have hzs : zs.Nodup := Finset.nodup_toList _
  rw [← hφ (Finset.nodup_toList _) hzs (fun _ hx ↦ Finset.mem_toList.mpr (Finset.mem_union_left _
      (Finset.mem_toList.mp hx))),
    ← hφ hxs hzs (fun _ hx ↦ Finset.mem_toList.mpr (Finset.mem_union_right _
      (List.mem_toFinset.mpr hx)))]
  dsimp only [endMatrixEmbedOfSubset]
  rw [endMatrixEmbed_preMatToEndMatrix _ _ hzs M.isSupportedOn_objFinset_toList,
    endMatrixEmbed_preMatToEndMatrix _ _ hzs hsupp]

/-- Auxiliary pre-completion $*$-algebra homomorphism `FinitelySupportedMatrix A →⋆ₙₐ[ℂ] C`
induced by a coherent family `φ`. -/
noncomputable def liftPreMat : FinitelySupportedMatrix A →⋆ₙₐ[ℂ] C where
  toFun M := φ M.objFinset.toList (Finset.nodup_toList _) (preMatToEndMatrix M.objFinset.toList M)
  map_zero' := by
    rw [liftPreMat_eq_of_isSupportedOn φ hφ List.nodup_nil (fun _ _ h ↦ absurd rfl h)]; simp
  map_add' M N := by
    obtain ⟨zs, hzs, hM, hN⟩ := common_support M N
    rw [liftPreMat_eq_of_isSupportedOn φ hφ hzs (isSupportedOn_add hM hN),
      liftPreMat_eq_of_isSupportedOn φ hφ hzs hM,
      liftPreMat_eq_of_isSupportedOn φ hφ hzs hN, map_add, map_add]
  map_smul' c M := by
    have hsm : (c • M).IsSupportedOn M.objFinset.toList :=
      fun x y h ↦ M.isSupportedOn_objFinset_toList x y (fun h0 ↦ h (by simp [h0]))
    rw [liftPreMat_eq_of_isSupportedOn φ hφ (Finset.nodup_toList _) hsm, map_smul, map_smul]; rfl
  map_mul' M N := by
    obtain ⟨zs, hzs, hM, hN⟩ := common_support M N
    rw [liftPreMat_eq_of_isSupportedOn φ hφ hzs (isSupportedOn_mul hM hN),
      liftPreMat_eq_of_isSupportedOn φ hφ hzs hM,
      liftPreMat_eq_of_isSupportedOn φ hφ hzs hN, preMatToEndMatrix_mul hzs hM, map_mul]
  map_star' M := by
    rw [liftPreMat_eq_of_isSupportedOn φ hφ (Finset.nodup_toList _)
      (isSupportedOn_star M.isSupportedOn_objFinset_toList), preMatToEndMatrix_star, map_star]

/-- Continuous linear map underlying `liftPreMat φ hφ`. -/
noncomputable def liftPreMatCLM : FinitelySupportedMatrix A →L[ℂ] C :=
  LinearMap.mkContinuous
    { toFun := liftPreMat φ hφ
      map_add' := (liftPreMat φ hφ).map_add
      map_smul' := (liftPreMat φ hφ).map_smul }
    1 fun M ↦ by
    simpa [liftPreMat, norm_def] using NonUnitalStarAlgHom.norm_apply_le
      (φ M.objFinset.toList (Finset.nodup_toList _)) (preMatToEndMatrix M.objFinset.toList M)

/-- Universal property of the $C^*$-algebra direct limit `A.matrixCStarAlgebra`: any coherent
family of $*$-algebra homomorphisms `φ xs hxs : A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] C` into a
non-unital $C^*$-algebra `C` lifts to a $*$-algebra homomorphism
`A.matrixCStarAlgebra →⋆ₙₐ[ℂ] C`. -/
noncomputable def liftMatrixCStarAlgebra : A.matrixCStarAlgebra →⋆ₙₐ[ℂ] C where
  toFun := (liftPreMatCLM φ hφ).fromCompletion
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' m₁ m₂ := by
    induction m₁, m₂ using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih M₁ M₂ =>
      rw [← UniformSpace.Completion.coe_mul']
      simp_rw [ContinuousLinearMap.fromCompletion_apply_coe]; exact map_mul (liftPreMat φ hφ) M₁ M₂
  map_star' m := by
    induction m using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih M =>
      rw [← UniformSpace.Completion.coe_star]
      simp_rw [ContinuousLinearMap.fromCompletion_apply_coe]; exact map_star (liftPreMat φ hφ) M

/-- The lifted homomorphism `liftMatrixCStarAlgebra φ hφ` restricts to `φ xs hxs` along
`endMatrixToMat hxs`. -/
@[simp] theorem liftMatrixCStarAlgebra_comp_endMatrixToMat {xs : List A.Obj} (hxs : xs.Nodup)
    (f : A.endMatrixAlgebra xs) :
    liftMatrixCStarAlgebra φ hφ (endMatrixToMat hxs f) = φ xs hxs f := by
  change (liftPreMatCLM φ hφ).fromCompletion
    ((endMatrixToPreMat hxs f : FinitelySupportedMatrix A) : A.matrixCStarAlgebra) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  exact (liftPreMat_eq_of_isSupportedOn φ hφ hxs (isSupportedOn_endMatrixToPreMat hxs f)).trans
    (by rw [preMatToEndMatrix_endMatrixToPreMat hxs f])

/-- Uniqueness in the universal property of `A.matrixCStarAlgebra`. -/
theorem liftMatrixCStarAlgebra_unique (ψ : A.matrixCStarAlgebra →⋆ₙₐ[ℂ] C)
    (hψ : ∀ {xs : List A.Obj} (hxs : xs.Nodup) (f : A.endMatrixAlgebra xs),
      ψ (endMatrixToMat hxs f) = φ xs hxs f) :
    ψ = liftMatrixCStarAlgebra φ hφ := by
  have hc : ∀ (θ : A.matrixCStarAlgebra →⋆ₙₐ[ℂ] C), Continuous θ := fun θ ↦
    AddMonoidHomClass.continuous_of_bound θ 1 fun m ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le θ m
  ext m; induction m using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (hc ψ) (hc _)
  | ih M =>
    have hM : (M : A.matrixCStarAlgebra) = endMatrixToMat (Finset.nodup_toList M.objFinset)
        (preMatToEndMatrix M.objFinset.toList M) :=
      congrArg (toMatrixCStarAlgebra A) (endMatrixToPreMat_preMatToEndMatrix
        (Finset.nodup_toList _) M.isSupportedOn_objFinset_toList).symm
    rw [hM, hψ, liftMatrixCStarAlgebra_comp_endMatrixToMat]

end UniversalProperty

section EntryMaps
variable (A)

/-- Coordinate entry inclusion `A.Hom x y →L[ℂ] A.matrixCStarAlgebra` placing a morphism at
position `(x, y)`. -/
noncomputable def entryToMat (x y : A.Obj) : A.Hom x y →L[ℂ] A.matrixCStarAlgebra :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ (single x y a : A.matrixCStarAlgebra)
      map_add' := fun a b ↦ by rw [single_add, UniformSpace.Completion.coe_add]
      map_smul' := fun c a ↦ by rw [single_smul, UniformSpace.Completion.coe_smul]; rfl }
    1 fun a ↦ by simp [UniformSpace.Completion.norm_coe]

lemma entryToMat_def (x y : A.Obj) (a : A.Hom x y) :
    entryToMat A x y a = toMatrixCStarAlgebra A (single x y a) := rfl
lemma entryToMat_apply (x y : A.Obj) (a : A.Hom x y) :
    entryToMat A x y a = (single x y a : A.matrixCStarAlgebra) := rfl

/-- Every coordinate entry inclusion `entryToMat A x y` is isometric. -/
@[simp, grind =] theorem norm_entryToMat (x y : A.Obj) (a : A.Hom x y) :
    ‖entryToMat A x y a‖ = ‖a‖ := by
  rw [entryToMat_apply, UniformSpace.Completion.norm_coe, norm_single]

/-- Every coordinate entry inclusion `entryToMat A x y` is injective. -/
theorem entryToMat_injective (x y : A.Obj) : Function.Injective (entryToMat A x y) := fun a b h ↦ by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_entryToMat A x y (a - b), map_sub, h, sub_self,
    norm_zero]

/-- Every coordinate entry inclusion `entryToMat A x y` is an isometry. -/
theorem isometry_entryToMat (x y : A.Obj) : Isometry (entryToMat A x y) :=
  AddMonoidHomClass.isometry_of_norm (entryToMat A x y) (norm_entryToMat A x y)

/-- Multiplication of composable coordinate entry inclusions in `A.matrixCStarAlgebra`. -/
@[simp, grind =] theorem entryToMat_mul_same {x y z : A.Obj} (f : A.Hom y z) (g : A.Hom x y) :
    entryToMat A y z f * entryToMat A x y g = entryToMat A x z (A.comp f g) := by
  rw [entryToMat_apply, entryToMat_apply, entryToMat_apply,
    ← UniformSpace.Completion.coe_mul', single_mul_single_same]

/-- Multiplication of non-composable coordinate entry inclusions vanishes in
`A.matrixCStarAlgebra`. -/
@[simp] theorem entryToMat_mul_of_ne {x y y' z : A.Obj} (hy : y ≠ y')
    (f : A.Hom y' z) (g : A.Hom x y) : entryToMat A y' z f * entryToMat A x y g = 0 := by
  rw [entryToMat_apply, entryToMat_apply, ← UniformSpace.Completion.coe_mul',
    single_mul_single_of_ne hy, UniformSpace.Completion.coe_zero]

/-- Involution on coordinate entry inclusions in `A.matrixCStarAlgebra`. -/
@[simp, grind =] theorem star_entryToMat (x y : A.Obj) (a : A.Hom x y) :
    star (entryToMat A x y a) = entryToMat A y x (A.starHom a) := by
  rw [entryToMat_apply, entryToMat_apply, ← UniformSpace.Completion.coe_star, star_single]

/-- Density of the $\mathbb{C}$-linear span of all coordinate entry ranges
`Set.range (entryToMat A x y)` inside `A.matrixCStarAlgebra`. -/
theorem dense_span_range_entryToMat :
    (Submodule.span ℂ
      (⋃ (x : A.Obj) (y : A.Obj), Set.range (entryToMat A x y))).topologicalClosure = ⊤ := by
  classical
  let S := Submodule.span ℂ (⋃ (x : A.Obj) (y : A.Obj), Set.range (entryToMat A x y))
  have hsub : Set.range ((↑) : FinitelySupportedMatrix A → A.matrixCStarAlgebra) ⊆ (S : Set _) := by
    rintro _ ⟨M, rfl⟩
    have hM : M = ∑ p ∈ M.toDFinsupp.support, single p.1 p.2 (M.entry p.1 p.2) := by
      ext u v; rw [sum_entry]; by_cases huv : (u, v) ∈ M.toDFinsupp.support
      · rw [Finset.sum_eq_single_of_mem (u, v) huv (fun p _ hp ↦ single_entry_of_ne hp _),
          single_entry_self]
      · rw [Finset.sum_eq_zero (fun p hp ↦ single_entry_of_ne (fun h ↦ huv (h ▸ hp)) _),
          entry_def, DFinsupp.notMem_support_iff.mp huv]
    rw [show (M : A.matrixCStarAlgebra) = ∑ p ∈ M.toDFinsupp.support,
      entryToMat A p.1 p.2 (M.entry p.1 p.2) from (congrArg (toMatrixCStarAlgebra A) hM).trans
        (map_sum (toMatrixCStarAlgebra A) _ _)]
    exact S.sum_mem fun p _ ↦ Submodule.subset_span
      (Set.mem_iUnion.mpr ⟨p.1, Set.mem_iUnion.mpr ⟨p.2, ⟨M.entry p.1 p.2, rfl⟩⟩⟩)
  rw [eq_top_iff, ← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]
  exact fun m _ ↦ closure_mono hsub (UniformSpace.Completion.denseRange_coe m)

/-- Pre-completion coordinate projection `FinitelySupportedMatrix A →L[ℂ] A.Hom x y`. -/
noncomputable def entryPreMatCLM (x y : A.Obj) : FinitelySupportedMatrix A →L[ℂ] A.Hom x y :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.entry x y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ (norm_entry_le M x y).trans_eq (one_mul _).symm

/-- Continuous coordinate projection `A.matrixCStarAlgebra →L[ℂ] A.Hom x y` extending
`M ↦ M.entry x y` by continuity. -/
noncomputable def entryMat (x y : A.Obj) : A.matrixCStarAlgebra →L[ℂ] A.Hom x y :=
  (entryPreMatCLM A x y).fromCompletion

lemma entryMat_def (x y : A.Obj) : entryMat A x y = (entryPreMatCLM A x y).fromCompletion := rfl
@[simp, grind =] lemma entryMat_coe (x y : A.Obj) (M : FinitelySupportedMatrix A) :
    entryMat A x y (M : A.matrixCStarAlgebra) = M.entry x y :=
  ContinuousLinearMap.fromCompletion_apply_coe _ M
lemma norm_entryMat_le (x y : A.Obj) (m : A.matrixCStarAlgebra) : ‖entryMat A x y m‖ ≤ ‖m‖ := by
  induction m using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) continuous_norm
  | ih M => simpa using norm_entry_le M x y
@[simp, grind =] lemma entryMat_entryToMat (x y : A.Obj) (a : A.Hom x y) :
    entryMat A x y (entryToMat A x y a) = a := by
  rw [entryToMat_apply, entryMat_coe, single_entry_self]
@[simp] lemma entryMat_entryToMat_of_ne {x y x' y' : A.Obj} (h : (x, y) ≠ (x', y'))
    (a : A.Hom x y) : entryMat A x' y' (entryToMat A x y a) = 0 := by
  rw [entryToMat_apply, entryMat_coe, single_entry_of_ne h]
@[simp, grind =] lemma entryMat_star (x y : A.Obj) (m : A.matrixCStarAlgebra) :
    entryMat A x y (star m) = A.starHom (entryMat A y x m) := by
  have hs : Continuous (@A.starHom y x) := Isometry.continuous fun f g ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← A.starHom_sub, A.norm_starHom]
  induction m using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (hs.comp (entryMat A y x).continuous)
  | ih M => rw [← UniformSpace.Completion.coe_star, entryMat_coe, entryMat_coe, star_entry]

variable {A}

@[simp] lemma entryMat_mul_entryToMat {x y z : A.Obj} (m : A.matrixCStarAlgebra) (a : A.Hom x y) :
    entryMat A x z (m * entryToMat A x y a) = A.comp (entryMat A y z m) a := by
  induction m using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((entryMat A x z).continuous.comp (continuous_mul_const _))
      ((A.compCLM.flip a).continuous.comp (entryMat A y z).continuous)
  | ih M =>
    rw [entryToMat_apply, ← UniformSpace.Completion.coe_mul', entryMat_coe, entryMat_coe,
      mul_single_entry]; split_ifs with h; exacts [rfl, absurd rfl h]
@[simp] lemma entryMat_mul_entryToMat_of_ne {x y x' z : A.Obj} (h : x' ≠ x)
    (m : A.matrixCStarAlgebra) (a : A.Hom x y) :
    entryMat A x' z (m * entryToMat A x y a) = 0 := by
  induction m using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((entryMat A x' z).continuous.comp (continuous_mul_const _))
      continuous_const
  | ih M =>
    rw [entryToMat_apply, ← UniformSpace.Completion.coe_mul', entryMat_coe, mul_single_entry]
    split_ifs with h'; exacts [absurd h' h, rfl]
@[simp] lemma entryMat_entryToMat_mul {x y z : A.Obj} (a : A.Hom y z) (m : A.matrixCStarAlgebra) :
    entryMat A x z (entryToMat A y z a * m) = A.comp a (entryMat A x y m) := by
  induction m using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((entryMat A x z).continuous.comp (continuous_const_mul _))
      ((A.compCLM (x := x) a).continuous.comp (entryMat A x y).continuous)
  | ih M =>
    rw [entryToMat_apply, ← UniformSpace.Completion.coe_mul', entryMat_coe, entryMat_coe,
      single_mul_entry]; split_ifs with h; exacts [rfl, absurd rfl h]
@[simp] lemma entryMat_entryToMat_mul_of_ne {x y z z' : A.Obj} (h : z' ≠ z)
    (a : A.Hom y z) (m : A.matrixCStarAlgebra) :
    entryMat A x z' (entryToMat A y z a * m) = 0 := by
  induction m using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((entryMat A x z').continuous.comp (continuous_const_mul _))
      continuous_const
  | ih M =>
    rw [entryToMat_apply, ← UniformSpace.Completion.coe_mul', entryMat_coe, single_mul_entry]
    split_ifs with h'; exacts [absurd h' h, rfl]
lemma entryMat_mul_entryToMat_diag {x : A.Obj} (m : A.matrixCStarAlgebra) (a : A.Hom x x) :
    entryMat A x x (m * entryToMat A x x a) = A.comp (entryMat A x x m) a :=
  entryMat_mul_entryToMat m a
lemma entryMat_entryToMat_diag_mul {x : A.Obj} (a : A.Hom x x) (m : A.matrixCStarAlgebra) :
    entryMat A x x (entryToMat A x x a * m) = A.comp a (entryMat A x x m) :=
  entryMat_entryToMat_mul a m

end EntryMaps
end MatrixCStarAlgebra

/-! ### Unitality characterization -/

section Unitality
variable (A : CStarCategory.{u, v})

private lemma subsingleton_hom_of_subsingleton_end {x : A.Obj}
    (h : Subsingleton (A.Hom x x)) (y : A.Obj) :
    Subsingleton (A.Hom x y) ∧ Subsingleton (A.Hom y x) := by
  refine ⟨⟨fun f g ↦ ?_⟩, ⟨fun f g ↦ ?_⟩⟩
  · rw [← sub_eq_zero, ← A.star_comp_self_eq_zero_iff]; exact @Subsingleton.elim _ h _ 0
  · rw [← sub_eq_zero, ← A.comp_star_self_eq_zero_iff]; exact @Subsingleton.elim _ h _ 0

/-- Exact unitality characterization for `A.matrixCStarAlgebra`: it admits a two-sided identity
if and only if only finitely many objects have nontrivial endomorphism algebra and every object has
a two-sided endomorphism unit. -/
theorem matrixCStarAlgebra_exists_unit_iff :
    (∃ u : A.matrixCStarAlgebra, ∀ m : A.matrixCStarAlgebra, u * m = m ∧ m * u = m) ↔
      { x : A.Obj | Nontrivial (A.Hom x x) }.Finite ∧ ∀ x : A.Obj, A.HasEndUnit x := by
  classical
  constructor
  · rintro ⟨u, hu⟩
    have hunit : ∀ x : A.Obj, A.HasEndUnit x := fun x ↦ ⟨entryMat A x x u,
      fun f ↦ by rw [← entryMat_mul_entryToMat_diag, (hu _).1, entryMat_entryToMat],
      fun f ↦ by rw [← entryMat_entryToMat_diag_mul, (hu _).2, entryMat_entryToMat]⟩
    obtain ⟨_, ⟨M, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
      (UniformSpace.Completion.denseRange_coe u) (1 / 2) (by norm_num)
    have hM : ‖u - (M : A.matrixCStarAlgebra)‖ < (1 / 2 : ℝ) := by simpa [dist_eq_norm] using hdist
    refine ⟨M.objFinset.finite_toSet.subset fun x hx ↦ ?_, hunit⟩
    by_contra hx_not
    have hzero : ∀ a : A.Hom x x, a = 0 := fun a ↦ by
      have hMa : (M : A.matrixCStarAlgebra) * entryToMat A x x a = 0 := by
        rw [entryToMat_apply, ← UniformSpace.Completion.coe_mul']
        suffices M * FinitelySupportedMatrix.single x x a = 0 by
          rw [this, UniformSpace.Completion.coe_zero]
        ext p q; rw [FinitelySupportedMatrix.mul_single_entry]; split_ifs with hpx
        · rcases hpx with rfl; rw [show M.entry p q = 0 from by_contra fun hne ↦
            hx_not (FinitelySupportedMatrix.mem_objFinset_of_entry_ne_zero hne).1, A.zero_comp]; rfl
        · rfl
      have hle : ‖a‖ ≤ (1 / 2 : ℝ) * ‖a‖ :=
        calc ‖a‖ = ‖(u - (M : A.matrixCStarAlgebra)) * entryToMat A x x a‖ := by
              rw [sub_mul, (hu _).1, hMa, sub_zero, norm_entryToMat]
          _ ≤ ‖u - (M : A.matrixCStarAlgebra)‖ * ‖entryToMat A x x a‖ := norm_mul_le _ _
          _ ≤ (1 / 2 : ℝ) * ‖a‖ := by
              rw [norm_entryToMat]; exact mul_le_mul_of_nonneg_right hM.le (norm_nonneg a)
      rw [← norm_eq_zero]; linarith [norm_nonneg a]
    obtain ⟨a, b, hab⟩ := hx; exact hab ((hzero a).trans (hzero b).symm)
  · rintro ⟨hfin, hunit⟩
    let u₀ : FinitelySupportedMatrix A :=
      ∑ x ∈ hfin.toFinset, FinitelySupportedMatrix.single x x (Classical.choose (hunit x))
    have hu₀ : ∀ M : FinitelySupportedMatrix A, u₀ * M = M ∧ M * u₀ = M := fun M ↦ ⟨by
      ext x y; rw [Finset.sum_mul, FinitelySupportedMatrix.sum_entry]
      by_cases hy : y ∈ hfin.toFinset
      · rw [Finset.sum_eq_single_of_mem y hy (fun w _ hwy ↦ by
            rw [FinitelySupportedMatrix.single_mul_entry]; split_ifs with h <;> simp_all),
          FinitelySupportedMatrix.single_mul_entry]; split_ifs with h
        exacts [A.endUnit_comp_left (Classical.choose_spec (hunit y)).1 (M.entry x y), absurd rfl h]
      · exact @Subsingleton.elim _ (subsingleton_hom_of_subsingleton_end A
          (not_nontrivial_iff_subsingleton.mp fun hnt ↦ hy (hfin.mem_toFinset.mpr hnt)) x).2 _ _, by
      ext x y; rw [Finset.mul_sum, FinitelySupportedMatrix.sum_entry]
      by_cases hx : x ∈ hfin.toFinset
      · rw [Finset.sum_eq_single_of_mem x hx (fun w _ hwx ↦ by
            rw [FinitelySupportedMatrix.mul_single_entry]; split_ifs with h <;> simp_all),
          FinitelySupportedMatrix.mul_single_entry]; split_ifs with h
        · exact A.comp_endUnit_right (Classical.choose_spec (hunit x)).2 (M.entry x y)
        · exact absurd rfl h
      · exact @Subsingleton.elim _ (subsingleton_hom_of_subsingleton_end A
          (not_nontrivial_iff_subsingleton.mp fun hnt ↦ hx (hfin.mem_toFinset.mpr hnt)) y).1 _ _⟩
    refine ⟨(u₀ : A.matrixCStarAlgebra), fun m ↦ ⟨?_, ?_⟩⟩ <;>
    · induction m using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih M => first | rw [← UniformSpace.Completion.coe_mul', (hu₀ M).1]
                      | rw [← UniformSpace.Completion.coe_mul', (hu₀ M).2]

/-- When every object of `A` has nontrivial endomorphism algebra, `A.matrixCStarAlgebra` admits a
two-sided unit if and only if `A.Obj` is finite and every object has an endomorphism unit. -/
theorem matrixCStarAlgebra_exists_unit_iff_of_nontrivial
    (hnt : ∀ x : A.Obj, Nontrivial (A.Hom x x)) :
    (∃ u : A.matrixCStarAlgebra, ∀ m : A.matrixCStarAlgebra, u * m = m ∧ m * u = m) ↔
      Finite A.Obj ∧ ∀ x : A.Obj, A.HasEndUnit x := by
  rw [matrixCStarAlgebra_exists_unit_iff,
    show { x : A.Obj | Nontrivial (A.Hom x x) } = Set.univ from Set.eq_univ_of_forall hnt,
    Set.finite_univ_iff]

end Unitality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: the matrix $C^*$-algebra of the single-object category `ofCStarAlgebra ℂ`
is $*$-algebra isomorphic to `ℂ`. -/
noncomputable def matrixCStarAlgebraComplexEquiv :
    (ofCStarAlgebra.{0, 0} ℂ).matrixCStarAlgebra ≃⋆ₐ[ℂ] ℂ where
  toFun := entryMat (ofCStarAlgebra.{0, 0} ℂ)
    (PUnit.unit : (ofCStarAlgebra.{0, 0} ℂ).Obj) PUnit.unit
  invFun := entryToMat (ofCStarAlgebra.{0, 0} ℂ)
    (PUnit.unit : (ofCStarAlgebra.{0, 0} ℂ).Obj) PUnit.unit
  left_inv m := by
    let A := ofCStarAlgebra.{0, 0} ℂ; let x₀ : A.Obj := PUnit.unit
    have hsub : Subsingleton A.Obj := inferInstanceAs (Subsingleton PUnit)
    change entryToMat A x₀ x₀ (entryMat A x₀ x₀ m) = m
    induction m using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((entryToMat A x₀ x₀).continuous.comp (entryMat A x₀ x₀).continuous) continuous_id
    | ih M =>
      rw [entryMat_coe, entryToMat_apply]; congr 1; ext x y
      rw [hsub.elim x x₀, hsub.elim y x₀]; simp
  right_inv z := entryMat_entryToMat (ofCStarAlgebra.{0, 0} ℂ)
    (PUnit.unit : (ofCStarAlgebra.{0, 0} ℂ).Obj) PUnit.unit z
  map_mul' m₁ m₂ := by
    let A := ofCStarAlgebra.{0, 0} ℂ; let x₀ : A.Obj := PUnit.unit
    have hsub : Subsingleton A.Obj := inferInstanceAs (Subsingleton PUnit)
    change entryMat A x₀ x₀ (m₁ * m₂) = entryMat A x₀ x₀ m₁ * entryMat A x₀ x₀ m₂
    induction m₁, m₂ using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq ((entryMat A x₀ x₀).continuous.comp continuous_mul)
        (((entryMat A x₀ x₀).continuous.comp continuous_fst).mul
          ((entryMat A x₀ x₀).continuous.comp continuous_snd))
    | ih M₁ M₂ =>
      rw [← UniformSpace.Completion.coe_mul', entryMat_coe, entryMat_coe, entryMat_coe,
        FinitelySupportedMatrix.mul_entry_eq_sum M₁ M₂ x₀ x₀ {x₀}
          (fun w _ _ ↦ Finset.mem_singleton.mpr (hsub.elim w x₀)), Finset.sum_singleton]; rfl
  map_add' m₁ m₂ := by
    let x₀ : (ofCStarAlgebra.{0, 0} ℂ).Obj := PUnit.unit
    exact (entryMat (ofCStarAlgebra.{0, 0} ℂ) x₀ x₀).map_add m₁ m₂
  map_smul' c m := by
    let x₀ : (ofCStarAlgebra.{0, 0} ℂ).Obj := PUnit.unit
    exact (entryMat (ofCStarAlgebra.{0, 0} ℂ) x₀ x₀).map_smul c m
  map_star' m := by
    let A := ofCStarAlgebra.{0, 0} ℂ; let x₀ : A.Obj := PUnit.unit
    change entryMat A x₀ x₀ (star m) = star (entryMat A x₀ x₀ m)
    induction m using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((entryMat A x₀ x₀).continuous.comp continuous_star)
        (continuous_star.comp (entryMat A x₀ x₀).continuous)
    | ih M => rw [← UniformSpace.Completion.coe_star, entryMat_coe, entryMat_coe]; rfl

@[simp, grind =] lemma matrixCStarAlgebraComplexEquiv_apply
    (m : (ofCStarAlgebra.{0, 0} ℂ).matrixCStarAlgebra) :
    matrixCStarAlgebraComplexEquiv m = entryMat (ofCStarAlgebra.{0, 0} ℂ)
      (PUnit.unit : (ofCStarAlgebra.{0, 0} ℂ).Obj) PUnit.unit m := rfl
@[simp, grind =] lemma matrixCStarAlgebraComplexEquiv_symm_apply (z : ℂ) :
    matrixCStarAlgebraComplexEquiv.symm z = entryToMat (ofCStarAlgebra.{0, 0} ℂ)
      (PUnit.unit : (ofCStarAlgebra.{0, 0} ℂ).Obj) PUnit.unit z := rfl

/-- `[Nontrivial]` witness for `ofCStarAlgebra ℂ`: its matrix $C^*$-algebra is nontrivial and
unital. -/
theorem nontrivial_and_exists_unit_matrixCStarAlgebra_complex :
    Nontrivial (ofCStarAlgebra.{0, 0} ℂ).matrixCStarAlgebra ∧
      ∃ u : (ofCStarAlgebra.{0, 0} ℂ).matrixCStarAlgebra, ∀ m, u * m = m ∧ m * u = m := by
  let A := ofCStarAlgebra.{0, 0} ℂ; let x₀ : A.Obj := PUnit.unit
  refine ⟨matrixCStarAlgebraComplexEquiv.symm.injective.nontrivial,
    entryToMat A x₀ x₀ (show A.Hom x₀ x₀ from (1 : ℂ)), fun m ↦ ?_⟩
  have hm : m = entryToMat A x₀ x₀ (show A.Hom x₀ x₀ from matrixCStarAlgebraComplexEquiv m) :=
    (matrixCStarAlgebraComplexEquiv.left_inv m).symm
  rw [hm, entryToMat_mul_same, entryToMat_mul_same]; exact ⟨by simp [A], by simp [A]⟩

private noncomputable def discreteHomSub (p : ℕ → Prop) (x y : ℕ) : Submodule ℂ ℂ :=
  @ite _ (x = y ∧ p x) (Classical.propDecidable _) ⊤ ⊥

private lemma mem_discreteHomSub_eq_zero {p : ℕ → Prop} {x y : ℕ} {z : ℂ}
    (hz : z ∈ discreteHomSub p x y) (h : ¬ (x = y ∧ p x)) : z = 0 := by
  have heq : discreteHomSub p x y = ⊥ := by rw [discreteHomSub]; split_ifs; rfl
  rw [heq] at hz; exact (Submodule.mem_bot (R := ℂ)).mp hz

private noncomputable def discreteNatComplex (p : ℕ → Prop) : CStarCategory.{0, 0} where
  Obj := ℕ
  Hom x y := ↥(discreteHomSub p x y)
  instCompleteSpace x y := by
    classical exact (show IsClosed (discreteHomSub p x y : Set ℂ) by
      dsimp only [discreteHomSub]; split_ifs <;> simp).completeSpace_coe
  comp {x y z} f g := ⟨f.1 * g.1, by
    classical by_cases hyz : y = z ∧ p y
    · by_cases hxy : x = y ∧ p x
      · rcases hxy with ⟨rfl, hpx⟩; rcases hyz with ⟨rfl, _⟩; simp [discreteHomSub, hpx]
      · simp [mem_discreteHomSub_eq_zero g.2 hxy]
    · simp [mem_discreteHomSub_eq_zero f.2 hyz]⟩
  comp_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  add_comp _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ := Subtype.ext (mul_add _ _ _)
  smul_comp _ _ _ := Subtype.ext (mul_assoc _ _ _)
  comp_smul _ _ _ := Subtype.ext (by simp [smul_eq_mul, mul_left_comm])
  norm_comp_le f g := (norm_mul f.1 g.1).le
  starHom {x y} f := ⟨star f.1, by
    classical by_cases h : x = y ∧ p x
    · rcases h with ⟨rfl, hpx⟩; simp [discreteHomSub, hpx]
    · simp [mem_discreteHomSub_eq_zero f.2 h]⟩
  starHom_involutive _ := Subtype.ext (star_star _)
  starHom_add _ _ := Subtype.ext (star_add _ _)
  starHom_smul _ _ := Subtype.ext (by simp [smul_eq_mul])
  starHom_comp _ _ := Subtype.ext (star_mul _ _)
  norm_star_comp_self f := by
    change ‖star f.1 * f.1‖ = ‖f.1‖ ^ 2; rw [CStarRing.norm_star_mul_self, sq]
  exists_star_comp_self {x y} f := by
    classical by_cases h : x = y ∧ p x
    · rcases h with ⟨rfl, _⟩; exact ⟨f, rfl⟩
    · exact ⟨⟨0, Submodule.zero_mem _⟩, Subtype.ext (by simp [mem_discreteHomSub_eq_zero f.2 h])⟩

private lemma discreteNatComplex_nontrivial {p : ℕ → Prop} {x : ℕ} (hx : p x) :
    Nontrivial ((discreteNatComplex p).Hom x x) :=
  ⟨⟨⟨1, by classical simp [discreteHomSub, hx]⟩, ⟨0, Submodule.zero_mem _⟩,
    fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩

private lemma discreteNatComplex_hasEndUnit (p : ℕ → Prop) (x : ℕ) :
    (discreteNatComplex p).HasEndUnit x := by
  classical by_cases hx : p x
  · exact ⟨⟨1, by simp [discreteHomSub, hx]⟩,
      fun f ↦ Subtype.ext (one_mul f.1), fun f ↦ Subtype.ext (mul_one f.1)⟩
  · refine ⟨⟨0, Submodule.zero_mem _⟩, fun f ↦ Subtype.ext ?_, fun f ↦ Subtype.ext ?_⟩ <;>
    · dsimp only [discreteNatComplex]; simp [mem_discreteHomSub_eq_zero f.2 fun h ↦ hx h.2]

/-- Negative non-vacuity witness: over the discrete $C^*$-category on `ℕ` with fiber `ℂ`, every
object has a nontrivial unital endomorphism algebra and `matrixCStarAlgebra` is nontrivial, yet
`matrixCStarAlgebra` admits no two-sided unit. -/
theorem not_exists_unit_matrixCStarAlgebra_discrete_nat :
    ∃ D : CStarCategory.{0, 0},
      Infinite D.Obj ∧ (∀ x : D.Obj, Nontrivial (D.Hom x x)) ∧ (∀ x : D.Obj, D.HasEndUnit x) ∧
      Nontrivial D.matrixCStarAlgebra ∧
      ¬ ∃ u : D.matrixCStarAlgebra, ∀ m : D.matrixCStarAlgebra, u * m = m ∧ m * u = m := by
  let D := discreteNatComplex (fun _ ↦ True); let x₀ : D.Obj := (0 : ℕ)
  have hnt : ∀ x : D.Obj, Nontrivial (D.Hom x x) := fun _ ↦ discreteNatComplex_nontrivial trivial
  obtain ⟨a, b, hab⟩ := hnt x₀
  refine ⟨D, inferInstanceAs (Infinite ℕ), hnt, fun x ↦ discreteNatComplex_hasEndUnit _ x,
    ⟨⟨entryToMat D x₀ x₀ a, entryToMat D x₀ x₀ b,
      fun h ↦ hab (by simpa using congrArg (entryMat D x₀ x₀) h)⟩⟩, ?_⟩
  rw [matrixCStarAlgebra_exists_unit_iff_of_nontrivial D hnt]
  exact fun h ↦ @not_finite D.Obj (inferInstanceAs (Infinite ℕ)) h.1

/-- Sharpness witness for `matrixCStarAlgebra_exists_unit_iff`: a $C^*$-category with infinitely
many objects (`ℕ`) where only object `0` has nontrivial endomorphism algebra `ℂ` (and all other
hom-spaces are `0`) still has a unital `matrixCStarAlgebra`. -/
theorem exists_unit_matrixCStarAlgebra_infinite_zero_objs :
    ∃ A : CStarCategory.{0, 0},
      Infinite A.Obj ∧ (∀ x : A.Obj, A.HasEndUnit x) ∧ Nontrivial A.matrixCStarAlgebra ∧
      ∃ u : A.matrixCStarAlgebra, ∀ m : A.matrixCStarAlgebra, u * m = m ∧ m * u = m := by
  let A := discreteNatComplex (fun n ↦ n = 0); let x₀ : A.Obj := (0 : ℕ)
  obtain ⟨a, b, hab⟩ := discreteNatComplex_nontrivial (p := fun n ↦ n = 0) rfl
  refine ⟨A, inferInstanceAs (Infinite ℕ), fun x ↦ discreteNatComplex_hasEndUnit _ x,
    ⟨⟨entryToMat A x₀ x₀ a, entryToMat A x₀ x₀ b,
      fun h ↦ hab (by simpa using congrArg (entryMat A x₀ x₀) h)⟩⟩,
    (matrixCStarAlgebra_exists_unit_iff A).mpr ⟨(Set.finite_singleton x₀).subset fun x hx ↦ ?_,
      fun x ↦ discreteNatComplex_hasEndUnit _ x⟩⟩
  by_contra hx0; obtain ⟨f, g, hfg⟩ := hx
  exact hfg (Subtype.ext ((mem_discreteHomSub_eq_zero f.2 fun h ↦ hx0 h.2).trans
    (mem_discreteHomSub_eq_zero g.2 fun h ↦ hx0 h.2).symm))

end Witnesses
end CStarCategory
