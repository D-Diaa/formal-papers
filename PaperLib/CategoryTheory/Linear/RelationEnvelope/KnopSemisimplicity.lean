module

public import PaperLib.AlgebraicGeometry.Motives.SemisimpleKaroubi
public import PaperLib.CategoryTheory.Linear.RelationEnvelope.DegreeOne
public import Mathlib.CategoryTheory.Preadditive.Mat

import PaperLib.CategoryTheory.RegularCategory.RelationEnvelope.GhostSemisimplicity

/-!
# Additive and Karoubi Relation Envelopes and Knop's Semisimplicity Theorem

This module develops the additive matrix envelope `Mat_` and Karoubi envelope `Karoubi (Mat_ _)` of
linear relation categories over a finite field, establishing:

1. **Universe-polymorphic additive-envelope equivalence transfer**:
   `PaperLib.CategoryTheory.Mat_.mapFunctor` and `PaperLib.CategoryTheory.Equivalence.mapMat_` lift
   any additive functor or additive equivalence `C ≌ D` across arbitrary object and morphism
   universes to `Mat_ C ≌ Mat_ D`, yielding
   `PaperLib.CategoryTheory.Equivalence.hasSemisimpleEnd_mat_iff`.
2. **Categorical sharpness at critical parameter $t = 1 = q^0$ and non-vacuity**:
   `PaperLib.CategoryTheory.LinearRelationCat.not_hasSemisimpleEnd_mat_one`,
   `PaperLib.CategoryTheory.LinearRelationCat.not_hasSemisimpleEnd_mat_pow_zero`, and
   `PaperLib.CategoryTheory.SkeletalLinearRelationCat.not_hasSemisimpleEnd_mat_one` refute both von
   Neumann regularity and endomorphism-ring semisimplicity of the matrix envelope at $t = 1 = q^0$,
   while `PaperLib.CategoryTheory.LinearRelationCat.zero_ne_card_pow` and
   `PaperLib.CategoryTheory.LinearRelationCat.neg_one_ne_card_pow` witness non-critical parameters
   in every characteristic-zero field.
3. **Knop's Semisimplicity Theorem and Karoubi consequences**:
   `PaperLib.CategoryTheory.LinearRelationCat.hasSemisimpleEnd_mat` proves Knop's theorem (Adv.
   Math. 214 (2007), Theorems 6.3 and 8.4) that
   `HasSemisimpleEnd (Mat_ (LinearRelationCat Fq k t))` holds over any finite field `Fq` and
   characteristic-zero field `k` whenever `∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n`. Combining this
   with Jannsen's categorical semisimplicity criterion from
   `PaperLib.AlgebraicGeometry.Motives.SemisimpleKaroubi` yields semisimplicity of `Mat_` and
   finite-semisimple abelianity of `Karoubi (Mat_ _)` for `LinearRelationCat`,
   `SkeletalLinearRelationCat`, and any additively equivalent category `C`.

## Main definitions

- `PaperLib.CategoryTheory.Mat_.mapFunctor`, `PaperLib.CategoryTheory.Equivalence.mapMat_`:
  universe-polymorphic functoriality and equivalence lifting on `Mat_`.
- `PaperLib.CategoryTheory.LinearRelationCat.karoubiMatAbelian`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.karoubiMatAbelian`,
  `PaperLib.CategoryTheory.LinearRelationCat.karoubiMatAbelianOfEquivalence`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.karoubiMatAbelianOfEquivalence`:
  abelian category structures on Karoubi-additive relation envelopes at non-critical parameters.

## Main results

- `PaperLib.CategoryTheory.Equivalence.hasSemisimpleEnd_mat_iff`:
  invariance of `HasSemisimpleEnd (Mat_ _)` across additive equivalences.
- `PaperLib.CategoryTheory.LinearRelationCat.not_isVonNeumannRegularCategory_mat_one`,
  `PaperLib.CategoryTheory.LinearRelationCat.not_hasSemisimpleEnd_mat_one`,
  `PaperLib.CategoryTheory.LinearRelationCat.not_hasSemisimpleEnd_mat_pow_zero`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.not_hasSemisimpleEnd_mat_one`:
  sharpness refuting `HasSemisimpleEnd` and `IsVonNeumannRegularCategory` at $t = 1 = q^0$.
- `PaperLib.CategoryTheory.LinearRelationCat.hasSemisimpleEnd_mat`:
  Knop's Semisimplicity Theorem proved under standard Lean axioms.
- `PaperLib.CategoryTheory.SkeletalLinearRelationCat.hasSemisimpleEnd_mat`,
  `PaperLib.CategoryTheory.LinearRelationCat.isFiniteSemisimpleCategory_karoubiMat`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.isFiniteSemisimpleCategory_karoubiMat`,
  `PaperLib.CategoryTheory.LinearRelationCat.hasSemisimpleEnd_mat_of_equivalence`,
  `LinearRelationCat.isFiniteSemisimpleCategory_karoubiMat_of_equivalence`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.hasSemisimpleEnd_mat_of_equivalence`,
  `SkeletalLinearRelationCat.isFiniteSemisimpleCategory_karoubiMat_of_equivalence`
  (all under `PaperLib.CategoryTheory`):
  semisimplicity and finite-semisimple abelianity for skeletal and equivalent envelopes.

## References

- F. Knop, *Tensor envelopes of regular categories*, Adv. Math. **214** (2007), no. 2, 571–617,
  DOI `10.1016/j.aim.2007.03.001`.
- U. Jannsen, *Motives, numerical equivalence, and semi-simplicity*, Invent. Math. **107** (1992),
  no. 1, 447–452, DOI `10.1007/bf01231898`.
-/

public section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits TauCeti
open CategoryTheory.Mat_ (id_apply_self id_apply_of_ne embedding)

private abbrev mat_comp_apply := @CategoryTheory.Mat_.comp_apply

namespace PaperLib

open scoped PaperLib.CategoryTheory
open PaperLib.CategoryTheory.Equivalence (hasSemisimpleEnd_iff isVonNeumannRegularCategory_iff)
open PaperLib.CategoryTheory.Idempotents
  (karoubiAbelianOfHasSemisimpleEnd isFiniteSemisimpleCategory_karoubi)

namespace CategoryTheory

universe u v u₁ v₁ u₂ v₂

section MatEquivalence

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- Lift an additive functor `F : C ⥤ D` across arbitrary object and morphism universes to a functor
`Mat_ C ⥤ Mat_ D` on additive matrix envelopes. -/
@[expose, simps]
def Mat_.mapFunctor (F : C ⥤ D) [F.Additive] : Mat_ C ⥤ Mat_ D where
  obj M := ⟨M.ι, fun i ↦ F.obj (M.X i)⟩
  map f i j := F.map (f i j)
  map_id M := by
    ext i j
    change F.map ((𝟙 M) i j) = (𝟙 (⟨M.ι, fun k ↦ F.obj (M.X k)⟩ : Mat_ D)) i j
    by_cases h : i = j
    · subst h
      simp [id_apply_self]
    · rw [id_apply_of_ne M i j h, id_apply_of_ne _ i j h, Functor.map_zero]
  map_comp f g := by
    ext i m
    change F.map ((f ≫ g) i m) = ∑ x, F.map (f i x) ≫ F.map (g x m)
    rw [mat_comp_apply, ← Functor.mapAddHom_apply, map_sum]
    simp

instance (F : C ⥤ D) [F.Additive] : (Mat_.mapFunctor F).Additive where
  map_add {X Y f g} := by
    ext i j
    change F.map (f i j + g i j) = F.map (f i j) + F.map (g i j)
    exact F.map_add

instance (F : C ⥤ D) [F.Additive] [F.Faithful] : (Mat_.mapFunctor F).Faithful where
  map_injective h := by
    ext i j
    exact F.map_injective (congrFun (congrFun h i) j)

instance (F : C ⥤ D) [F.Additive] [F.Full] : (Mat_.mapFunctor F).Full where
  map_surjective g :=
    ⟨fun i j ↦ F.preimage (g i j), by ext i j; exact F.map_preimage (g i j)⟩

instance (F : C ⥤ D) [F.Additive] [F.EssSurj] : (Mat_.mapFunctor F).EssSurj where
  mem_essImage N := by
    classical
    let M : Mat_ C := ⟨N.ι, fun i ↦ F.objPreimage (N.X i)⟩
    let M' : Mat_ D := ⟨N.ι, fun i ↦ F.obj (F.objPreimage (N.X i))⟩
    let fHom : M' ⟶ N := fun i j ↦
      if h : i = j then
        eqToHom (congrArg (fun x ↦ F.obj (F.objPreimage (N.X x))) h) ≫
          (F.objObjPreimageIso (N.X j)).hom
      else 0
    let fInv : N ⟶ M' := fun i j ↦
      if h : i = j then
        (F.objObjPreimageIso (N.X i)).inv ≫
          eqToHom (congrArg (fun x ↦ F.obj (F.objPreimage (N.X x))) h)
      else 0
    let e₀ : M' ≅ N :=
      { hom := fHom
        inv := fInv
        hom_inv_id := by
          ext i m
          rw [mat_comp_apply, Finset.sum_eq_single i]
          · by_cases him : i = m
            · subst him
              simp [fHom, fInv, id_apply_self]
            · simp [fHom, fInv, him, id_apply_of_ne M' i m him]
          · intro j _ hji
            simp [fHom, Ne.symm hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        inv_hom_id := by
          ext i m
          rw [mat_comp_apply, Finset.sum_eq_single i]
          · by_cases him : i = m
            · subst him
              simp [fHom, fInv, id_apply_self]
            · simp [fHom, fInv, him, id_apply_of_ne N i m him]
          · intro j _ hji
            simp [fInv, Ne.symm hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi }
    exact ⟨M, ⟨e₀⟩⟩

noncomputable instance (F : C ⥤ D) [F.Additive] [F.IsEquivalence] :
    (Mat_.mapFunctor F).IsEquivalence where

/-- Any additive equivalence `e : C ≌ D` between preadditive categories lifts across arbitrary
universes to an equivalence `Mat_ C ≌ Mat_ D` of additive matrix envelopes. -/
noncomputable def Equivalence.mapMat_ (e : C ≌ D) [e.functor.Additive] :
    Mat_ C ≌ Mat_ D :=
  (Mat_.mapFunctor e.functor).asEquivalence

instance (e : C ≌ D) [e.functor.Additive] : (Equivalence.mapMat_ e).functor.Additive :=
  inferInstanceAs (Mat_.mapFunctor e.functor).Additive

/-- Additive equivalences between preadditive categories preserve `HasSemisimpleEnd` on additive
matrix envelopes. -/
theorem Equivalence.hasSemisimpleEnd_mat_iff (e : C ≌ D) [e.functor.Additive] :
    HasSemisimpleEnd (Mat_ C) ↔ HasSemisimpleEnd (Mat_ D) :=
  hasSemisimpleEnd_iff (Equivalence.mapMat_ e)

end MatEquivalence

section SharpnessAndWitnesses

namespace LinearRelationCat

variable (Fq : Type u) [Field Fq] [Finite Fq] (k : Type v) [CommRing k]

/-- At the critical parameter `t = 1`, `LinearRelationCat Fq k 1` is not von Neumann regular over
any nontrivial commutative ring `k`. -/
theorem not_isVonNeumannRegularCategory_one [Nontrivial k] :
    ¬ IsVonNeumannRegularCategory (LinearRelationCat Fq k 1) := by
  intro hreg
  obtain ⟨g, hg⟩ := hreg.exists_inner_inverse (criticalDegenerateEnd Fq k).asHom
  have hmul : criticalDegenerateEnd Fq k * End.of g * criticalDegenerateEnd Fq k =
      criticalDegenerateEnd Fq k := by
    ext1
    exact hg
  exact not_exists_mul_mul_eq_criticalDegenerateEnd Fq k ⟨End.of g, hmul⟩

/-- At the critical parameter `t = 1`, `LinearRelationCat Fq k 1` does not have semisimple
endomorphism rings over any nontrivial commutative ring `k`. -/
theorem not_hasSemisimpleEnd_one [Nontrivial k] :
    ¬ HasSemisimpleEnd (LinearRelationCat Fq k 1) := by
  intro hss
  exact not_isSemisimpleRing_end_one Fq k (hss.isSemisimpleRing_end (of Fq k 1 Fq))

/-- At the critical parameter `t = 1`, the additive matrix envelope
`Mat_ (LinearRelationCat Fq k 1)` is not von Neumann regular over any nontrivial commutative ring
`k`. -/
theorem not_isVonNeumannRegularCategory_mat_one [Nontrivial k] :
    ¬ IsVonNeumannRegularCategory (Mat_ (LinearRelationCat Fq k 1)) := by
  intro hreg
  let emb := embedding (LinearRelationCat Fq k 1)
  let hff : emb.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful emb
  obtain ⟨G, hG⟩ := hreg.exists_inner_inverse
    (emb.map (criticalDegenerateEnd Fq k).asHom)
  have hg : (criticalDegenerateEnd Fq k).asHom ≫ hff.preimage G ≫
      (criticalDegenerateEnd Fq k).asHom = (criticalDegenerateEnd Fq k).asHom := by
    apply emb.map_injective
    simpa [Functor.map_comp, hff.map_preimage] using hG
  have hmul : criticalDegenerateEnd Fq k * End.of (hff.preimage G) * criticalDegenerateEnd Fq k =
      criticalDegenerateEnd Fq k := by
    ext1
    exact hg
  exact not_exists_mul_mul_eq_criticalDegenerateEnd Fq k ⟨End.of (hff.preimage G), hmul⟩

/-- **Critical Sharpness for `Mat_ (LinearRelationCat Fq k 1)`**:
at `t = 1` over any nontrivial commutative ring `k` (in particular, any field of characteristic
zero), `Mat_ (LinearRelationCat Fq k 1)` does not satisfy `HasSemisimpleEnd`. -/
theorem not_hasSemisimpleEnd_mat_one [Nontrivial k] :
    ¬ HasSemisimpleEnd (Mat_ (LinearRelationCat Fq k 1)) := by
  intro hss
  have hsub : HasSemisimpleEnd (LinearRelationCat Fq k 1) :=
    HasSemisimpleEnd.of_fullyFaithful (embedding (LinearRelationCat Fq k 1))
      (Functor.FullyFaithful.ofFullyFaithful (embedding (LinearRelationCat Fq k 1)))
  exact not_hasSemisimpleEnd_one Fq k hsub

/-- **Sharpness of Knop's Non-Critical Hypothesis at `n = 0`**:
specializing `t = (Nat.card Fq : k) ^ 0` violates `HasSemisimpleEnd` on
`Mat_ (LinearRelationCat Fq k t)` over every nontrivial commutative ring `k`. -/
theorem not_hasSemisimpleEnd_mat_pow_zero [Nontrivial k] :
    ¬ HasSemisimpleEnd (Mat_ (LinearRelationCat Fq k ((Nat.card Fq : k) ^ 0))) := by
  rw [pow_zero]
  exact not_hasSemisimpleEnd_mat_one Fq k

/-- In any characteristic-zero field `K`, `t = 0` satisfies Knop's non-critical condition
`∀ n : ℕ, (0 : K) ≠ (Nat.card Fq : K) ^ n` for every finite field `Fq`. -/
theorem zero_ne_card_pow (K : Type v) [Field K] [CharZero K] (n : ℕ) :
    (0 : K) ≠ (Nat.card Fq : K) ^ n := by
  rw [← Nat.cast_pow]
  exact (Nat.cast_ne_zero.mpr (pow_ne_zero n (Nat.pos_iff_ne_zero.mp Nat.card_pos))).symm

omit [Field Fq] [Finite Fq] in
/-- In any characteristic-zero field `K`, `t = -1` satisfies Knop's non-critical condition
`∀ n : ℕ, (-1 : K) ≠ (Nat.card Fq : K) ^ n` for every finite field `Fq`. -/
theorem neg_one_ne_card_pow (K : Type v) [Field K] [CharZero K] (n : ℕ) :
    (-1 : K) ≠ (Nat.card Fq : K) ^ n := by
  intro h
  have hsum : ((Nat.card Fq ^ n + 1 : ℕ) : K) = 0 := by
    push_cast
    linear_combination -h
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) hsum

end LinearRelationCat

namespace SkeletalLinearRelationCat

variable (Fq : Type u) [Field Fq] [Finite Fq] (k : Type v) [CommRing k]

/-- At `t = 1`, `Mat_ (SkeletalLinearRelationCat Fq k 1)` is not von Neumann regular over any
nontrivial commutative ring `k`. -/
theorem not_isVonNeumannRegularCategory_mat_one [Nontrivial k] :
    ¬ IsVonNeumannRegularCategory (Mat_ (SkeletalLinearRelationCat Fq k 1)) := by
  rw [Equivalence.isVonNeumannRegularCategory_iff (Equivalence.mapMat_ (equivalence Fq k 1))]
  exact LinearRelationCat.not_isVonNeumannRegularCategory_mat_one Fq k

/-- At `t = 1`, `Mat_ (SkeletalLinearRelationCat Fq k 1)` does not satisfy `HasSemisimpleEnd` over
any nontrivial commutative ring `k`. -/
theorem not_hasSemisimpleEnd_mat_one [Nontrivial k] :
    ¬ HasSemisimpleEnd (Mat_ (SkeletalLinearRelationCat Fq k 1)) := by
  rw [Equivalence.hasSemisimpleEnd_mat_iff (equivalence Fq k 1)]
  exact LinearRelationCat.not_hasSemisimpleEnd_mat_one Fq k

end SkeletalLinearRelationCat

end SharpnessAndWitnesses

section KnopMegatheorem

namespace LinearRelationCat

/-- **Knop's Semisimplicity Theorem for Linear Relation Envelopes**
(F. Knop, *Tensor envelopes of regular categories*, Adv. Math. 214 (2007), no. 2,
Theorem 6.3 & Theorem 8.4, pp. 571–617):
over any finite field `Fq` and any field `k` of characteristic zero, if `t : k` is not of the form
`(Nat.card Fq : k) ^ n` for any `n : ℕ`, then every object of the additive matrix envelope
`Mat_ (LinearRelationCat Fq k t)` has a semisimple endomorphism ring. -/
theorem hasSemisimpleEnd_mat
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    HasSemisimpleEnd (Mat_ (LinearRelationCat Fq k t)) :=
  (Equivalence.hasSemisimpleEnd_mat_iff (SkeletalLinearRelationCat.equivalence Fq k t)).mp
    (RelationEnvelope.hasSemisimpleEnd_mat_skeletal Fq k ht)

/-- Under the hypotheses of Knop's semisimplicity theorem, the Karoubi-additive envelope
`Karoubi (Mat_ (LinearRelationCat Fq k t))` is an abelian category. -/
@[instance_reducible]
noncomputable def karoubiMatAbelian
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    Abelian (Karoubi (Mat_ (LinearRelationCat Fq k t))) :=
  have := hasSemisimpleEnd_mat Fq k ht
  karoubiAbelianOfHasSemisimpleEnd (Mat_ (LinearRelationCat Fq k t))

/-- Under the hypotheses of Knop's semisimplicity theorem, the Karoubi-additive envelope
`Karoubi (Mat_ (LinearRelationCat Fq k t))` is a finite-semisimple abelian category. -/
theorem isFiniteSemisimpleCategory_karoubiMat
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    let _ := karoubiMatAbelian Fq k ht
    IsFiniteSemisimpleCategory (Karoubi (Mat_ (LinearRelationCat Fq k t))) := by
  have := hasSemisimpleEnd_mat Fq k ht
  exact isFiniteSemisimpleCategory_karoubi (Mat_ (LinearRelationCat Fq k t))

/-- For any preadditive category `C` additively equivalent to `LinearRelationCat Fq k t`, every
object of `Mat_ C` has a semisimple endomorphism ring whenever `t` avoids powers of `Nat.card Fq`
in a characteristic-zero field `k`. -/
theorem hasSemisimpleEnd_mat_of_equivalence
    {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {Fq : Type u} [Field Fq] [Finite Fq]
    {k : Type v} [Field k] [CharZero k] {t : k}
    (e : C ≌ LinearRelationCat Fq k t) [e.functor.Additive]
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    HasSemisimpleEnd (Mat_ C) :=
  (Equivalence.hasSemisimpleEnd_mat_iff e).mpr (hasSemisimpleEnd_mat Fq k ht)

/-- For any preadditive category `C` additively equivalent to `LinearRelationCat Fq k t`, the
Karoubi-additive envelope `Karoubi (Mat_ C)` is an abelian category at non-critical parameters. -/
@[instance_reducible]
noncomputable def karoubiMatAbelianOfEquivalence
    {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {Fq : Type u} [Field Fq] [Finite Fq]
    {k : Type v} [Field k] [CharZero k] {t : k}
    (e : C ≌ LinearRelationCat Fq k t) [e.functor.Additive]
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    Abelian (Karoubi (Mat_ C)) :=
  have := hasSemisimpleEnd_mat_of_equivalence e ht
  karoubiAbelianOfHasSemisimpleEnd (Mat_ C)

/-- For any preadditive category `C` additively equivalent to `LinearRelationCat Fq k t`, the
Karoubi-additive envelope `Karoubi (Mat_ C)` is a finite-semisimple abelian category at
non-critical parameters. -/
theorem isFiniteSemisimpleCategory_karoubiMat_of_equivalence
    {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {Fq : Type u} [Field Fq] [Finite Fq]
    {k : Type v} [Field k] [CharZero k] {t : k}
    (e : C ≌ LinearRelationCat Fq k t) [e.functor.Additive]
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    let _ := karoubiMatAbelianOfEquivalence e ht
    IsFiniteSemisimpleCategory (Karoubi (Mat_ C)) := by
  have := hasSemisimpleEnd_mat_of_equivalence e ht
  exact isFiniteSemisimpleCategory_karoubi (Mat_ C)

end LinearRelationCat

namespace SkeletalLinearRelationCat

/-- Knop's semisimplicity theorem transferred to the skeletal linear relation category:
when `k` has characteristic zero and `t` avoids all powers of `Nat.card Fq`, every object of
`Mat_ (SkeletalLinearRelationCat Fq k t)` has a semisimple endomorphism ring. -/
theorem hasSemisimpleEnd_mat
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    HasSemisimpleEnd (Mat_ (SkeletalLinearRelationCat Fq k t)) :=
  LinearRelationCat.hasSemisimpleEnd_mat_of_equivalence (equivalence Fq k t) ht

/-- Under the hypotheses of Knop's semisimplicity theorem, the skeletal Karoubi-additive envelope
`Karoubi (Mat_ (SkeletalLinearRelationCat Fq k t))` is an abelian category. -/
@[instance_reducible]
noncomputable def karoubiMatAbelian
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    Abelian (Karoubi (Mat_ (SkeletalLinearRelationCat Fq k t))) :=
  have := hasSemisimpleEnd_mat Fq k ht
  karoubiAbelianOfHasSemisimpleEnd (Mat_ (SkeletalLinearRelationCat Fq k t))

/-- Under the hypotheses of Knop's semisimplicity theorem, the skeletal Karoubi-additive envelope
`Karoubi (Mat_ (SkeletalLinearRelationCat Fq k t))` is a finite-semisimple abelian category. -/
theorem isFiniteSemisimpleCategory_karoubiMat
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    let _ := karoubiMatAbelian Fq k ht
    IsFiniteSemisimpleCategory (Karoubi (Mat_ (SkeletalLinearRelationCat Fq k t))) := by
  have := hasSemisimpleEnd_mat Fq k ht
  exact isFiniteSemisimpleCategory_karoubi (Mat_ (SkeletalLinearRelationCat Fq k t))

/-- For any preadditive category `C` additively equivalent to `SkeletalLinearRelationCat Fq k t`,
every object of `Mat_ C` has a semisimple endomorphism ring at non-critical parameters. -/
theorem hasSemisimpleEnd_mat_of_equivalence
    {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {Fq : Type u} [Field Fq] [Finite Fq]
    {k : Type v} [Field k] [CharZero k] {t : k}
    (e : C ≌ SkeletalLinearRelationCat Fq k t) [e.functor.Additive]
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    HasSemisimpleEnd (Mat_ C) :=
  (Equivalence.hasSemisimpleEnd_mat_iff e).mpr (hasSemisimpleEnd_mat Fq k ht)

/-- For any preadditive category `C` additively equivalent to `SkeletalLinearRelationCat Fq k t`,
`Karoubi (Mat_ C)` is an abelian category at non-critical parameters. -/
@[instance_reducible]
noncomputable def karoubiMatAbelianOfEquivalence
    {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {Fq : Type u} [Field Fq] [Finite Fq]
    {k : Type v} [Field k] [CharZero k] {t : k}
    (e : C ≌ SkeletalLinearRelationCat Fq k t) [e.functor.Additive]
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    Abelian (Karoubi (Mat_ C)) :=
  have := hasSemisimpleEnd_mat_of_equivalence e ht
  karoubiAbelianOfHasSemisimpleEnd (Mat_ C)

/-- For any preadditive category `C` additively equivalent to `SkeletalLinearRelationCat Fq k t`,
`Karoubi (Mat_ C)` is a finite-semisimple abelian category at non-critical parameters. -/
theorem isFiniteSemisimpleCategory_karoubiMat_of_equivalence
    {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {Fq : Type u} [Field Fq] [Finite Fq]
    {k : Type v} [Field k] [CharZero k] {t : k}
    (e : C ≌ SkeletalLinearRelationCat Fq k t) [e.functor.Additive]
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    let _ := karoubiMatAbelianOfEquivalence e ht
    IsFiniteSemisimpleCategory (Karoubi (Mat_ C)) := by
  have := hasSemisimpleEnd_mat_of_equivalence e ht
  exact isFiniteSemisimpleCategory_karoubi (Mat_ C)

end SkeletalLinearRelationCat

end KnopMegatheorem

end CategoryTheory

end PaperLib
