module

public import PaperLib.AlgebraicGeometry.Motives.SemisimpleKaroubi
public import PaperLib.CategoryTheory.RegularCategory.RelationEnvelope.GhostTrace
public import Mathlib.CategoryTheory.Preadditive.Mat

import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Ghost Algebra Isomorphism and Matrix-Envelope Semisimplicity

Building on `PaperLib.CategoryTheory.RegularCategory.RelationEnvelope.GhostTrace`, this module
proves that `ghostAlgHom W` is an isomorphism of $k$-algebras (`ghostAlgEquiv`) onto the finite
direct product of matrix algebras over opposite group algebras `k[GL_m(Fq)]ᵐᵒᵖ` whenever `k` is a
field and `∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n`, deduces `IsSemisimpleRing (End W)` in characteristic
zero via Maschke's theorem, and lifts semisimplicity to `Mat_ (SkeletalLinearRelationCat Fq k t)`
via Peirce corner rings of split retracts.

## Main definitions

- `PaperLib.CategoryTheory.RelationEnvelope.ghostAlgEquiv`:
  Knop's $k$-algebra isomorphism `End W ≃ₐ[k] GhostAlgebra Fq k W` at non-critical parameters.

## Main results

- `PaperLib.CategoryTheory.RelationEnvelope.isSemisimpleRing_end`,
  `PaperLib.CategoryTheory.RelationEnvelope.isSemisimpleRing_end_skeletal`:
  semisimplicity of single-object endomorphism rings in `LinearRelationCat` and
  `SkeletalLinearRelationCat` over characteristic-zero fields at non-critical parameters.
- `PaperLib.CategoryTheory.RelationEnvelope.hasSemisimpleEnd_mat_skeletal`:
  semisimplicity of all endomorphism rings in `Mat_ (SkeletalLinearRelationCat Fq k t)` at
  non-critical parameters in characteristic zero.

## References

- F. Knop, *Tensor envelopes of regular categories*, Adv. Math. **214** (2007), no. 2, 571–617,
  DOI `10.1016/j.aim.2007.03.001`.
-/

public section

open scoped BigOperators PaperLib.IsIdempotentElem PaperLib.CategoryTheory
open CategoryTheory

namespace PaperLib.CategoryTheory.RelationEnvelope

universe u v

/-- **Knop's Ghost Algebra Isomorphism**:
over a field `k`, whenever `∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n`, `ghostAlgHom W` is an isomorphism
of $k$-algebras `End W ≃ₐ[k] GhostAlgebra Fq k W`. -/
noncomputable def ghostAlgEquiv
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n)
    (W : LinearRelationCat Fq k t) :
    End W ≃ₐ[k] GhostAlgebra Fq k W := by
  classical
  have hinj : Function.Injective (ghostAlgHom W) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    refine relTrace_nondegenerate ht W z fun y ↦ ?_
    rw [relTrace_eq_ghostTrace, map_mul, hz, mul_zero, map_zero]
  have : Finite W := Module.finite_of_finite Fq
  have : Finite (Submodule Fq (W × W)) := finite_submodule Fq (W × W)
  let _ : Fintype (Submodule Fq (W × W)) := Fintype.ofFinite _
  let _ : ∀ m : ℕ, Fintype (GLm Fq m) := fun m ↦ by
    have : Finite (GLm Fq m) :=
      Finite.of_injective (fun g : GLm Fq m ↦ (g : (Fin m → Fq) → (Fin m → Fq)))
        DFunLike.coe_injective
    exact Fintype.ofFinite (GLm Fq m)
  let IdxG := Σ m : Fin (Module.finrank Fq W + 1),
    Subquotient Fq W m.1 × Subquotient Fq W m.1 × GLm Fq m.1
  have hcard : Fintype.card (Submodule Fq (W × W)) = Fintype.card IdxG := by
    rw [← Nat.card_eq_fintype_card, card_submodule_prod_self_eq, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_prod, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, sq, mul_assoc]
  let eIdx : Submodule Fq (W × W) ≃ IdxG := Fintype.equivOfCardEq hcard
  let eEnd : End W ≃ₗ[k] (Submodule Fq (W × W) → k) :=
    (End.linearEquiv (R := k) (X := W)).trans
      (Finsupp.linearEquivFunOnFinite k k (Submodule Fq (W × W)))
  let eElem : ∀ m : ℕ, (MonoidAlgebra k (GLm Fq m))ᵐᵒᵖ ≃ₗ[k] (GLm Fq m → k) := fun m ↦
    (MulOpposite.opLinearEquiv k).symm.trans
      ((MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := GLm Fq m)).trans
        (Finsupp.linearEquivFunOnFinite k k (GLm Fq m)))
  let eGhost : GhostAlgebra Fq k W ≃ₗ[k] (IdxG → k) :=
    { toFun := fun M p ↦ eElem p.1.1 (M p.1 p.2.1 p.2.2.1) p.2.2.2
      invFun := fun φ m => Matrix.of fun S T ↦ (eElem m.1).symm (fun g ↦ φ ⟨m, S, T, g⟩)
      left_inv := fun M ↦ by
        funext m
        ext S T
        simp only [Matrix.of_apply]
        exact (eElem m.1).symm_apply_apply (M m S T)
      right_inv := fun φ ↦ by
        funext ⟨m, S, T, g⟩
        exact congrFun ((eElem m.1).apply_symm_apply (fun g' ↦ φ ⟨m, S, T, g'⟩)) g
      map_add' := fun M₁ M₂ ↦ by
        funext ⟨m, S, T, g⟩
        exact congrFun (map_add (eElem m.1) (M₁ m S T) (M₂ m S T)) g
      map_smul' := fun c M ↦ by
        funext ⟨m, S, T, g⟩
        exact congrFun (map_smul (eElem m.1) c (M m S T)) g }
  let eCardFun : (Submodule Fq (W × W) → k) ≃ₗ[k] (IdxG → k) :=
    LinearEquiv.piCongrLeft k (fun _ ↦ k) eIdx
  let Tlin : (Submodule Fq (W × W) → k) →ₗ[k] (Submodule Fq (W × W) → k) :=
    eCardFun.symm.toLinearMap.comp
      (eGhost.toLinearMap.comp ((ghostAlgHom W).toLinearMap.comp eEnd.symm.toLinearMap))
  have hT_inj : Function.Injective Tlin :=
    eCardFun.symm.injective.comp (eGhost.injective.comp (hinj.comp eEnd.symm.injective))
  have hT_surj : Function.Surjective Tlin := LinearMap.injective_iff_surjective.mp hT_inj
  have hsurj : Function.Surjective (ghostAlgHom W) := by
    intro y
    obtain ⟨v, hv⟩ := hT_surj (eCardFun.symm (eGhost y))
    refine ⟨eEnd.symm v, ?_⟩
    apply eGhost.injective
    apply eCardFun.symm.injective
    exact hv
  exact AlgEquiv.ofBijective (ghostAlgHom W) ⟨hinj, hsurj⟩

@[simp]
theorem ghostAlgEquiv_apply
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n)
    (W : LinearRelationCat Fq k t) (f : End W) :
    ghostAlgEquiv Fq k ht W f = ghostAlgHom W f := by
  unfold ghostAlgEquiv
  rfl

/-- **Single-Object Semisimplicity of `End W`**:
over a characteristic-zero field `k`, whenever `∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n`, `End W` is a
semisimple ring for every `W : LinearRelationCat Fq k t`. -/
theorem isSemisimpleRing_end
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n)
    (W : LinearRelationCat Fq k t) :
    IsSemisimpleRing (End W) := by
  have hblock : ∀ m : Fin (Module.finrank Fq W + 1), IsSemisimpleRing (GhostBlock Fq k W m.1) := by
    intro m
    have hFin : Finite (GLm Fq m.1) :=
      Finite.of_injective (fun g : GLm Fq m.1 ↦ (g : (Fin m.1 → Fq) → (Fin m.1 → Fq)))
        DFunLike.coe_injective
    have hPos : 0 < Nat.card (GLm Fq m.1) := Nat.card_pos
    have hNeZero : NeZero (Nat.card (GLm Fq m.1) : k) :=
      ⟨Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hPos)⟩
    have hGrp : IsSemisimpleRing (MonoidAlgebra k (GLm Fq m.1)) := inferInstance
    obtain ⟨n, D, d, hD, _, ⟨eOp⟩⟩ :=
      PaperLib.IsSemisimpleRing.exists_mulOpposite_ringEquiv_pi_matrix_divisionRing
        (MonoidAlgebra k (GLm Fq m.1))
    let _ : ∀ i, DivisionRing (D i) := hD
    have hOp : IsSemisimpleRing (MonoidAlgebra k (GLm Fq m.1))ᵐᵒᵖ :=
      eOp.symm.isSemisimpleRing
    exact inferInstance
  have hGhost : IsSemisimpleRing (GhostAlgebra Fq k W) := inferInstance
  exact (ghostAlgEquiv Fq k ht W).toRingEquiv.symm.isSemisimpleRing

/-- Over a characteristic-zero field `k`, whenever `∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n`, `End X` is
a semisimple ring for every `X : SkeletalLinearRelationCat Fq k t`. -/
theorem isSemisimpleRing_end_skeletal
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n)
    (X : SkeletalLinearRelationCat Fq k t) :
    IsSemisimpleRing (End X) := by
  have := isSemisimpleRing_end Fq k ht X.toObj
  exact X.endToObjAlgEquiv.toRingEquiv.symm.isSemisimpleRing

/-- **Skeletal Matrix-Envelope Semisimplicity**:
over a characteristic-zero field `k`, whenever `∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n`, every object of
`Mat_ (SkeletalLinearRelationCat Fq k t)` has a semisimple endomorphism ring. -/
theorem hasSemisimpleEnd_mat_skeletal
    (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [Field k] [CharZero k] {t : k}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n) :
    PaperLib.CategoryTheory.HasSemisimpleEnd (Mat_ (SkeletalLinearRelationCat Fq k t)) where
  isSemisimpleRing_end M := by
    classical
    let N : ℕ := Finset.univ.sup (fun i : M.ι ↦ (M.X i).deg)
    let XN : SkeletalLinearRelationCat Fq k t := ⟨N⟩
    let MN : Mat_ (SkeletalLinearRelationCat Fq k t) := ⟨M.ι, fun _ ↦ XN⟩
    let extZero : ∀ i : M.ι, (Fin (M.X i).deg → Fq) →ₗ[Fq] (Fin N → Fq) := fun i ↦
      { toFun := fun v j ↦ if h : j.1 < (M.X i).deg then v ⟨j.1, h⟩ else 0
        map_add' := fun v₁ v₂ ↦ by
          funext j
          by_cases h : j.1 < (M.X i).deg <;> simp [h]
        map_smul' := fun c v ↦ by
          funext j
          by_cases h : j.1 < (M.X i).deg <;> simp [h] }
    have hext_inj : ∀ i : M.ι, Function.Injective (extZero i) := by
      intro i v₁ v₂ hv
      funext r
      have hi : (M.X i).deg ≤ N :=
        Finset.le_sup (f := fun j : M.ι ↦ (M.X j).deg) (Finset.mem_univ i)
      have hj := congrFun hv ⟨r.1, lt_of_lt_of_le r.2 hi⟩
      simpa [extZero, r.2] using hj
    let α : ∀ i : M.ι, M.X i ⟶ XN := fun i ↦
      Finsupp.single (extZero i).graph (1 : k)
    let β : ∀ i : M.ι, XN ⟶ M.X i := fun i ↦
      Finsupp.single (relTranspose (extZero i).graph) (1 : k)
    have hαβ : ∀ i : M.ι, α i ≫ β i = 𝟙 (M.X i) := by
      intro i
      rw [SkeletalLinearRelationCat.single_comp_single, PaperLib.Submodule.graph_relExcessDim,
        pow_zero, mul_one, mul_one, SkeletalLinearRelationCat.id_def]
      congr 1
      ext ⟨u, u'⟩
      simp only [Submodule.mem_relComp, mem_relTranspose, LinearMap.mem_graph_iff]
      exact ⟨fun ⟨_, h₁, h₂⟩ ↦ (hext_inj i (h₁.symm.trans h₂)).symm,
        fun h ↦ ⟨extZero i u, rfl, congrArg (extZero i) h.symm⟩⟩
    let A : M ⟶ MN := fun i j ↦
      if h : i = j then eqToHom (congrArg M.X h) ≫ α j else 0
    let B : MN ⟶ M := fun i j ↦
      if i = j then β j else 0
    have hAB : A ≫ B = 𝟙 M := by
      ext i m
      rw [Mat_.comp_apply, Finset.sum_eq_single i]
      · by_cases him : i = m
        · subst him
          simp [A, B, hαβ, Mat_.id_apply_self]
        · simp [A, B, him, Mat_.id_apply_of_ne M i m him]
      · intro j _ hji
        simp [A, Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    let e : End MN := End.of (B ≫ A)
    have he : IsIdempotentElem e := End.ext <| by
      change (B ≫ A) ≫ (B ≫ A) = B ≫ A
      rw [Category.assoc, ← Category.assoc A B A, hAB, Category.id_comp]
    let endMNToMat : End MN ≃+* Matrix M.ι M.ι (End XN) :=
      { toFun := fun f ↦ Matrix.of fun r c ↦ End.of (f.asHom c r)
        invFun := fun F ↦ End.of (fun r c ↦ (F c r).asHom)
        left_inv := fun _ ↦ rfl
        right_inv := fun F ↦ by ext r c; rfl
        map_mul' := fun f g ↦ by
          ext r c
          simp only [Matrix.of_apply, Matrix.mul_apply]
          let evAsHom : End XN →+ (XN ⟶ XN) :=
            { toFun := End.asHom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
          change (g.asHom ≫ f.asHom) c r =
            evAsHom (∑ j, End.of (f.asHom j r) * End.of (g.asHom c j))
          rw [Mat_.comp_apply, map_sum evAsHom]
          rfl
        map_add' := fun _ _ ↦ by
          ext r c
          rfl }
    have : IsSemisimpleRing (End XN) := isSemisimpleRing_end_skeletal Fq k ht XN
    have : IsSemisimpleRing (Matrix M.ι M.ι (End XN)) := inferInstance
    have : IsSemisimpleRing (End MN) := endMNToMat.symm.isSemisimpleRing
    exact (he.endRingEquivCorner A B hAB rfl).symm.isSemisimpleRing

end PaperLib.CategoryTheory.RelationEnvelope
