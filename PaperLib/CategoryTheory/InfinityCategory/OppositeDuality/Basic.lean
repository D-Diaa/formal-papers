module

public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Op

import TauCeti.AlgebraicTopology.SimplicialSet.Horn

/-!
# Opposite Duality of Horns, Fibrations, Equivalences, and Cores

Mathlib's covariant involution `SSet.opFunctor : SSet ⥤ SSet` reverses the vertex order of every
simplex and identifies the opposite of each standard simplex with itself via
`SSet.stdSimplex.opIso`. Restricting standard-simplex reversal along `SSet.op_horn` identifies the
opposite of the horn `Λ[n, i]` with the reversed horn `Λ[n, i.rev]` (`SSet.horn.opIso`), and in
particular identifies the opposite of the final outer horn `Λ[n, Fin.last n]` with the initial
outer horn `Λ[n, 0]` (`SSet.horn.opIsoLast`).

Transporting lifting properties along this horn reversal yields full opposite duality for
simplicial fibrations, anodyne extensions, equivalences, and cores:

1. **Horn reversal**: `SSet.horn.opIso` and `SSet.horn.opIsoLast` commute with the horn inclusions
   into `Δ[n]`, reverse horn edges (`SSet.horn.opIso_hom_app_edge`,
   `SSet.horn.opIso_inv_app_edge`), and identify horn extensions into `X` with reversed horn
   extensions into `X.op` (`SSet.horn.exists_extension_iff_op`).
2. **Opposite duality for fibrations, equivalences, and cores**: `opFunctor` preserves inner
   fibrations, inner anodyne extensions, quasicategories, and Kan complexes, exchanges left and
   right fibrations as well as left and right anodyne extensions, exchanges inverse structures on
   edges (`SSet.Edge.InvStruct.opEquiv`, swapping `homInvId` and `invHomId`), preserves
   equivalences (`SSet.Edge.isEquivalence_opEquiv_iff`), and commutes with taking the core
   subcomplex (`SSet.Subcomplex.op_core`).

## Main declarations

- `SSet.horn.opIso`, `SSet.horn.opIsoLast`, `SSet.horn.exists_extension_iff_op`,
  `SSet.horn.exists_extension_last_iff_op`: horn-reversal isomorphisms `(Λ[n, i])ᵒᵖ ≅ Λ[n, i.rev]`
  and `(Λ[n, Fin.last n])ᵒᵖ ≅ Λ[n, 0]` compatible with horn inclusions and edge reversal.
- `SSet.hasLiftingProperty_horn_ι_op_iff`, `SSet.opFunctor.rlp_monomorphisms_map_iff`,
  `SSet.innerFibration_op_iff`, `SSet.quasicategory_op_iff`, `SSet.kanComplex_op_iff`,
  `SSet.leftFibration_op_iff`, `SSet.rightFibration_op_iff`, `SSet.innerAnodyneExtensions_op_iff`,
  `SSet.leftAnodyneExtensions_op_iff`, `SSet.rightAnodyneExtensions_op_iff`: opposite duality for
  horn lifting, trivial fibrations, fibrations, quasicategories, Kan complexes, and anodyne
  extensions.
- `SSet.Edge.InvStruct.opEquiv`, `SSet.Edge.isEquivalence_opEquiv_iff`,
  `SSet.Edge.isEquivalence_mk'_opObjEquiv_symm_iff`, `SSet.Subcomplex.op_core`: opposite duality
  for edge inverse structures, equivalences, and cores.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

/-! ### Reversal of horns -/

namespace horn

/-- Restriction of standard-simplex reversal to the simplices of a horn `Λ[n, i]`. -/
private def opObjEquiv' (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ) :
    (opFunctor.obj (Λ[n, i] : SSet.{u})).obj d ≃ (Λ[n, i.rev] : SSet.{u}).obj d :=
  opObjEquiv.trans (Equiv.subtypeEquiv
    (opObjEquiv.symm.trans ((stdSimplex.opIso ⦋n⦌).app d).toEquiv) (fun x ↦ by
      have h := Set.ext_iff.mp (congrArg (fun A ↦ A.obj d) (op_horn.{u} i))
        ((stdSimplex.opIso ⦋n⦌).hom.app d (opObjEquiv.symm x))
      simpa only [Subcomplex.preimage_obj, Set.mem_preimage, Subcomplex.mem_op_obj_iff,
        Iso.hom_inv_id_app_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
        Iso.toEquiv_fun, Iso.app_hom] using h))

/-- Reversing the order of the vertices identifies the opposite of the horn `Λ[n, i]` with the
reversed horn `Λ[n, i.rev]`, restricting `SSet.stdSimplex.opIso ⦋n⦌`. -/
def opIso (n : ℕ) (i : Fin (n + 1)) :
    opFunctor.obj (Λ[n, i] : SSet.{u}) ≅ (Λ[n, i.rev] : SSet.{u}) :=
  NatIso.ofComponents (fun d ↦ (opObjEquiv' n i d).toIso) (by
    intro d e f
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply (stdSimplex.opIso ⦋n⦌).hom f
      (opObjEquiv.symm (opObjEquiv x).1))

/-- Horn reversal is the restriction of standard-simplex reversal along the horn inclusions. -/
@[reassoc (attr := simp)]
lemma opIso_hom_ι (n : ℕ) (i : Fin (n + 1)) :
    (opIso.{u} n i).hom ≫ Λ[n, i.rev].ι =
      opFunctor.map Λ[n, i].ι ≫ (stdSimplex.opIso ⦋n⦌).hom :=
  (rfl)

/-- The inverse of horn reversal is the restriction of inverse standard-simplex reversal. -/
@[reassoc (attr := simp)]
lemma opIso_inv_opFunctor_map_ι (n : ℕ) (i : Fin (n + 1)) :
    (opIso.{u} n i).inv ≫ opFunctor.map Λ[n, i].ι =
      Λ[n, i.rev].ι ≫ (stdSimplex.opIso ⦋n⦌).inv :=
  (rfl)

@[simp]
lemma opIso_hom_app_coe (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (opFunctor.obj (Λ[n, i] : SSet.{u})).obj d) :
    (dsimp% only [Subfunctor.toFunctor_obj] ((opIso.{u} n i).hom.app d x).1) =
      (stdSimplex.opIso ⦋n⦌).hom.app d (opObjEquiv.symm (opObjEquiv x).1) :=
  (rfl)

@[simp]
lemma opIso_inv_app_coe (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (Λ[n, i.rev] : SSet.{u}).obj d) :
    (dsimp% only [Subfunctor.toFunctor_obj] (opObjEquiv ((opIso.{u} n i).inv.app d x)).1) =
      opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app d x.1) :=
  (rfl)

/-- Horn reversal sends the edge `a → b` of `Λ[n, i]` to the reversed edge `b.rev → a.rev` of
`Λ[n, i.rev]`. -/
@[simp]
lemma opIso_hom_app_edge (n : ℕ) (i a b : Fin (n + 1)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n) (H' : Finset.card {i.rev, b.rev, a.rev} ≤ n) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (opIso.{u} n i).hom.app (op ⦋1⦌) (opObjEquiv.symm (edge n i a b hab H))) =
      edge n i.rev b.rev a.rev (Fin.rev_le_rev.2 hab) H' := by
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [opIso, opObjEquiv', stdSimplex.opObjEquiv_apply]

/-- The inverse of horn reversal sends the edge `a → b` of `Λ[n, i.rev]` to the reversed edge
`b.rev → a.rev` of `Λ[n, i]`. -/
@[simp]
lemma opIso_inv_app_edge (n : ℕ) (i a b : Fin (n + 1)) (hab : a ≤ b)
    (H : Finset.card {i.rev, a, b} ≤ n) (H' : Finset.card {i, b.rev, a.rev} ≤ n) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (opIso.{u} n i).inv.app (op ⦋1⦌) (edge n i.rev a b hab H)) =
      opObjEquiv.symm (edge n i b.rev a.rev (Fin.rev_le_rev.2 hab) H') := by
  apply opObjEquiv.injective
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [opIso, opObjEquiv', stdSimplex.opObjEquiv_opObjEquiv_symm_apply]

/-- A horn `Λ[n, i] ⟶ X` extends to `Δ[n] ⟶ X` if and only if its opposite horn `Λ[n, i.rev] ⟶ X.op`
extends to `Δ[n] ⟶ X.op`. -/
lemma exists_extension_iff_op {X : SSet.{u}} {n : ℕ} {i : Fin (n + 1)}
    (σ₀ : (Λ[n, i] : SSet) ⟶ X) :
    (∃ σ : Δ[n] ⟶ X, σ₀ = Λ[n, i].ι ≫ σ) ↔
      ∃ τ : Δ[n] ⟶ X.op, (opIso n i).inv ≫ opFunctor.map σ₀ = Λ[n, i.rev].ι ≫ τ := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨(stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map σ, by
      simp [opFunctor.map_comp, ← Category.assoc]⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨opFunctor.preimage ((stdSimplex.opIso ⦋n⦌).hom ≫ τ), ?_⟩
    apply opFunctor.map_injective
    rw [opFunctor.map_comp, Functor.map_preimage, ← Category.assoc,
      ← opIso_hom_ι, Category.assoc, ← hτ]
    simp

/-- Restriction of standard-simplex reversal from the final outer horn `Λ[n, Fin.last n]` to the
initial outer horn `Λ[n, 0]`, avoiding `Fin.rev_last` transport in target types. -/
private def opLastObjEquiv' (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    (opFunctor.obj (Λ[n, Fin.last n] : SSet.{u})).obj d ≃ (Λ[n, 0] : SSet.{u}).obj d :=
  opObjEquiv.trans (Equiv.subtypeEquiv
    (opObjEquiv.symm.trans ((stdSimplex.opIso ⦋n⦌).app d).toEquiv) (fun x ↦ by
      have hop : Λ[n, Fin.last n].op.preimage (stdSimplex.opIso.{u} ⦋n⦌).inv = Λ[n, 0] := by
        rw [op_horn, Fin.rev_last]
      have h := Set.ext_iff.mp (congrArg (fun A ↦ A.obj d) hop)
        ((stdSimplex.opIso ⦋n⦌).hom.app d (opObjEquiv.symm x))
      simpa only [Subcomplex.preimage_obj, Set.mem_preimage, Subcomplex.mem_op_obj_iff,
        Iso.hom_inv_id_app_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
        Iso.toEquiv_fun, Iso.app_hom] using h))

/-- Reversing the order of the vertices identifies the opposite of the final outer horn
`Λ[n, Fin.last n]` with the initial outer horn `Λ[n, 0]`. -/
def opIsoLast (n : ℕ) :
    opFunctor.obj (Λ[n, Fin.last n] : SSet.{u}) ≅ (Λ[n, 0] : SSet.{u}) :=
  NatIso.ofComponents (fun d ↦ (opLastObjEquiv' n d).toIso) (by
    intro d e f
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply (stdSimplex.opIso ⦋n⦌).hom f
      (opObjEquiv.symm (opObjEquiv x).1))

/-- Final-horn reversal commutes with the horn inclusions into `Δ[n]`. -/
@[reassoc (attr := simp)]
lemma opIsoLast_hom_ι (n : ℕ) :
    (opIsoLast.{u} n).hom ≫ Λ[n, 0].ι =
      opFunctor.map Λ[n, Fin.last n].ι ≫ (stdSimplex.opIso ⦋n⦌).hom :=
  (rfl)

/-- The inverse of final-horn reversal commutes with the horn inclusions into `Δ[n]`. -/
@[reassoc (attr := simp)]
lemma opIsoLast_inv_opFunctor_map_ι (n : ℕ) :
    (opIsoLast.{u} n).inv ≫ opFunctor.map Λ[n, Fin.last n].ι =
      Λ[n, 0].ι ≫ (stdSimplex.opIso ⦋n⦌).inv :=
  (rfl)

@[simp]
lemma opIsoLast_hom_app_coe (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (x : (opFunctor.obj (Λ[n, Fin.last n] : SSet.{u})).obj d) :
    (dsimp% only [Subfunctor.toFunctor_obj] ((opIsoLast.{u} n).hom.app d x).1) =
      (stdSimplex.opIso ⦋n⦌).hom.app d (opObjEquiv.symm (opObjEquiv x).1) :=
  (rfl)

@[simp]
lemma opIsoLast_inv_app_coe (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (x : (Λ[n, 0] : SSet.{u}).obj d) :
    (dsimp% only [Subfunctor.toFunctor_obj] (opObjEquiv ((opIsoLast.{u} n).inv.app d x)).1) =
      opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app d x.1) :=
  (rfl)

/-- Final-horn reversal sends the edge `a → b` of `Λ[n, Fin.last n]` to the reversed edge
`b.rev → a.rev` of `Λ[n, 0]`. -/
@[simp]
lemma opIsoLast_hom_app_edge (n : ℕ) (a b : Fin (n + 1)) (hab : a ≤ b)
    (H : Finset.card {Fin.last n, a, b} ≤ n)
    (H' : Finset.card {(0 : Fin (n + 1)), b.rev, a.rev} ≤ n) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (opIsoLast.{u} n).hom.app (op ⦋1⦌) (opObjEquiv.symm (edge n (Fin.last n) a b hab H))) =
      edge n 0 b.rev a.rev (Fin.rev_le_rev.2 hab) H' := by
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [opIsoLast, opLastObjEquiv', stdSimplex.opObjEquiv_apply]

/-- The inverse of final-horn reversal sends the edge `a → b` of `Λ[n, 0]` to the reversed edge
`b.rev → a.rev` of `Λ[n, Fin.last n]`. -/
@[simp]
lemma opIsoLast_inv_app_edge (n : ℕ) (a b : Fin (n + 1)) (hab : a ≤ b)
    (H : Finset.card {(0 : Fin (n + 1)), a, b} ≤ n)
    (H' : Finset.card {Fin.last n, b.rev, a.rev} ≤ n) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (opIsoLast.{u} n).inv.app (op ⦋1⦌) (edge n 0 a b hab H)) =
      opObjEquiv.symm (edge n (Fin.last n) b.rev a.rev (Fin.rev_le_rev.2 hab) H') := by
  apply opObjEquiv.injective
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [opIsoLast, opLastObjEquiv', stdSimplex.opObjEquiv_opObjEquiv_symm_apply]

/-- A final outer horn `Λ[n, Fin.last n] ⟶ X` extends to `Δ[n] ⟶ X` if and only if the induced
initial outer horn `Λ[n, 0] ⟶ X.op` extends to `Δ[n] ⟶ X.op`. -/
lemma exists_extension_last_iff_op {X : SSet.{u}} {n : ℕ}
    (σ₀ : (Λ[n, Fin.last n] : SSet) ⟶ X) :
    (∃ σ : Δ[n] ⟶ X, σ₀ = Λ[n, Fin.last n].ι ≫ σ) ↔
      ∃ τ : Δ[n] ⟶ X.op, (opIsoLast n).inv ≫ opFunctor.map σ₀ = Λ[n, 0].ι ≫ τ := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨(stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map σ, by
      simp [opFunctor.map_comp, ← Category.assoc]⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨opFunctor.preimage ((stdSimplex.opIso ⦋n⦌).hom ≫ τ), ?_⟩
    apply opFunctor.map_injective
    rw [opFunctor.map_comp, Functor.map_preimage, ← Category.assoc,
      ← opIsoLast_hom_ι, Category.assoc, ← hτ]
    simp

end horn

/-! ### Opposite duality of fibrations, equivalences, and cores -/

section Fibrations

variable {X Y : SSet.{u}}

/-- The opposite of a morphism `q : X ⟶ Y` has the right lifting property with respect to the horn
inclusion `Λ[n, i] ⟶ Δ[n]` if and only if `q` has the right lifting property with respect to the
reversed horn inclusion `Λ[n, i.rev] ⟶ Δ[n]`. -/
theorem hasLiftingProperty_horn_ι_op_iff (q : X ⟶ Y) {n : ℕ} (i : Fin (n + 1)) :
    HasLiftingProperty Λ[n, i].ι (opFunctor.map q) ↔
      HasLiftingProperty Λ[n, i.rev].ι q :=
  (opEquivalence.toAdjunction.hasLiftingProperty_iff Λ[n, i].ι q).symm.trans
    (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (horn.opIso n i) (stdSimplex.opIso ⦋n⦌) (horn.opIso_hom_ι n i)) q)

/-- Taking opposites preserves and reflects trivial fibrations, i.e. morphisms having the right
lifting property with respect to all monomorphisms of simplicial sets. -/
theorem opFunctor.rlp_monomorphisms_map_iff (g : X ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (opFunctor.map g) ↔ (monomorphisms SSet.{u}).rlp g := by
  have h1 : (monomorphisms SSet.{u}).rlp (opFunctor.map g) ↔
      modelCategoryQuillen.I.rlp (opFunctor.map g) := by
    rw [rlp_monomorphisms]
  have h2 : (monomorphisms SSet.{u}).rlp g ↔ modelCategoryQuillen.I.rlp g := by
    rw [rlp_monomorphisms]
  rw [h1, h2]
  have hop (A B : SSet.{u}) (q : A ⟶ B) (n : ℕ) :
      HasLiftingProperty ∂Δ[n].ι (opFunctor.map q) ↔ HasLiftingProperty ∂Δ[n].ι q :=
    (opEquivalence.toAdjunction.hasLiftingProperty_iff ∂Δ[n].ι q).symm.trans
      (HasLiftingProperty.iff_of_arrow_iso_left
        (Arrow.isoMk (boundary.opIso n) (stdSimplex.opIso ⦋n⦌) (boundary.opIso_hom_ι n)) q)
  exact ⟨fun hg _ _ _ ⟨n⟩ ↦ (hop X Y g n).1 (hg _ ⟨n⟩),
    fun hg _ _ _ ⟨n⟩ ↦ (hop X Y g n).2 (hg _ ⟨n⟩)⟩

/-- Taking opposites preserves and reflects inner fibrations. -/
theorem innerFibration_op_iff (q : X ⟶ Y) :
    InnerFibration (opFunctor.map q) ↔ InnerFibration q := by
  simp only [innerFibration_iff, mem_innerFibrations_iff, hasLiftingProperty_horn_ι_op_iff]
  refine ⟨fun h n i h0 hn ↦ ?_, fun h n i h0 hn ↦ ?_⟩
  · have := h n i.rev (by rw [← Fin.rev_last, Fin.rev_lt_rev]; exact hn)
      (by rw [← Fin.rev_zero, Fin.rev_lt_rev]; exact h0)
    rwa [Fin.rev_rev] at this
  · exact h n i.rev (by rw [← Fin.rev_last, Fin.rev_lt_rev]; exact hn)
      (by rw [← Fin.rev_zero, Fin.rev_lt_rev]; exact h0)

/-- The opposite of an inner fibration is an inner fibration. -/
instance instInnerFibrationOpFunctorMap (q : X ⟶ Y) [InnerFibration q] :
    InnerFibration (opFunctor.map q) :=
  (innerFibration_op_iff q).2 ‹_›

/-- The opposite of a simplicial set is a quasicategory if and only if the simplicial set itself is
a quasicategory. -/
theorem quasicategory_op_iff (X : SSet.{u}) :
    Quasicategory X.op ↔ Quasicategory X := by
  rw [quasicategory_iff_of_isTerminal (opFunctor.map (terminal.from X))
      (Limits.IsTerminal.isTerminalObj opFunctor.{u} _ terminalIsTerminal),
    innerFibration_op_iff, ← quasicategory_iff_innerFibration]

/-- The opposite of a quasicategory is a quasicategory. -/
instance instQuasicategoryOp (X : SSet.{u}) [Quasicategory X] : Quasicategory X.op :=
  (quasicategory_op_iff X).2 ‹_›

/-- The opposite of a simplicial set is a Kan complex if and only if the simplicial set itself is a
Kan complex. -/
theorem kanComplex_op_iff (X : SSet.{u}) :
    KanComplex X.op ↔ KanComplex X := by
  refine ⟨fun _ ↦ KanComplex.iff.2 fun {n i} f hf ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨σ, hσ⟩ := (horn.exists_extension_iff_op hf.desc).2
    (KanComplex.hornFilling ((horn.opIso _ i).inv ≫ opFunctor.map hf.desc))
  exact ⟨σ, fun j hj ↦ by rw [← horn.ι_ι i j hj, Category.assoc, ← hσ, hf.ι_desc]⟩

/-- The opposite of a morphism is a left fibration if and only if the morphism is a right
fibration. -/
theorem leftFibration_op_iff (q : X ⟶ Y) :
    LeftFibration (opFunctor.map q) ↔ RightFibration q := by
  simp only [leftFibration_iff_hasLiftingProperty, rightFibration_iff_hasLiftingProperty,
    hasLiftingProperty_horn_ι_op_iff]
  refine ⟨fun h n i h0 ↦ ?_, fun h n i hn ↦ ?_⟩
  · have := h i.rev (by rw [← Fin.rev_zero, Fin.rev_lt_rev]; exact h0)
    rwa [Fin.rev_rev] at this
  · exact h i.rev (by rw [← Fin.rev_last, Fin.rev_lt_rev]; exact hn)

/-- The opposite of a morphism is a right fibration if and only if the morphism is a left
fibration. -/
theorem rightFibration_op_iff (q : X ⟶ Y) :
    RightFibration (opFunctor.map q) ↔ LeftFibration q := by
  simp only [leftFibration_iff_hasLiftingProperty, rightFibration_iff_hasLiftingProperty,
    hasLiftingProperty_horn_ι_op_iff]
  refine ⟨fun h n i hn ↦ ?_, fun h n i h0 ↦ ?_⟩
  · have := h i.rev (by rw [← Fin.rev_last, Fin.rev_lt_rev]; exact hn)
    rwa [Fin.rev_rev] at this
  · exact h i.rev (by rw [← Fin.rev_zero, Fin.rev_lt_rev]; exact h0)

/-- The opposite of a right fibration is a left fibration. -/
instance instLeftFibrationOpFunctorMap (q : X ⟶ Y) [RightFibration q] :
    LeftFibration (opFunctor.map q) :=
  (leftFibration_op_iff q).2 ‹_›

/-- The opposite of a left fibration is a right fibration. -/
instance instRightFibrationOpFunctorMap (q : X ⟶ Y) [LeftFibration q] :
    RightFibration (opFunctor.map q) :=
  (rightFibration_op_iff q).2 ‹_›

private lemma llp_op_iff_of_iff {W₁ W₂ : MorphismProperty SSet.{u}}
    (hW : ∀ {A B : SSet.{u}} (p : A ⟶ B), W₁ (opFunctor.map p) ↔ W₂ p)
    (hW' : ∀ {A B : SSet.{u}} (p : A ⟶ B), W₂ (opFunctor.map p) ↔ W₁ p) (f : X ⟶ Y) :
    W₁.llp (opFunctor.map f) ↔ W₂.llp f := by
  refine ⟨fun hf A B p hp ↦ ?_, fun hf A B p hp ↦ ?_⟩
  · have hlift : HasLiftingProperty f (opFunctor.map (opFunctor.map p)) :=
      (opEquivalence.toAdjunction.hasLiftingProperty_iff f (opFunctor.map p)).1
        (hf _ ((hW p).2 hp))
    exact (HasLiftingProperty.iff_of_arrow_iso_right f
      (Arrow.isoMk (opFunctorCompOpFunctorIso.app A) (opFunctorCompOpFunctorIso.app B)
        (opFunctorCompOpFunctorIso.hom.naturality p).symm)).1 hlift
  · exact (opEquivalence.toAdjunction.hasLiftingProperty_iff f p).2 (hf _ ((hW' p).2 hp))

/-- Taking opposites preserves and reflects inner anodyne extensions. -/
theorem innerAnodyneExtensions_op_iff (f : X ⟶ Y) :
    innerAnodyneExtensions (opFunctor.map f) ↔ innerAnodyneExtensions f := by
  have h (A B : SSet.{u}) (p : A ⟶ B) : innerFibrations (opFunctor.map p) ↔ innerFibrations p := by
    rw [← innerFibration_iff, ← innerFibration_iff, innerFibration_op_iff]
  exact llp_op_iff_of_iff (fun p ↦ h _ _ p) (fun p ↦ h _ _ p) f

/-- The opposite of a morphism is a left anodyne extension if and only if the morphism is a right
anodyne extension. -/
theorem leftAnodyneExtensions_op_iff (f : X ⟶ Y) :
    leftAnodyneExtensions (opFunctor.map f) ↔ rightAnodyneExtensions f := by
  rw [leftAnodyneExtensions_eq_llp, rightAnodyneExtensions_eq_llp]
  exact llp_op_iff_of_iff
    (fun p ↦ by rw [← leftFibration_iff, ← rightFibration_iff, leftFibration_op_iff])
    (fun p ↦ by rw [← rightFibration_iff, ← leftFibration_iff, rightFibration_op_iff]) f

/-- The opposite of a morphism is a right anodyne extension if and only if the morphism is a left
anodyne extension. -/
theorem rightAnodyneExtensions_op_iff (f : X ⟶ Y) :
    rightAnodyneExtensions (opFunctor.map f) ↔ leftAnodyneExtensions f := by
  rw [leftAnodyneExtensions_eq_llp, rightAnodyneExtensions_eq_llp]
  exact llp_op_iff_of_iff
    (fun p ↦ by rw [← rightFibration_iff, ← leftFibration_iff, rightFibration_op_iff])
    (fun p ↦ by rw [← leftFibration_iff, ← rightFibration_iff, leftFibration_op_iff]) f

end Fibrations

namespace Edge

variable {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌}

namespace InvStruct

private lemma ofEq_simplex_eq {Z : SSet.{u}} {a₀ a₁ a₂ b₀ b₁ b₂ : Z _⦋0⦌}
    {e₀₁ : Z.Edge a₀ a₁} {f₀₁ : Z.Edge b₀ b₁}
    {e₁₂ : Z.Edge a₁ a₂} {f₁₂ : Z.Edge b₁ b₂}
    {e₀₂ : Z.Edge a₀ a₂} {f₀₂ : Z.Edge b₀ b₂}
    (c : CompStruct e₀₁ e₁₂ e₀₂)
    (h₀₁ : e₀₁.edge = f₀₁.edge) (h₁₂ : e₁₂.edge = f₁₂.edge) (h₀₂ : e₀₂.edge = f₀₂.edge) :
    (c.ofEq h₀₁ h₁₂ h₀₂).simplex = c.simplex :=
  (rfl)

private lemma ext_of_simplex {Z : SSet.{u}} {a₀ a₁ : Z _⦋0⦌} {e : Z.Edge a₀ a₁}
    {I₁ I₂ : e.InvStruct}
    (hinv : I₁.inv = I₂.inv) (h₁ : I₁.homInvId.simplex = I₂.homInvId.simplex)
    (h₂ : I₁.invHomId.simplex = I₂.invHomId.simplex) : I₁ = I₂ := by
  obtain ⟨inv₁, hom₁, invHom₁⟩ := I₁
  obtain ⟨inv₂, hom₂, invHom₂⟩ := I₂
  obtain rfl : inv₁ = inv₂ := hinv
  obtain rfl : hom₁ = hom₂ := CompStruct.ext h₁
  obtain rfl : invHom₁ = invHom₂ := CompStruct.ext h₂
  rfl

/-- An inverse structure on an edge `e : x₀ ⟶ x₁` of `X` corresponds to an inverse structure on the
reversed edge `Edge.opEquiv e` of `X.op`, exchanging the `2`-simplices `homInvId` and `invHomId`
through `SSet.Edge.CompStruct.opEquiv`. -/
def opEquiv {e : X.Edge x₀ x₁} : e.InvStruct ≃ (Edge.opEquiv e).InvStruct where
  toFun I :=
    { inv := Edge.opEquiv I.inv
      homInvId := (CompStruct.opEquiv I.invHomId).ofEq rfl rfl
        (congrArg Edge.edge (Edge.opEquiv_id x₁))
      invHomId := (CompStruct.opEquiv I.homInvId).ofEq rfl rfl
        (congrArg Edge.edge (Edge.opEquiv_id x₀)) }
  invFun J :=
    { inv := Edge.opEquiv.symm J.inv
      homInvId := CompStruct.opEquiv.symm
        (J.invHomId.ofEq (congrArg Edge.edge (Edge.opEquiv.apply_symm_apply J.inv)).symm rfl
          (congrArg Edge.edge (Edge.opEquiv_id x₀)).symm)
      invHomId := CompStruct.opEquiv.symm
        (J.homInvId.ofEq rfl (congrArg Edge.edge (Edge.opEquiv.apply_symm_apply J.inv)).symm
          (congrArg Edge.edge (Edge.opEquiv_id x₁)).symm) }
  left_inv _ := ext_of_simplex (by simp)
    (by simp [ofEq_simplex_eq]) (by simp [ofEq_simplex_eq])
  right_inv _ := ext_of_simplex (by simp)
    (by simp [ofEq_simplex_eq]) (by simp [ofEq_simplex_eq])

@[simp]
lemma opEquiv_inv {e : X.Edge x₀ x₁} (I : e.InvStruct) :
    (opEquiv I).inv = Edge.opEquiv I.inv :=
  (rfl)

@[simp]
lemma opEquiv_homInvId_simplex {e : X.Edge x₀ x₁} (I : e.InvStruct) :
    (opEquiv I).homInvId.simplex = X.opObjEquiv.symm I.invHomId.simplex := by
  simp [opEquiv, ofEq_simplex_eq]

@[simp]
lemma opEquiv_invHomId_simplex {e : X.Edge x₀ x₁} (I : e.InvStruct) :
    (opEquiv I).invHomId.simplex = X.opObjEquiv.symm I.homInvId.simplex := by
  simp [opEquiv, ofEq_simplex_eq]

@[simp]
lemma opEquiv_symm_inv {e : X.Edge x₀ x₁} (J : (Edge.opEquiv e).InvStruct) :
    (opEquiv.symm J).inv = Edge.opEquiv.symm J.inv :=
  (rfl)

@[simp]
lemma opEquiv_symm_homInvId_simplex {e : X.Edge x₀ x₁} (J : (Edge.opEquiv e).InvStruct) :
    (opEquiv.symm J).homInvId.simplex = X.opObjEquiv J.invHomId.simplex := by
  simp [opEquiv, ofEq_simplex_eq]

@[simp]
lemma opEquiv_symm_invHomId_simplex {e : X.Edge x₀ x₁} (J : (Edge.opEquiv e).InvStruct) :
    (opEquiv.symm J).invHomId.simplex = X.opObjEquiv J.homInvId.simplex := by
  simp [opEquiv, ofEq_simplex_eq]

end InvStruct

/-- An edge of `X.op` is an equivalence if and only if the corresponding edge of `X` is an
equivalence. -/
@[simp]
lemma isEquivalence_opEquiv_iff (e : X.Edge x₀ x₁) :
    (Edge.opEquiv e).IsEquivalence ↔ e.IsEquivalence :=
  ⟨fun h ↦ (InvStruct.opEquiv.symm h.invStruct).isEquivalence,
    fun h ↦ (InvStruct.opEquiv h.invStruct).isEquivalence⟩

@[simp]
lemma isEquivalence_mk'_opObjEquiv_symm_iff (s : X _⦋1⦌) :
    (Edge.mk' (X.opObjEquiv.symm s)).IsEquivalence ↔ (Edge.mk' s).IsEquivalence :=
  (isEquivalence_iff_of_edge_eq (e := Edge.mk' (X.opObjEquiv.symm s))
    (e' := Edge.opEquiv (Edge.mk' s)) (by simp)).trans (isEquivalence_opEquiv_iff _)

end Edge

/-- The opposite of the core of a simplicial set `X` is the core of `X.op`. -/
@[simp]
lemma Subcomplex.op_core (X : SSet.{u}) : X.core.op = X.op.core := by
  ext n s
  rw [Subcomplex.mem_op_obj_iff, mem_core_iff, mem_core_iff]
  refine ⟨fun h g ↦ ?_, fun h f ↦ ?_⟩
  · rw [op_map, Edge.isEquivalence_mk'_opObjEquiv_symm_iff]
    exact h (SimplexCategory.rev.map g)
  · have hf : SimplexCategory.rev.map (SimplexCategory.rev.map f) = f := by
      ext i
      simp
    have := h (SimplexCategory.rev.map f)
    rwa [op_map, Quiver.Hom.unop_op, Edge.isEquivalence_mk'_opObjEquiv_symm_iff, hf] at this

end SSet
