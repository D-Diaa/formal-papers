module

public import PaperLib.AlgebraicTopology.SimplicialObject.Decalage
public import PaperLib.AlgebraicTopology.SimplicialObject.PiZero
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# Simplicial Homotopy Equivalences, Orientation Reversal, and Invariants

This module develops combinatorial simplicial homotopy equivalences of simplicial objects in an
arbitrary category `C`, their behavior under orientation reversal, and their categorical,
component-level, and homological invariants. Because `CategoryTheory.SimplicialObject.HomotopyEquiv`
is built from combinatorial `SimplicialObject.Homotopy` data in any ordinary category `C` without
enrichment hypotheses, it is distinct from the simplicially enriched
`CategoryTheory.SimplicialCategory.HomotopyEquiv` (which requires `[SimplicialCategory C]`):

1. **Equality homotopies and orientation reversal**: morphism equalities induce constant-style
   simplicial homotopies (`Homotopy.congr`, `Homotopy.ofEq`), while the covariant simplex-reversal
   involution `_root_.SimplicialObject.opFunctor` reverses vertex indices `i ↦ i.rev` and swaps the
   source and target of a simplicial homotopy (`Homotopy.op`, `Homotopy.ofOp`, `Homotopy.opEquiv`).
2. **Non-symmetry, coequalizer invariance, and constant-target rigidity**: on `Δ[0] ⟶ Δ[1]` in
   `SSet`, threshold maps define an explicit simplicial homotopy from vertex `0` (`δ 1`) to vertex
   `1` (`δ 0`) (`SSet.stdSimplexVertexHomotopy`), whereas no simplicial homotopy exists in the
   reverse direction (`SSet.isEmpty_stdSimplexVertexHomotopy_symm`). In any category `C`, a
   simplicial homotopy equalizes postcomposition with any morphism coequalizing `(Y.δ 1, Y.δ 0)`
   (`Homotopy.comp_eq_of_δ_comp_eq`), forces rigidity into constant simplicial objects
   (`Homotopy.eq_of_const`, `nonempty_homotopy_const_iff`), and identifies induced maps on
   `piZero C` (`Homotopy.piZero_map_eq`).
3. **Simplicial homotopy equivalences, extra degeneracies, and invariants**: bundled
   `HomotopyEquiv X Y` carries categorical combinators (`refl`, `symm`, `ofIso`, `transIso`,
   `isoTrans`, `whiskerRight`), receives canonical contractions from augmented extra degeneracies
   (`Augmented.ExtraDegeneracy.simplicialHomotopyEquiv`), induces connected-component isomorphisms
   (`HomotopyEquiv.piZeroIso`, `Augmented.ExtraDegeneracy.piZeroIso`), and induces chain-homotopy
   equivalences and homology isomorphisms on alternating face map complexes
   (`HomotopyEquiv.toChainHomotopyEquiv`, `HomotopyEquiv.homologyIso`).
4. **Décalage contractibility bridges and `SSet` separation witnesses**: Illusie's initial décalage
   contracts onto `(const C).obj (X _⦋0⦌)` (`decalageHomotopyEquiv`), yielding canonical
   connected-component isomorphisms `(piZero C).obj ((decalage C).obj X) ≅ X _⦋0⦌`
   (`decalagePiZeroIso`) and `(piZero C).obj ((finalDecalage C).obj X) ≅ X _⦋0⦌`
   (`finalDecalagePiZeroIso`). In `SSet`, every standard simplex `Δ[n]` is simplicially homotopy
   equivalent to `Δ[0]` (`SSet.stdSimplexHomotopyEquivZero`) while `Δ[1]` is not isomorphic to
   `Δ[0]` (`SSet.isEmpty_stdSimplex_one_iso_zero`), and `(const (Type 0)).obj Bool` is not
   simplicially homotopy equivalent to `(const (Type 0)).obj PUnit`
   (`SSet.isEmpty_const_bool_homotopyEquiv_const_punit`).

## Main declarations

* `CategoryTheory.SimplicialObject.Homotopy.congr`,
  `CategoryTheory.SimplicialObject.Homotopy.ofEq`,
  `CategoryTheory.SimplicialObject.Homotopy.op`,
  `CategoryTheory.SimplicialObject.Homotopy.ofOp`,
  `CategoryTheory.SimplicialObject.Homotopy.opEquiv`
* `CategoryTheory.SimplicialObject.Homotopy.comp_eq_of_δ_comp_eq`,
  `CategoryTheory.SimplicialObject.Homotopy.eq_of_const`,
  `CategoryTheory.SimplicialObject.nonempty_homotopy_const_iff`,
  `CategoryTheory.SimplicialObject.Homotopy.piZero_map_eq`
* `CategoryTheory.SimplicialObject.HomotopyEquiv`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.refl`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.symm`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.ofIso`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.transIso`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.isoTrans`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.whiskerRight`
* `CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.simplicialHomotopyEquiv`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.piZeroIso`,
  `CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.piZeroIso`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.toChainHomotopyEquiv`,
  `CategoryTheory.SimplicialObject.HomotopyEquiv.homologyIso`
* `CategoryTheory.SimplicialObject.decalageHomotopyEquiv`,
  `CategoryTheory.SimplicialObject.decalagePiZeroIso`,
  `CategoryTheory.SimplicialObject.finalDecalagePiZeroIso`
* `SSet.stdSimplexThreshold`, `SSet.stdSimplexVertexHomotopy`,
  `SSet.isEmpty_stdSimplexVertexHomotopy_symm`, `SSet.constPUnitIsoStdSimplexZero`,
  `SSet.constTerminalIsoStdSimplexZero`, `SSet.stdSimplexHomotopyEquivZero`,
  `SSet.isEmpty_stdSimplex_one_iso_zero`, `SSet.isEmpty_const_bool_homotopyEquiv_const_punit`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial

universe v u v' u'

namespace CategoryTheory.SimplicialObject

section EqualityAndReversal

variable {C : Type u} [Category.{v} C]

/-- Transport a simplicial homotopy along equalities of its source and target morphisms without
altering the underlying homotopy operators `h`. -/
def Homotopy.congr {X Y : SimplicialObject C} {f f' g g' : X ⟶ Y}
    (H : Homotopy f g) (hf : f = f') (hg : g = g') : Homotopy f' g' where
  h := H.h
  h_zero_comp_δ_zero n := by subst hg; exact H.h_zero_comp_δ_zero n
  h_last_comp_δ_last n := by subst hf; exact H.h_last_comp_δ_last n
  h_succ_comp_δ_castSucc_of_lt := H.h_succ_comp_δ_castSucc_of_lt
  h_succ_comp_δ_castSucc_succ := H.h_succ_comp_δ_castSucc_succ
  h_castSucc_comp_δ_succ_of_lt := H.h_castSucc_comp_δ_succ_of_lt
  h_comp_σ_castSucc_of_le := H.h_comp_σ_castSucc_of_le
  h_comp_σ_succ_of_lt := H.h_comp_σ_succ_of_lt

/-- The homotopy operators of `H.congr hf hg` coincide with those of `H` in every degree `n`. -/
theorem Homotopy.congr_def {X Y : SimplicialObject C} {f f' g g' : X ⟶ Y}
    (H : Homotopy f g) (hf : f = f') (hg : g = g') {n : ℕ} :
    (H.congr hf hg).h (n := n) = H.h (n := n) := rfl

/-- The `i`-th homotopy operator of `H.congr hf hg` equals `H.h i`. -/
@[simp, grind =]
theorem Homotopy.congr_h {X Y : SimplicialObject C} {f f' g g' : X ⟶ Y}
    (H : Homotopy f g) (hf : f = f') (hg : g = g') {n : ℕ} (i : Fin (n + 1)) :
    (H.congr hf hg).h i = H.h i := rfl

/-- Transporting a simplicial homotopy along reflexive equalities returns the same homotopy. -/
@[simp]
theorem Homotopy.congr_rfl {X Y : SimplicialObject C} {f g : X ⟶ Y} (H : Homotopy f g) :
    H.congr rfl rfl = H := rfl

/-- Construct a simplicial homotopy between equal morphisms `f = g` from `Homotopy.refl f`. -/
def Homotopy.ofEq {X Y : SimplicialObject C} {f g : X ⟶ Y} (h : f = g) : Homotopy f g :=
  (Homotopy.refl f).congr rfl h

/-- Unfolded definition of `Homotopy.ofEq h` as `(Homotopy.refl f).congr rfl h`. -/
theorem Homotopy.ofEq_def {X Y : SimplicialObject C} {f g : X ⟶ Y} (h : f = g) :
    Homotopy.ofEq h = (Homotopy.refl f).congr rfl h := rfl

/-- The `i`-th homotopy operator of `Homotopy.ofEq h` is `X.σ i ≫ f.app (Opposite.op ⦋n + 1⦌)`. -/
@[simp, grind =]
theorem Homotopy.ofEq_h {X Y : SimplicialObject C} {f g : X ⟶ Y} (h : f = g)
    {n : ℕ} (i : Fin (n + 1)) :
    (Homotopy.ofEq h).h i = X.σ i ≫ f.app (Opposite.op ⦋n + 1⦌) := rfl

/-- `Homotopy.ofEq` applied to `rfl` recovers `Homotopy.refl f`. -/
@[simp]
theorem Homotopy.ofEq_rfl {X Y : SimplicialObject C} (f : X ⟶ Y) :
    Homotopy.ofEq (rfl : f = f) = Homotopy.refl f := rfl

/-- Orientation reversal via `_root_.SimplicialObject.opFunctor` reverses vertex indices `i ↦ i.rev`
and swaps the source and target of a simplicial homotopy, sending `Homotopy f g` to a simplicial
homotopy from `_root_.SimplicialObject.opFunctor.map g` to
`_root_.SimplicialObject.opFunctor.map f`. -/
def Homotopy.op {X Y : SimplicialObject C} {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (_root_.SimplicialObject.opFunctor.map g)
      (_root_.SimplicialObject.opFunctor.map f) where
  h i := _root_.SimplicialObject.opObjIso.hom ≫ H.h i.rev ≫ _root_.SimplicialObject.opObjIso.inv
  h_zero_comp_δ_zero n := by simp [Fin.rev_zero]
  h_last_comp_δ_last n := by simp [Fin.rev_last]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    have hlt : j.rev.castSucc < i.rev := by
      rw [← Fin.rev_succ]
      exact Fin.rev_lt_rev.mpr (lt_of_le_of_lt hij j.castSucc_lt_succ)
    simp [Fin.rev_succ, Fin.rev_castSucc, H.h_castSucc_comp_δ_succ_of_lt_assoc i.rev j.rev hlt]
  h_succ_comp_δ_castSucc_succ j := by
    have hrev : (j.castSucc.succ).rev = j.rev.castSucc.succ := by
      rw [Fin.rev_succ, Fin.rev_castSucc]; rfl
    simp [Fin.rev_succ, Fin.rev_castSucc, hrev, ← H.h_succ_comp_δ_castSucc_succ_assoc j.rev]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    have hle : i.rev ≤ j.rev.castSucc := by
      rw [← Fin.rev_succ]
      exact Fin.rev_le_rev.mpr (Fin.castSucc_lt_iff_succ_le.mp hji)
    simp [Fin.rev_succ, Fin.rev_castSucc, H.h_succ_comp_δ_castSucc_of_lt_assoc i.rev j.rev hle]
  h_comp_σ_castSucc_of_le i j hij := by
    have hle : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    simp [Fin.rev_succ, Fin.rev_castSucc, H.h_comp_σ_succ_of_lt_assoc i.rev j.rev hle]
  h_comp_σ_succ_of_lt i j hji := by
    have hle : i.rev ≤ j.rev := Fin.rev_le_rev.mpr hji
    simp [Fin.rev_succ, Fin.rev_castSucc, H.h_comp_σ_castSucc_of_le_assoc i.rev j.rev hle]

/-- The `i`-th homotopy operator of `H.op` conjugates `H.h i.rev` by `opObjIso`. -/
@[simp, grind =]
theorem Homotopy.op_h {X Y : SimplicialObject C} {f g : X ⟶ Y} (H : Homotopy f g)
    {n : ℕ} (i : Fin (n + 1)) :
    H.op.h i =
      _root_.SimplicialObject.opObjIso.hom ≫ H.h i.rev ≫ _root_.SimplicialObject.opObjIso.inv := rfl

/-- Orientation reversal sends the reflexive homotopy on `f` to the reflexive homotopy on
`opFunctor.map f`. -/
@[simp]
theorem Homotopy.op_refl {X Y : SimplicialObject C} (f : X ⟶ Y) :
    (Homotopy.refl f).op = Homotopy.refl (_root_.SimplicialObject.opFunctor.map f) := by
  ext n i; simp

/-- Recover a simplicial homotopy `Homotopy f g` from an orientation-reversed homotopy between
`_root_.SimplicialObject.opFunctor.map g` and `_root_.SimplicialObject.opFunctor.map f`. -/
def Homotopy.ofOp {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (H : Homotopy (_root_.SimplicialObject.opFunctor.map g)
      (_root_.SimplicialObject.opFunctor.map f)) : Homotopy f g :=
  let α := (_root_.SimplicialObject.opFunctorCompOpFunctorIso.inv.app X)
  let β := (_root_.SimplicialObject.opFunctorCompOpFunctorIso.hom.app Y)
  { h i := _root_.SimplicialObject.opObjIso.inv ≫ H.h i.rev ≫ _root_.SimplicialObject.opObjIso.hom
    h_zero_comp_δ_zero n := by
      simpa [α, β] using ((α.app _ ≫= H.op.h_zero_comp_δ_zero n) =≫ β.app _)
    h_last_comp_δ_last n := by
      simpa [α, β] using ((α.app _ ≫= H.op.h_last_comp_δ_last n) =≫ β.app _)
    h_succ_comp_δ_castSucc_of_lt i j hij := by
      simpa [α, β] using ((α.app _ ≫= H.op.h_succ_comp_δ_castSucc_of_lt i j hij) =≫ β.app _)
    h_succ_comp_δ_castSucc_succ j := by
      simpa [α, β] using ((α.app _ ≫= H.op.h_succ_comp_δ_castSucc_succ j) =≫ β.app _)
    h_castSucc_comp_δ_succ_of_lt i j hji := by
      simpa [α, β] using ((α.app _ ≫= H.op.h_castSucc_comp_δ_succ_of_lt i j hji) =≫ β.app _)
    h_comp_σ_castSucc_of_le i j hij := by
      simpa [α, β] using ((α.app _ ≫= H.op.h_comp_σ_castSucc_of_le i j hij) =≫ β.app _)
    h_comp_σ_succ_of_lt i j hji := by
      simpa [α, β] using ((α.app _ ≫= H.op.h_comp_σ_succ_of_lt i j hji) =≫ β.app _) }

/-- The `i`-th homotopy operator of `H.ofOp` conjugates `H.h i.rev` by `opObjIso.symm`. -/
@[simp, grind =]
theorem Homotopy.ofOp_h {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (H : Homotopy (_root_.SimplicialObject.opFunctor.map g)
      (_root_.SimplicialObject.opFunctor.map f))
    {n : ℕ} (i : Fin (n + 1)) :
    H.ofOp.h i =
      _root_.SimplicialObject.opObjIso.inv ≫ H.h i.rev ≫ _root_.SimplicialObject.opObjIso.hom := rfl

/-- Applying `Homotopy.ofOp` after `Homotopy.op` recovers the original simplicial homotopy. -/
@[simp]
theorem Homotopy.ofOp_op {X Y : SimplicialObject C} {f g : X ⟶ Y} (H : Homotopy f g) :
    H.op.ofOp = H := by ext n i; simp

/-- Applying `Homotopy.op` after `Homotopy.ofOp` recovers the reversed simplicial homotopy. -/
@[simp]
theorem Homotopy.op_ofOp {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (H : Homotopy (_root_.SimplicialObject.opFunctor.map g)
      (_root_.SimplicialObject.opFunctor.map f)) :
    H.ofOp.op = H := by ext n i; simp

/-- Orientation reversal induces a bijection between simplicial homotopies from `f` to `g` and
simplicial homotopies from `_root_.SimplicialObject.opFunctor.map g` to
`_root_.SimplicialObject.opFunctor.map f`. -/
def Homotopy.opEquiv {X Y : SimplicialObject C} (f g : X ⟶ Y) :
    Homotopy f g ≃
      Homotopy (_root_.SimplicialObject.opFunctor.map g)
        (_root_.SimplicialObject.opFunctor.map f) where
  toFun := Homotopy.op
  invFun := Homotopy.ofOp
  left_inv := Homotopy.ofOp_op
  right_inv := Homotopy.op_ofOp

/-- Definitional expansion of `Homotopy.opEquiv f g`. -/
theorem Homotopy.opEquiv_def {X Y : SimplicialObject C} (f g : X ⟶ Y) :
    Homotopy.opEquiv f g = ⟨Homotopy.op, Homotopy.ofOp, Homotopy.ofOp_op, Homotopy.op_ofOp⟩ := rfl

/-- The forward map of `Homotopy.opEquiv f g` is `Homotopy.op`. -/
@[simp, grind =]
theorem Homotopy.opEquiv_apply {X Y : SimplicialObject C} (f g : X ⟶ Y) (H : Homotopy f g) :
    Homotopy.opEquiv f g H = H.op := rfl

/-- The inverse map of `Homotopy.opEquiv f g` is `Homotopy.ofOp`. -/
theorem Homotopy.opEquiv_symm_apply {X Y : SimplicialObject C} (f g : X ⟶ Y)
    (H : Homotopy (_root_.SimplicialObject.opFunctor.map g)
      (_root_.SimplicialObject.opFunctor.map f)) :
    (Homotopy.opEquiv f g).symm H = H.ofOp := rfl

/-- The `i`-th homotopy operator of `(Homotopy.opEquiv f g).symm H`. -/
@[simp, grind =]
theorem Homotopy.opEquiv_symm_apply_h {X Y : SimplicialObject C} (f g : X ⟶ Y)
    (H : Homotopy (_root_.SimplicialObject.opFunctor.map g)
      (_root_.SimplicialObject.opFunctor.map f))
    {n : ℕ} (i : Fin (n + 1)) :
    ((Homotopy.opEquiv f g).symm H).h i =
      _root_.SimplicialObject.opObjIso.inv ≫ H.h i.rev ≫ _root_.SimplicialObject.opObjIso.hom := rfl

/-- Existence of a simplicial homotopy from `opFunctor.map g` to `opFunctor.map f` is equivalent to
existence of a simplicial homotopy from `f` to `g`. -/
@[simp]
theorem nonempty_homotopy_op_iff {X Y : SimplicialObject C} (f g : X ⟶ Y) :
    Nonempty
        (Homotopy (_root_.SimplicialObject.opFunctor.map g)
          (_root_.SimplicialObject.opFunctor.map f)) ↔
      Nonempty (Homotopy f g) :=
  (Homotopy.opEquiv f g).symm.nonempty_congr

end EqualityAndReversal

section CoequalizerAndConstRigidity

variable {C : Type u} [Category.{v} C]

/-- Any simplicial homotopy `H : Homotopy f g` equalizes `f.app (Opposite.op ⦋0⦌)` and
`g.app (Opposite.op ⦋0⦌)` after postcomposition with any morphism `q : Y _⦋0⦌ ⟶ Z` coequalizing
`Y.δ 1` and `Y.δ 0`. -/
@[reassoc]
theorem Homotopy.comp_eq_of_δ_comp_eq {X Y : SimplicialObject C} {f g : X ⟶ Y} (H : Homotopy f g)
    {Z : C} (q : Y _⦋0⦌ ⟶ Z) (hq : Y.δ 1 ≫ q = Y.δ 0 ≫ q) :
    f.app (Opposite.op ⦋0⦌) ≫ q = g.app (Opposite.op ⦋0⦌) ≫ q := by
  have hlast : H.h (0 : Fin 1) ≫ Y.δ 1 = f.app (Opposite.op ⦋0⦌) := H.h_last_comp_δ_last 0
  calc
    f.app (Opposite.op ⦋0⦌) ≫ q = H.h (0 : Fin 1) ≫ Y.δ 1 ≫ q := by rw [← Category.assoc, hlast]
    _ = H.h (0 : Fin 1) ≫ Y.δ 0 ≫ q := by rw [hq]
    _ = g.app (Opposite.op ⦋0⦌) ≫ q := H.h_zero_comp_δ_zero_assoc 0 q

/-- Constant simplicial objects are simplicially rigid: any simplicial homotopy between morphisms
`f, g : X ⟶ (const C).obj B` forces `f = g`. -/
theorem Homotopy.eq_of_const {X : SimplicialObject C} {B : C} {f g : X ⟶ (const C).obj B}
    (H : Homotopy f g) : f = g := by
  apply (homConstEquiv X B).injective
  apply Subtype.ext
  rw [homConstEquiv_apply_coe, homConstEquiv_apply_coe]
  have hδ : ((const C).obj B).δ (n := 0) 1 ≫ 𝟙 B = ((const C).obj B).δ 0 ≫ 𝟙 B := by
    simp [SimplicialObject.δ]
  simpa using H.comp_eq_of_δ_comp_eq (𝟙 B) hδ

/-- For morphisms `f, g : X ⟶ (const C).obj B` into a constant simplicial object, there is at most
one simplicial homotopy from `f` to `g`. -/
instance instSubsingletonHomotopyConst {X : SimplicialObject C} {B : C}
    (f g : X ⟶ (const C).obj B) : Subsingleton (Homotopy f g) := by
  refine ⟨fun H₁ H₂ ↦ ?_⟩
  have hzero : ∀ {n : ℕ} (H : Homotopy f g), H.h (0 : Fin (n + 1)) = g.app (Opposite.op ⦋n⦌) :=
    fun H ↦ by simpa [SimplicialObject.δ] using H.h_zero_comp_δ_zero _
  have hstep : ∀ {n : ℕ} (H : Homotopy f g) (j : Fin (n + 1)), H.h j.succ = H.h j.castSucc :=
    fun H j ↦ by simpa [SimplicialObject.δ] using H.h_succ_comp_δ_castSucc_succ j
  have hall : ∀ {n : ℕ} (H : Homotopy f g) (i : Fin (n + 1)), H.h i = g.app (Opposite.op ⦋n⦌) := by
    intro n H i
    cases n with
    | zero => fin_cases i; exact hzero H
    | succ m =>
      induction i using Fin.induction with
      | zero => exact hzero H
      | succ j ih => exact (hstep H j).trans ih
  ext n i
  exact (hall H₁ i).trans (hall H₂ i).symm

/-- Two morphisms into a constant simplicial object `(const C).obj B` admit a simplicial homotopy
between them if and only if they are equal. -/
@[simp, grind =]
theorem nonempty_homotopy_const_iff {X : SimplicialObject C} {B : C}
    {f g : X ⟶ (const C).obj B} :
    Nonempty (Homotopy f g) ↔ f = g :=
  ⟨fun ⟨H⟩ ↦ H.eq_of_const, fun h ↦ ⟨Homotopy.ofEq h⟩⟩

/-- Simplicially homotopic morphisms induce equal morphisms on the connected-components functor
`piZero C`. -/
theorem Homotopy.piZero_map_eq [HasReflexiveCoequalizers C] {X Y : SimplicialObject C}
    {f g : X ⟶ Y} (H : Homotopy f g) :
    (piZero C).map f = (piZero C).map g := by
  apply piZero_hom_ext
  rw [← toPiZero_naturality, ← toPiZero_naturality]
  exact H.comp_eq_of_δ_comp_eq Y.toPiZero Y.δ_comp_toPiZero

end CoequalizerAndConstRigidity

section HomotopyEquiv

variable {C : Type u} [Category.{v} C]

/-- A simplicial homotopy equivalence between simplicial objects `X` and `Y` in `C` consists of
morphisms `hom : X ⟶ Y` and `inv : Y ⟶ X` together with combinatorial simplicial homotopies
`homInvId : Homotopy (hom ≫ inv) (𝟙 X)` and `invHomId : Homotopy (inv ≫ hom) (𝟙 Y)`. -/
@[ext]
structure HomotopyEquiv (X Y : SimplicialObject C) where
  /-- The forward morphism of simplicial objects. -/
  hom : X ⟶ Y
  /-- The inverse morphism of simplicial objects. -/
  inv : Y ⟶ X
  /-- Simplicial homotopy from `hom ≫ inv` to `𝟙 X`. -/
  homInvId : Homotopy (hom ≫ inv) (𝟙 X)
  /-- Simplicial homotopy from `inv ≫ hom` to `𝟙 Y`. -/
  invHomId : Homotopy (inv ≫ hom) (𝟙 Y)

namespace HomotopyEquiv

/-- The identity simplicial homotopy equivalence on `X`. -/
@[refl]
def refl (X : SimplicialObject C) : HomotopyEquiv X X where
  hom := 𝟙 X
  inv := 𝟙 X
  homInvId := Homotopy.ofEq (Category.id_comp (𝟙 X))
  invHomId := Homotopy.ofEq (Category.id_comp (𝟙 X))

/-- Unfolded definition of `HomotopyEquiv.refl X`. -/
theorem refl_def (X : SimplicialObject C) :
    refl X = ⟨𝟙 X, 𝟙 X, Homotopy.ofEq (Category.id_comp (𝟙 X)),
      Homotopy.ofEq (Category.id_comp (𝟙 X))⟩ := rfl

/-- The forward morphism of `HomotopyEquiv.refl X` is `𝟙 X`. -/
@[simp, grind =] theorem refl_hom (X : SimplicialObject C) : (refl X).hom = 𝟙 X := rfl

/-- The inverse morphism of `HomotopyEquiv.refl X` is `𝟙 X`. -/
@[simp, grind =] theorem refl_inv (X : SimplicialObject C) : (refl X).inv = 𝟙 X := rfl

/-- Every simplicial object is simplicially homotopy equivalent to itself. -/
instance instInhabited (X : SimplicialObject C) : Inhabited (HomotopyEquiv X X) := ⟨refl X⟩

/-- Symmetry of simplicial homotopy equivalences, swapping `hom` and `inv`. -/
@[symm]
def symm {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) : HomotopyEquiv Y X where
  hom := e.inv
  inv := e.hom
  homInvId := e.invHomId
  invHomId := e.homInvId

/-- Unfolded definition of `e.symm`. -/
theorem symm_def {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.symm = ⟨e.inv, e.hom, e.invHomId, e.homInvId⟩ := rfl

/-- The forward morphism of `e.symm` is `e.inv`. -/
@[simp, grind =]
theorem symm_hom {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) : e.symm.hom = e.inv := rfl

/-- The inverse morphism of `e.symm` is `e.hom`. -/
@[simp, grind =]
theorem symm_inv {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) : e.symm.inv = e.hom := rfl

/-- The `homInvId` homotopy of `e.symm` is `e.invHomId`. -/
@[simp]
theorem symm_homInvId {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.symm.homInvId = e.invHomId := rfl

/-- The `invHomId` homotopy of `e.symm` is `e.homInvId`. -/
@[simp]
theorem symm_invHomId {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.symm.invHomId = e.homInvId := rfl

/-- Symmetry of simplicial homotopy equivalences is involutive. -/
@[simp]
theorem symm_symm {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) : e.symm.symm = e := rfl

/-- The symmetric inverse of `HomotopyEquiv.refl X` is `HomotopyEquiv.refl X`. -/
@[simp] theorem symm_refl (X : SimplicialObject C) : (refl X).symm = refl X := rfl

/-- Promote an isomorphism of simplicial objects `X ≅ Y` to a simplicial homotopy equivalence. -/
def ofIso {X Y : SimplicialObject C} (e : X ≅ Y) : HomotopyEquiv X Y where
  hom := e.hom
  inv := e.inv
  homInvId := Homotopy.ofEq e.hom_inv_id
  invHomId := Homotopy.ofEq e.inv_hom_id

/-- Unfolded definition of `HomotopyEquiv.ofIso e`. -/
theorem ofIso_def {X Y : SimplicialObject C} (e : X ≅ Y) :
    ofIso e = ⟨e.hom, e.inv, Homotopy.ofEq e.hom_inv_id, Homotopy.ofEq e.inv_hom_id⟩ := rfl

/-- The forward morphism of `ofIso e` is `e.hom`. -/
@[simp, grind =]
theorem ofIso_hom {X Y : SimplicialObject C} (e : X ≅ Y) : (ofIso e).hom = e.hom := rfl

/-- The inverse morphism of `ofIso e` is `e.inv`. -/
@[simp, grind =]
theorem ofIso_inv {X Y : SimplicialObject C} (e : X ≅ Y) : (ofIso e).inv = e.inv := rfl

/-- Promoting `Iso.refl X` yields `HomotopyEquiv.refl X`. -/
@[simp] theorem ofIso_refl (X : SimplicialObject C) : ofIso (Iso.refl X) = refl X := rfl

/-- Symmetry commutes with `ofIso`. -/
@[simp]
theorem symm_ofIso {X Y : SimplicialObject C} (e : X ≅ Y) : (ofIso e).symm = ofIso e.symm := rfl

/-- Compose a simplicial homotopy equivalence `HomotopyEquiv X Y` on the right with an isomorphism
`Y ≅ Z`. -/
def transIso {X Y Z : SimplicialObject C} (e : HomotopyEquiv X Y) (φ : Y ≅ Z) :
    HomotopyEquiv X Z where
  hom := e.hom ≫ φ.hom
  inv := φ.inv ≫ e.inv
  homInvId := e.homInvId.congr (by simp) rfl
  invHomId := ((e.invHomId.precomp φ.inv).postcomp φ.hom).congr (by simp) (by simp)

/-- The forward morphism of `e.transIso φ` is `e.hom ≫ φ.hom`. -/
@[simp, grind =]
theorem transIso_hom {X Y Z : SimplicialObject C} (e : HomotopyEquiv X Y) (φ : Y ≅ Z) :
    (e.transIso φ).hom = e.hom ≫ φ.hom := rfl

/-- The inverse morphism of `e.transIso φ` is `φ.inv ≫ e.inv`. -/
@[simp, grind =]
theorem transIso_inv {X Y Z : SimplicialObject C} (e : HomotopyEquiv X Y) (φ : Y ≅ Z) :
    (e.transIso φ).inv = φ.inv ≫ e.inv := rfl

/-- Compose an isomorphism `W ≅ X` on the left with a simplicial homotopy equivalence
`HomotopyEquiv X Y`. -/
def isoTrans {W X Y : SimplicialObject C} (φ : W ≅ X) (e : HomotopyEquiv X Y) :
    HomotopyEquiv W Y :=
  (e.symm.transIso φ.symm).symm

/-- Unfolded definition of `isoTrans φ e` via `transIso` and `symm`. -/
theorem isoTrans_def {W X Y : SimplicialObject C} (φ : W ≅ X) (e : HomotopyEquiv X Y) :
    isoTrans φ e = (e.symm.transIso φ.symm).symm := rfl

/-- The forward morphism of `isoTrans φ e` is `φ.hom ≫ e.hom`. -/
@[simp, grind =]
theorem isoTrans_hom {W X Y : SimplicialObject C} (φ : W ≅ X) (e : HomotopyEquiv X Y) :
    (isoTrans φ e).hom = φ.hom ≫ e.hom := rfl

/-- The inverse morphism of `isoTrans φ e` is `e.inv ≫ φ.inv`. -/
@[simp, grind =]
theorem isoTrans_inv {W X Y : SimplicialObject C} (φ : W ≅ X) (e : HomotopyEquiv X Y) :
    (isoTrans φ e).inv = e.inv ≫ φ.inv := rfl

private lemma homotopy_heq_of_h_eq {X Y : SimplicialObject C} {f₁ f₂ g₁ g₂ : X ⟶ Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) {H₁ : Homotopy f₁ g₁} {H₂ : Homotopy f₂ g₂}
    (hh : ∀ (n : ℕ) (i : Fin (n + 1)), H₁.h i = H₂.h i) : HEq H₁ H₂ := by
  subst hf; subst hg
  exact heq_of_eq (Homotopy.ext (funext fun _ ↦ funext fun _ ↦ hh _ _))

/-- Postcomposing `e` with `Iso.refl Y` via `transIso` returns `e`. -/
@[simp]
theorem transIso_refl {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.transIso (Iso.refl Y) = e := by
  apply HomotopyEquiv.ext
  · exact Category.comp_id e.hom
  · exact Category.id_comp e.inv
  · exact homotopy_heq_of_h_eq (by simp) rfl fun _ _ ↦ rfl
  · exact homotopy_heq_of_h_eq (by simp) (by simp) fun _ _ ↦ by
      simp [transIso, Homotopy.congr]

/-- Precomposing `e` with `Iso.refl X` via `isoTrans` returns `e`. -/
@[simp]
theorem isoTrans_refl {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    isoTrans (Iso.refl X) e = e := by
  rw [isoTrans_def, Iso.refl_symm, transIso_refl, symm_symm]

/-- Whiskering a simplicial homotopy equivalence on the right by any functor `F : C ⥤ D` produces
a simplicial homotopy equivalence in `SimplicialObject D`. -/
def whiskerRight {X Y : SimplicialObject C} (e : HomotopyEquiv X Y)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    HomotopyEquiv (((whiskering C D).obj F).obj X) (((whiskering C D).obj F).obj Y) where
  hom := ((whiskering C D).obj F).map e.hom
  inv := ((whiskering C D).obj F).map e.inv
  homInvId := (e.homInvId.whiskerRight F).congr (Functor.map_comp _ _ _) (Functor.map_id _ _)
  invHomId := (e.invHomId.whiskerRight F).congr (Functor.map_comp _ _ _) (Functor.map_id _ _)

/-- Unfolded definition of `e.whiskerRight F`. -/
theorem whiskerRight_def {X Y : SimplicialObject C} (e : HomotopyEquiv X Y)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    e.whiskerRight F =
      ⟨((whiskering C D).obj F).map e.hom, ((whiskering C D).obj F).map e.inv,
        (e.homInvId.whiskerRight F).congr (Functor.map_comp _ _ _) (Functor.map_id _ _),
        (e.invHomId.whiskerRight F).congr (Functor.map_comp _ _ _) (Functor.map_id _ _)⟩ := rfl

/-- The forward morphism of `e.whiskerRight F` is `((whiskering C D).obj F).map e.hom`. -/
@[simp, grind =]
theorem whiskerRight_hom {X Y : SimplicialObject C} (e : HomotopyEquiv X Y)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    (e.whiskerRight F).hom = ((whiskering C D).obj F).map e.hom := rfl

/-- The inverse morphism of `e.whiskerRight F` is `((whiskering C D).obj F).map e.inv`. -/
@[simp, grind =]
theorem whiskerRight_inv {X Y : SimplicialObject C} (e : HomotopyEquiv X Y)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    (e.whiskerRight F).inv = ((whiskering C D).obj F).map e.inv := rfl

/-- Symmetry commutes with `whiskerRight F`. -/
@[simp]
theorem symm_whiskerRight {X Y : SimplicialObject C} (e : HomotopyEquiv X Y)
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    (e.whiskerRight F).symm = e.symm.whiskerRight F := rfl

end HomotopyEquiv

/-- An extra degeneracy on an augmented simplicial object `X : Augmented C` exhibits `X.left` as
simplicially homotopy equivalent to `(SimplicialObject.const C).obj X.right` via `X.hom` and
`ed.section_`. -/
def Augmented.ExtraDegeneracy.simplicialHomotopyEquiv {X : Augmented C}
    (ed : Augmented.ExtraDegeneracy X) :
    HomotopyEquiv X.left ((SimplicialObject.const C).obj X.right) where
  hom := X.hom
  inv := ed.section_
  homInvId := ed.homotopy
  invHomId := Homotopy.ofEq ed.section_comp_hom

/-- Unfolded definition of `ed.simplicialHomotopyEquiv`. -/
theorem Augmented.ExtraDegeneracy.simplicialHomotopyEquiv_def {X : Augmented C}
    (ed : Augmented.ExtraDegeneracy X) :
    ed.simplicialHomotopyEquiv =
      ⟨X.hom, ed.section_, ed.homotopy, Homotopy.ofEq ed.section_comp_hom⟩ := rfl

/-- The forward morphism of `ed.simplicialHomotopyEquiv` is the augmentation `X.hom`. -/
@[simp, grind =]
theorem Augmented.ExtraDegeneracy.simplicialHomotopyEquiv_hom {X : Augmented C}
    (ed : Augmented.ExtraDegeneracy X) : ed.simplicialHomotopyEquiv.hom = X.hom := rfl

/-- The inverse morphism of `ed.simplicialHomotopyEquiv` is `ed.section_`. -/
@[simp, grind =]
theorem Augmented.ExtraDegeneracy.simplicialHomotopyEquiv_inv {X : Augmented C}
    (ed : Augmented.ExtraDegeneracy X) : ed.simplicialHomotopyEquiv.inv = ed.section_ := rfl

/-- The `homInvId` homotopy of `ed.simplicialHomotopyEquiv` is `ed.homotopy`. -/
@[simp]
theorem Augmented.ExtraDegeneracy.simplicialHomotopyEquiv_homInvId {X : Augmented C}
    (ed : Augmented.ExtraDegeneracy X) : ed.simplicialHomotopyEquiv.homInvId = ed.homotopy := rfl

/-- The `invHomId` homotopy of `ed.simplicialHomotopyEquiv` is
`Homotopy.ofEq ed.section_comp_hom`. -/
@[simp]
theorem Augmented.ExtraDegeneracy.simplicialHomotopyEquiv_invHomId {X : Augmented C}
    (ed : Augmented.ExtraDegeneracy X) :
    ed.simplicialHomotopyEquiv.invHomId = Homotopy.ofEq ed.section_comp_hom := rfl

end HomotopyEquiv

section InvariantsAndDecalage

variable {C : Type u} [Category.{v} C]

/-- A simplicial homotopy equivalence `HomotopyEquiv X Y` induces an isomorphism
`(piZero C).obj X ≅ (piZero C).obj Y` on connected components in any category with reflexive
coequalizers. -/
noncomputable def HomotopyEquiv.piZeroIso [HasReflexiveCoequalizers C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    (piZero C).obj X ≅ (piZero C).obj Y where
  hom := (piZero C).map e.hom
  inv := (piZero C).map e.inv
  hom_inv_id := by rw [← (piZero C).map_comp, e.homInvId.piZero_map_eq, (piZero C).map_id]
  inv_hom_id := by rw [← (piZero C).map_comp, e.invHomId.piZero_map_eq, (piZero C).map_id]

/-- The forward morphism of `e.piZeroIso` is `(piZero C).map e.hom`. -/
@[simp, grind =]
theorem HomotopyEquiv.piZeroIso_hom [HasReflexiveCoequalizers C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.piZeroIso.hom = (piZero C).map e.hom := rfl

/-- The inverse morphism of `e.piZeroIso` is `(piZero C).map e.inv`. -/
@[simp, grind =]
theorem HomotopyEquiv.piZeroIso_inv [HasReflexiveCoequalizers C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.piZeroIso.inv = (piZero C).map e.inv := rfl

/-- The induced `piZero` isomorphism of `HomotopyEquiv.refl X` is `Iso.refl ((piZero C).obj X)`. -/
@[simp]
theorem HomotopyEquiv.piZeroIso_refl [HasReflexiveCoequalizers C] (X : SimplicialObject C) :
    (HomotopyEquiv.refl X).piZeroIso = Iso.refl ((piZero C).obj X) := by ext; simp

/-- Taking the induced `piZero` isomorphism commutes with symmetry. -/
@[simp]
theorem HomotopyEquiv.piZeroIso_symm [HasReflexiveCoequalizers C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.symm.piZeroIso = e.piZeroIso.symm := rfl

/-- An extra degeneracy on an augmented simplicial object `X : Augmented C` induces a canonical
isomorphism `(piZero C).obj X.left ≅ X.right`. -/
noncomputable def Augmented.ExtraDegeneracy.piZeroIso [HasReflexiveCoequalizers C]
    {X : Augmented C} (ed : Augmented.ExtraDegeneracy X) :
    (piZero C).obj X.left ≅ X.right :=
  ed.simplicialHomotopyEquiv.piZeroIso ≪≫ (constCompPiZeroIso C).app X.right

/-- Unfolded definition of `ed.piZeroIso`. -/
theorem Augmented.ExtraDegeneracy.piZeroIso_def [HasReflexiveCoequalizers C]
    {X : Augmented C} (ed : Augmented.ExtraDegeneracy X) :
    ed.piZeroIso = ed.simplicialHomotopyEquiv.piZeroIso ≪≫ (constCompPiZeroIso C).app X.right :=
  rfl

/-- Precomposing `ed.piZeroIso.hom` with `X.left.toPiZero` recovers the degree-`0` augmentation
`X.hom.app (Opposite.op ⦋0⦌)`. -/
@[reassoc (attr := simp)]
theorem Augmented.ExtraDegeneracy.toPiZero_piZeroIso_hom [HasReflexiveCoequalizers C]
    {X : Augmented C} (ed : Augmented.ExtraDegeneracy X) :
    X.left.toPiZero ≫ ed.piZeroIso.hom = X.hom.app (Opposite.op ⦋0⦌) := by
  rw [Augmented.ExtraDegeneracy.piZeroIso_def, Iso.trans_hom, Iso.app_hom,
    HomotopyEquiv.piZeroIso_hom, Augmented.ExtraDegeneracy.simplicialHomotopyEquiv_hom,
    ← toPiZero_naturality_assoc, toPiZero_constCompPiZeroIso_hom_app]
  exact Category.comp_id _

/-- The inverse morphism `ed.piZeroIso.inv` is `ed.s' ≫ X.left.toPiZero`. -/
@[simp]
theorem Augmented.ExtraDegeneracy.piZeroIso_inv [HasReflexiveCoequalizers C]
    {X : Augmented C} (ed : Augmented.ExtraDegeneracy X) :
    ed.piZeroIso.inv = ed.s' ≫ X.left.toPiZero := by
  rw [Augmented.ExtraDegeneracy.piZeroIso_def, Iso.trans_inv, Iso.app_inv,
    constCompPiZeroIso_inv_app, HomotopyEquiv.piZeroIso_inv,
    Augmented.ExtraDegeneracy.simplicialHomotopyEquiv_inv, ← toPiZero_naturality,
    ed.section_app_op_mk_zero]

/-- In a preadditive category `C`, a simplicial homotopy equivalence `HomotopyEquiv X Y` induces a
chain-homotopy equivalence between the alternating face map complexes of `X` and `Y`. -/
noncomputable def HomotopyEquiv.toChainHomotopyEquiv [Preadditive C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    _root_.HomotopyEquiv
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj X)
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj Y) where
  hom := (AlgebraicTopology.alternatingFaceMapComplex C).map e.hom
  inv := (AlgebraicTopology.alternatingFaceMapComplex C).map e.inv
  homotopyHomInvId :=
    (_root_.Homotopy.ofEq
      ((AlgebraicTopology.alternatingFaceMapComplex C).map_comp e.hom e.inv).symm).trans
      (e.homInvId.toChainHomotopy.trans
        (_root_.Homotopy.ofEq ((AlgebraicTopology.alternatingFaceMapComplex C).map_id X)))
  homotopyInvHomId :=
    (_root_.Homotopy.ofEq
      ((AlgebraicTopology.alternatingFaceMapComplex C).map_comp e.inv e.hom).symm).trans
      (e.invHomId.toChainHomotopy.trans
        (_root_.Homotopy.ofEq ((AlgebraicTopology.alternatingFaceMapComplex C).map_id Y)))

/-- The forward chain map of `e.toChainHomotopyEquiv` is induced by `e.hom`. -/
@[simp, grind =]
theorem HomotopyEquiv.toChainHomotopyEquiv_hom [Preadditive C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.toChainHomotopyEquiv.hom = (AlgebraicTopology.alternatingFaceMapComplex C).map e.hom := rfl

/-- The inverse chain map of `e.toChainHomotopyEquiv` is induced by `e.inv`. -/
@[simp, grind =]
theorem HomotopyEquiv.toChainHomotopyEquiv_inv [Preadditive C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) :
    e.toChainHomotopyEquiv.inv = (AlgebraicTopology.alternatingFaceMapComplex C).map e.inv := rfl

/-- In a preadditive category with homology, a simplicial homotopy equivalence `HomotopyEquiv X Y`
induces isomorphisms on homology of the alternating face map complexes in every degree `n : ℕ`. -/
noncomputable def HomotopyEquiv.homologyIso [Preadditive C] [CategoryWithHomology C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) (n : ℕ) :
    ((AlgebraicTopology.alternatingFaceMapComplex C).obj X).homology n ≅
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj Y).homology n :=
  e.toChainHomotopyEquiv.toHomologyIso n

/-- Unfolded definition of `e.homologyIso n` via `e.toChainHomotopyEquiv`. -/
theorem HomotopyEquiv.homologyIso_def [Preadditive C] [CategoryWithHomology C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) (n : ℕ) :
    e.homologyIso n = e.toChainHomotopyEquiv.toHomologyIso n := rfl

/-- The forward morphism of `e.homologyIso n` is the homology map induced by `e.hom`. -/
@[simp, grind =]
theorem HomotopyEquiv.homologyIso_hom [Preadditive C] [CategoryWithHomology C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) (n : ℕ) :
    (e.homologyIso n).hom =
      HomologicalComplex.homologyMap
        ((AlgebraicTopology.alternatingFaceMapComplex C).map e.hom) n := rfl

/-- The inverse morphism of `e.homologyIso n` is the homology map induced by `e.inv`. -/
@[simp, grind =]
theorem HomotopyEquiv.homologyIso_inv [Preadditive C] [CategoryWithHomology C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) (n : ℕ) :
    (e.homologyIso n).inv =
      HomologicalComplex.homologyMap
        ((AlgebraicTopology.alternatingFaceMapComplex C).map e.inv) n := rfl

/-- Taking induced homology isomorphisms commutes with symmetry. -/
@[simp]
theorem HomotopyEquiv.homologyIso_symm [Preadditive C] [CategoryWithHomology C]
    {X Y : SimplicialObject C} (e : HomotopyEquiv X Y) (n : ℕ) :
    e.symm.homologyIso n = (e.homologyIso n).symm := rfl

/-- Illusie's canonical simplicial homotopy equivalence contracting the initial décalage
`(decalage C).obj X` onto the constant simplicial object `(const C).obj (X _⦋0⦌)`. -/
def decalageHomotopyEquiv (X : SimplicialObject C) :
    HomotopyEquiv ((decalage C).obj X) ((const C).obj (X _⦋0⦌)) :=
  (decalageExtraDegeneracy X).simplicialHomotopyEquiv

/-- Unfolded definition of `decalageHomotopyEquiv X` via `decalageExtraDegeneracy X`. -/
theorem decalageHomotopyEquiv_def (X : SimplicialObject C) :
    decalageHomotopyEquiv X = (decalageExtraDegeneracy X).simplicialHomotopyEquiv := rfl

/-- The forward morphism of `decalageHomotopyEquiv X` is `decalageToConstZero X`. -/
@[simp, grind =]
theorem decalageHomotopyEquiv_hom (X : SimplicialObject C) :
    (decalageHomotopyEquiv X).hom = decalageToConstZero X :=
  augmentedDecalage_obj_hom X

/-- The inverse morphism of `decalageHomotopyEquiv X` is `(decalageExtraDegeneracy X).section_`. -/
@[simp, grind =]
theorem decalageHomotopyEquiv_inv (X : SimplicialObject C) :
    (decalageHomotopyEquiv X).inv = (decalageExtraDegeneracy X).section_ := rfl

/-- In any category with reflexive coequalizers, the connected components of the initial décalage
`(decalage C).obj X` identify canonically with `X _⦋0⦌` via `X.δ 1` and `X.σ 0`. -/
noncomputable def decalagePiZeroIso [HasReflexiveCoequalizers C] (X : SimplicialObject C) :
    (piZero C).obj ((decalage C).obj X) ≅ X _⦋0⦌ :=
  (decalageExtraDegeneracy X).piZeroIso

/-- Unfolded definition of `decalagePiZeroIso X` via `decalageExtraDegeneracy X`. -/
theorem decalagePiZeroIso_def [HasReflexiveCoequalizers C] (X : SimplicialObject C) :
    decalagePiZeroIso X = (decalageExtraDegeneracy X).piZeroIso := rfl

/-- Precomposing `(decalagePiZeroIso X).hom` with `((decalage C).obj X).toPiZero` recovers
`X.δ 1`. -/
@[reassoc (attr := simp)]
theorem toPiZero_decalagePiZeroIso_hom [HasReflexiveCoequalizers C] (X : SimplicialObject C) :
    ((decalage C).obj X).toPiZero ≫ (decalagePiZeroIso X).hom = X.δ 1 := by
  change ((augmentedDecalage C).obj X).left.toPiZero ≫
    (decalageExtraDegeneracy X).piZeroIso.hom = X.δ 1
  rw [Augmented.ExtraDegeneracy.toPiZero_piZeroIso_hom, augmentedDecalage_obj_hom,
    decalageToConstZero_app_op_mk_zero]

/-- The inverse morphism `(decalagePiZeroIso X).inv` is `X.σ 0 ≫ ((decalage C).obj X).toPiZero`. -/
@[simp]
theorem decalagePiZeroIso_inv [HasReflexiveCoequalizers C] (X : SimplicialObject C) :
    (decalagePiZeroIso X).inv = X.σ 0 ≫ ((decalage C).obj X).toPiZero := by
  change (decalageExtraDegeneracy X).piZeroIso.inv = X.σ 0 ≫ ((decalage C).obj X).toPiZero
  rw [Augmented.ExtraDegeneracy.piZeroIso_inv, decalageExtraDegeneracy_s']
  rfl

/-- In any category with reflexive coequalizers, the connected components of the final décalage
`(finalDecalage C).obj X` identify canonically with `X _⦋0⦌` by conjugating `decalagePiZeroIso`
with orientation reversal. -/
noncomputable def finalDecalagePiZeroIso [HasReflexiveCoequalizers C] (X : SimplicialObject C) :
    (piZero C).obj ((finalDecalage C).obj X) ≅ X _⦋0⦌ :=
  ((opFunctorCompPiZeroIso C).app ((finalDecalage C).obj X)).symm ≪≫
    (piZero C).mapIso (((opFunctorCompDecalageIso C).app X).symm) ≪≫
    decalagePiZeroIso (_root_.SimplicialObject.opFunctor.obj X) ≪≫
    _root_.SimplicialObject.opObjIso (X := X) (n := Opposite.op ⦋0⦌)

/-- Unfolded definition of `finalDecalagePiZeroIso X`. -/
theorem finalDecalagePiZeroIso_def [HasReflexiveCoequalizers C] (X : SimplicialObject C) :
    finalDecalagePiZeroIso X =
      ((opFunctorCompPiZeroIso C).app ((finalDecalage C).obj X)).symm ≪≫
        (piZero C).mapIso (((opFunctorCompDecalageIso C).app X).symm) ≪≫
        decalagePiZeroIso (_root_.SimplicialObject.opFunctor.obj X) ≪≫
        _root_.SimplicialObject.opObjIso (X := X) (n := Opposite.op ⦋0⦌) := rfl

/-- Precomposing `(finalDecalagePiZeroIso X).hom` with `((finalDecalage C).obj X).toPiZero`
recovers `X.δ 0`. -/
@[reassoc (attr := simp)]
theorem toPiZero_finalDecalagePiZeroIso_hom [HasReflexiveCoequalizers C]
    (X : SimplicialObject C) :
    ((finalDecalage C).obj X).toPiZero ≫ (finalDecalagePiZeroIso X).hom = X.δ 0 := by
  rw [finalDecalagePiZeroIso_def]
  dsimp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Functor.comp_obj]
  rw [toPiZero_opFunctorCompPiZeroIso_inv_app_assoc, ← toPiZero_naturality_assoc,
    toPiZero_decalagePiZeroIso_hom_assoc, opFunctorCompDecalageIso_inv_app_app,
    _root_.SimplicialObject.opFunctor_obj_δ]
  have h1 : (1 : Fin 2).rev = 0 := rfl
  rw [h1]
  change 𝟙 (X _⦋1⦌) ≫ (𝟙 (X _⦋1⦌) ≫ 𝟙 (X _⦋1⦌)) ≫ (𝟙 (X _⦋1⦌) ≫ X.δ 0 ≫ 𝟙 (X _⦋0⦌)) ≫
    𝟙 (X _⦋0⦌) = X.δ 0
  simp

/-- The inverse morphism `(finalDecalagePiZeroIso X).inv` is
`X.σ 0 ≫ ((finalDecalage C).obj X).toPiZero`. -/
@[simp]
theorem finalDecalagePiZeroIso_inv [HasReflexiveCoequalizers C] (X : SimplicialObject C) :
    (finalDecalagePiZeroIso X).inv = X.σ 0 ≫ ((finalDecalage C).obj X).toPiZero := by
  have h : (X.σ 0 ≫ ((finalDecalage C).obj X).toPiZero) ≫ (finalDecalagePiZeroIso X).hom =
      𝟙 (X _⦋0⦌) :=
    (Category.assoc _ _ _).trans
      ((congrArg (X.σ 0 ≫ ·) (toPiZero_finalDecalagePiZeroIso_hom X)).trans
        (X.δ_comp_σ_self (i := (0 : Fin 1))))
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ (finalDecalagePiZeroIso X).inv) h.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (finalDecalagePiZeroIso X).hom_inv_id).trans (Category.comp_id _))))

end InvariantsAndDecalage

end CategoryTheory.SimplicialObject

namespace SSet

open CategoryTheory.SimplicialObject

/-- The monotone threshold `(n + 1)`-simplex of `Δ[1]` sending `k ≤ i.castSucc` to `0` and
`k > i.castSucc` to `1`. -/
def stdSimplexThreshold {n : ℕ} (i : Fin (n + 1)) : (Δ[1] : SSet.{u}) _⦋n + 1⦌ :=
  SSet.stdSimplex.objMk
    { toFun k := if k ≤ i.castSucc then 0 else 1
      monotone' a b hab := by
        dsimp
        split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.zero_le 1
        · exact absurd (hab.trans hb) ha
        · exact le_rfl }

/-- Vertex evaluation formula for `SSet.stdSimplexThreshold i`. -/
@[simp, grind =]
theorem stdSimplexThreshold_apply {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    stdSimplexThreshold.{u} i k = if k ≤ i.castSucc then 0 else 1 := rfl

/-- Explicit combinatorial simplicial homotopy from vertex `0` (`stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]`) to
vertex `1` (`stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]`) sending every `n`-simplex of `Δ[0]` at index
`i : Fin (n + 1)` to `stdSimplexThreshold i`. -/
def stdSimplexVertexHomotopy :
    CategoryTheory.SimplicialObject.Homotopy
      (SSet.stdSimplex.δ (n := 0) (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.stdSimplex.δ (n := 0) (0 : Fin 2)) where
  h i := TypeCat.ofHom fun _ ↦ stdSimplexThreshold.{u} i
  h_zero_comp_δ_zero n := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ SSet.stdSimplex.ext _ _ fun k ↦ ?_
    change (Δ[1] : SSet.{u}).δ 0 (stdSimplexThreshold.{u} 0) k =
      ((SSet.stdSimplex.δ (n := 0) (0 : Fin 2)).app (Opposite.op ⦋n⦌) x) k
    rw [SSet.stdSimplex.δ_apply, stdSimplexThreshold_apply.{u}, SSet.stdSimplex.δ_zero_eq_const]
    have hk : ¬ ((0 : Fin (n + 2)).succAbove k ≤ (0 : Fin (n + 1)).castSucc) := by simp
    simp only [hk, ↓reduceIte]; rfl
  h_last_comp_δ_last n := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ SSet.stdSimplex.ext _ _ fun k ↦ ?_
    change (Δ[1] : SSet.{u}).δ (Fin.last (n + 1)) (stdSimplexThreshold.{u} (Fin.last n)) k =
      ((SSet.stdSimplex.δ (n := 0) (1 : Fin 2)).app (Opposite.op ⦋n⦌) x) k
    rw [SSet.stdSimplex.δ_apply, stdSimplexThreshold_apply.{u}, SSet.stdSimplex.δ_one_eq_const]
    have hk : (Fin.last (n + 1)).succAbove k ≤ (Fin.last n).castSucc := by
      rw [Fin.succAbove_last, Fin.castSucc_le_castSucc_iff]; exact Fin.le_last k
    simp only [hk, ↓reduceIte]; rfl
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := by
    refine ConcreteCategory.hom_ext _ _ fun _ ↦ SSet.stdSimplex.ext _ _ fun k ↦ ?_
    change (Δ[1] : SSet.{u}).δ i.castSucc (stdSimplexThreshold.{u} j.succ) k =
      stdSimplexThreshold.{u} j k
    rw [SSet.stdSimplex.δ_apply, stdSimplexThreshold_apply.{u}, stdSimplexThreshold_apply.{u}]
    have hiff : i.castSucc.succAbove k ≤ j.succ.castSucc ↔ k ≤ j.castSucc := by
      by_cases hk : k.castSucc < i.castSucc
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk]
        simp only [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hk hij ⊢
        omega
      · rw [not_lt] at hk; rw [Fin.succAbove_of_le_castSucc _ _ hk]
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]; omega
    simp only [hiff]
  h_succ_comp_δ_castSucc_succ {n} j := by
    refine ConcreteCategory.hom_ext _ _ fun _ ↦ SSet.stdSimplex.ext _ _ fun k ↦ ?_
    change (Δ[1] : SSet.{u}).δ j.castSucc.succ (stdSimplexThreshold.{u} j.succ) k =
      (Δ[1] : SSet.{u}).δ j.castSucc.succ (stdSimplexThreshold.{u} j.castSucc) k
    rw [SSet.stdSimplex.δ_apply, SSet.stdSimplex.δ_apply, stdSimplexThreshold_apply.{u},
      stdSimplexThreshold_apply.{u}]
    have hiff :
        j.castSucc.succ.succAbove k ≤ j.succ.castSucc ↔
          j.castSucc.succ.succAbove k ≤ j.castSucc.castSucc := by
      by_cases hk : k.castSucc < j.castSucc.succ
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk]
        simp only [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hk ⊢
        omega
      · rw [not_lt] at hk; rw [Fin.succAbove_of_le_castSucc _ _ hk]
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hk ⊢; omega
    simp only [hiff]
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := by
    refine ConcreteCategory.hom_ext _ _ fun _ ↦ SSet.stdSimplex.ext _ _ fun k ↦ ?_
    change (Δ[1] : SSet.{u}).δ i.succ (stdSimplexThreshold.{u} j.castSucc) k =
      stdSimplexThreshold.{u} j k
    rw [SSet.stdSimplex.δ_apply, stdSimplexThreshold_apply.{u}, stdSimplexThreshold_apply.{u}]
    have hiff : i.succ.succAbove k ≤ j.castSucc.castSucc ↔ k ≤ j.castSucc := by
      by_cases hk : k.castSucc < i.succ
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk]; exact Fin.castSucc_le_castSucc_iff
      · rw [not_lt] at hk; rw [Fin.succAbove_of_le_castSucc _ _ hk]
        simp only [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hk hji ⊢
        omega
    simp only [hiff]
  h_comp_σ_castSucc_of_le {n} i j hij := by
    refine ConcreteCategory.hom_ext _ _ fun _ ↦ SSet.stdSimplex.ext _ _ fun k ↦ ?_
    change (Δ[1] : SSet.{u}).σ i.castSucc (stdSimplexThreshold.{u} j) k =
      stdSimplexThreshold.{u} j.succ k
    rw [SSet.stdSimplex.σ_apply, stdSimplexThreshold_apply.{u}, stdSimplexThreshold_apply.{u}]
    have hiff : i.castSucc.predAbove k ≤ j.castSucc ↔ k ≤ j.succ.castSucc := by
      by_cases hk : k ≤ i.castSucc.castSucc
      · rw [Fin.predAbove_of_le_castSucc _ _ hk]
        obtain ⟨m, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
        · simp only [Fin.castPred_castSucc, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
            at hk hij ⊢
          omega
        · exact absurd hk (not_le_of_gt (Fin.castSucc_lt_last i.castSucc))
      · rw [not_le] at hk; rw [Fin.predAbove_of_castSucc_lt _ _ hk]
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hk)
        simp only [Fin.pred_succ, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]; omega
    simp only [hiff]
  h_comp_σ_succ_of_lt {n} i j hji := by
    refine ConcreteCategory.hom_ext _ _ fun _ ↦ SSet.stdSimplex.ext _ _ fun k ↦ ?_
    change (Δ[1] : SSet.{u}).σ i.succ (stdSimplexThreshold.{u} j) k =
      stdSimplexThreshold.{u} j.castSucc k
    rw [SSet.stdSimplex.σ_apply, stdSimplexThreshold_apply.{u}, stdSimplexThreshold_apply.{u}]
    have hiff : i.succ.predAbove k ≤ j.castSucc ↔ k ≤ j.castSucc.castSucc := by
      by_cases hk : k ≤ i.succ.castSucc
      · rw [Fin.predAbove_of_le_castSucc _ _ hk]
        obtain ⟨m, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
        · simp only [Fin.castPred_castSucc, Fin.castSucc_le_castSucc_iff]
        · exact absurd hk (not_le_of_gt (Fin.castSucc_lt_last i.succ))
      · rw [not_le] at hk; rw [Fin.predAbove_of_castSucc_lt _ _ hk]
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hk)
        simp only [Fin.pred_succ, Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_castSucc,
          Fin.val_succ] at hk hji ⊢
        omega
    simp only [hiff]

/-- Pointwise formula for the `i`-th homotopy operator of `stdSimplexVertexHomotopy`. -/
@[simp, grind =]
theorem stdSimplexVertexHomotopy_h_apply {n : ℕ} (i : Fin (n + 1)) (x : (Δ[0] : SSet.{u}) _⦋n⦌)
    (k : Fin (n + 2)) :
    (stdSimplexVertexHomotopy.h i x) k = if k ≤ i.castSucc then 0 else 1 := rfl

/-- Combinatorial simplicial homotopy in `SSet` is **not** symmetric: there is no simplicial
homotopy from vertex `1` (`stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]`) to vertex `0` (`stdSimplex.δ 1`),
because evaluating `H.h 0` on `𝟙 ⦋0⦌` would produce a monotone edge `⦋1⦌ ⟶ ⦋1⦌` from `1` to `0`. -/
theorem isEmpty_stdSimplexVertexHomotopy_symm :
    IsEmpty
      (CategoryTheory.SimplicialObject.Homotopy
        (SSet.stdSimplex.δ (n := 0) (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (SSet.stdSimplex.δ (n := 0) (1 : Fin 2))) := by
  refine ⟨fun H ↦ ?_⟩
  let x₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := H.h (0 : Fin 1) x₀
  have he₁ : e 1 = 0 := by
    have h0 := DFunLike.congr_fun (ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero 0) x₀) 0
    rw [CategoryTheory.comp_apply, SSet.stdSimplex.δ_apply] at h0
    have hr₁ : ((SSet.stdSimplex.δ (n := 0) (1 : Fin 2)).app (Opposite.op ⦋0⦌) x₀) 0 = 0 := by
      rw [SSet.stdSimplex.δ_one_eq_const]; rfl
    exact h0.trans hr₁
  have he₀ : e 0 = 1 := by
    have h1 := DFunLike.congr_fun (ConcreteCategory.congr_hom (H.h_last_comp_δ_last 0) x₀) 0
    rw [CategoryTheory.comp_apply, SSet.stdSimplex.δ_apply] at h1
    have hr₀ : ((SSet.stdSimplex.δ (n := 0) (0 : Fin 2)).app (Opposite.op ⦋0⦌) x₀) 0 = 1 := by
      rw [SSet.stdSimplex.δ_zero_eq_const]; rfl
    exact h1.trans hr₀
  have hmono : e 0 ≤ e 1 := SSet.stdSimplex.monotone_apply e (Fin.zero_le 1)
  rw [he₀, he₁] at hmono
  exact absurd hmono (by decide)

/-- The constant simplicial set on `PUnit` is canonically isomorphic to the standard `0`-simplex
`Δ[0]`. -/
def constPUnitIsoStdSimplexZero :
    (CategoryTheory.SimplicialObject.const (Type u)).obj PUnit.{u + 1} ≅ (Δ[0] : SSet.{u}) :=
  NatIso.ofComponents
    (fun m ↦
      { hom := TypeCat.ofHom fun _ ↦ SSet.stdSimplex.const 0 0 m
        inv := TypeCat.ofHom fun _ ↦ PUnit.unit
        hom_inv_id := rfl
        inv_hom_id := by
          rcases m with ⟨⟨d⟩⟩
          exact ConcreteCategory.hom_ext _ _ fun _ ↦
            SSet.stdSimplex.ext (n := 0) _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm })
    (fun {m₁ m₂} _ ↦ by
      rcases m₂ with ⟨⟨d⟩⟩
      exact ConcreteCategory.hom_ext _ _ fun _ ↦
        SSet.stdSimplex.ext (n := 0) _ _ fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)

/-- The forward component of `constPUnitIsoStdSimplexZero` at `m` sends every element to
`stdSimplex.const 0 0 m`. -/
@[simp]
theorem constPUnitIsoStdSimplexZero_hom_app_apply (m : SimplexCategoryᵒᵖ) (x : PUnit.{u + 1}) :
    dsimp% (constPUnitIsoStdSimplexZero.hom.app m) x = SSet.stdSimplex.const 0 0 m := rfl

/-- The inverse component of `constPUnitIsoStdSimplexZero` at `m` sends every simplex to
`PUnit.unit`. -/
@[simp]
theorem constPUnitIsoStdSimplexZero_inv_app_apply (m : SimplexCategoryᵒᵖ)
    (x : (Δ[0] : SSet.{u}).obj m) :
    dsimp% (constPUnitIsoStdSimplexZero.inv.app m) x = PUnit.unit := rfl

/-- The constant simplicial set on a chosen terminal object in `Type u` is canonically isomorphic
to the standard `0`-simplex `Δ[0]`. -/
noncomputable def constTerminalIsoStdSimplexZero :
    (CategoryTheory.SimplicialObject.const (Type u)).obj (Limits.terminal (Type u)) ≅
      (Δ[0] : SSet.{u}) :=
  (CategoryTheory.SimplicialObject.const (Type u)).mapIso
      { hom := TypeCat.ofHom fun _ ↦ PUnit.unit
        inv := Limits.terminal.from PUnit.{u + 1}
        hom_inv_id := Limits.terminal.hom_ext _ _
        inv_hom_id := rfl } ≪≫
    constPUnitIsoStdSimplexZero

/-- Every standard `n`-simplex `Δ[n]` is simplicially homotopy equivalent to `Δ[0]` via the
canonical extra degeneracy on `SSet.Augmented.stdSimplex.obj ⦋n⦌`. -/
noncomputable def stdSimplexHomotopyEquivZero (n : ℕ) :
    CategoryTheory.SimplicialObject.HomotopyEquiv (Δ[n] : SSet.{u}) Δ[0] :=
  (SSet.Augmented.StandardSimplex.extraDegeneracy ⦋n⦌).simplicialHomotopyEquiv.transIso
    constTerminalIsoStdSimplexZero

/-- The `0`-simplices of `Δ[1]` form a `[Nontrivial]` type with two distinct vertices `0` and `1`.
-/
instance instNontrivialStdSimplexOneZero : Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) :=
  (SSet.stdSimplex.obj₀Equiv (n := 1)).nontrivial

/-- Separation witness between isomorphism and simplicial homotopy equivalence: although `Δ[1]` is
simplicially homotopy equivalent to `Δ[0]` (`stdSimplexHomotopyEquivZero 1`), `Δ[1]` and `Δ[0]` are
**not** isomorphic (`2` vertices vs `1` vertex in degree `0`). -/
theorem isEmpty_stdSimplex_one_iso_zero :
    IsEmpty ((Δ[1] : SSet.{0}) ≅ Δ[0]) := by
  refine ⟨fun e ↦ ?_⟩
  let φ : Fin 2 ≃ Fin 1 :=
    SSet.stdSimplex.obj₀Equiv.symm.trans
      ((Iso.toEquiv (e.app (Opposite.op ⦋0⦌))).trans SSet.stdSimplex.obj₀Equiv)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact h01 (φ.injective (Subsingleton.elim (φ 0) (φ 1)))

/-- Separation witness via `piZero`: the constant simplicial sets on `Bool` (`2` connected
components) and `PUnit` (`1` connected component) are **not** simplicially homotopy equivalent. -/
theorem isEmpty_const_bool_homotopyEquiv_const_punit :
    IsEmpty
      (CategoryTheory.SimplicialObject.HomotopyEquiv
        ((CategoryTheory.SimplicialObject.const (Type 0)).obj Bool)
        ((CategoryTheory.SimplicialObject.const (Type 0)).obj PUnit)) := by
  refine ⟨fun e ↦ ?_⟩
  let iso : Bool ≅ PUnit :=
    ((constCompPiZeroIso (Type 0)).app Bool).symm ≪≫
      e.piZeroIso ≪≫
      (constCompPiZeroIso (Type 0)).app PUnit
  let φ : Bool ≃ PUnit := Iso.toEquiv iso
  exact Bool.false_ne_true (φ.injective (Subsingleton.elim (φ false) (φ true)))

end SSet
