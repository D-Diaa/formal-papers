/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Semisimple.Wedderburn.Uniqueness

/-!
# Schur's Lemma, Jacobson Density, and the Artin--Wedderburn Theorem

This module provides a unified, universe-polymorphic interface to the classical structure theory
of simple modules, simple Artinian rings, and semisimple rings, built entirely on standard Lean
axioms and canonical Mathlib and TauCeti carriers.

## Main results

### Schur's Lemma
* `RingTheory.ArtinCleanPI.schur_endomorphism_bijective_of_ne_zero`: every nonzero module
  homomorphism between simple modules is bijective.
* `RingTheory.ArtinCleanPI.schur_endomorphism_isUnit_of_ne_zero`: every nonzero endomorphism
  of a simple module is a unit.
* `RingTheory.ArtinCleanPI.schur_endomorphism_isDivisionRing`: the endomorphism ring of a simple
  module admits a division ring structure.
* `RingTheory.ArtinCleanPI.schurEndomorphismAlgEquivSelfOfIsAlgClosed`: over an
  algebraically closed field, the endomorphism algebra of a finite-dimensional simple module is
  isomorphic to the base field.

### Jacobson Density and the Double Centralizer Theorem
* `RingTheory.ArtinCleanPI.jacobsonDensity_finset_exists`: any endomorphism commuting with
  `Module.End R M` agrees with multiplication by a single ring element on any finite subset of a
  semisimple module `M`.
* `RingTheory.ArtinCleanPI.jacobsonDensity_finiteTuple_exists`: for a simple module `M`, any
  finite tuple linearly independent over `Module.End R M` can be mapped to an arbitrary target
  tuple by a single element of `R`.
* `RingTheory.ArtinCleanPI.jacobsonDensity_doubleCentralizer_bijective`,
  `RingTheory.ArtinCleanPI.jacobsonDensity_doubleCentralizer_bijective_of_isSimpleRing`, and
  `RingTheory.ArtinCleanPI.jacobsonDensityRingEquivDoubleCentralizer`: a faithful semisimple
  module (in particular any nontrivial semisimple module over a simple ring) finite over its
  endomorphism ring identifies `R` with its double centralizer.
* `RingTheory.ArtinCleanPI.jacobsonDensity_matrixEquiv_of_finrank`: if a faithful simple
  `R`-module `M` has finite `Module.End R M`-rank `n`, then `R` is isomorphic to
  `Matrix (Fin n) (Fin n) (Module.End R M)ᵐᵒᵖ`.

### Artin--Wedderburn Theorem for Simple Artinian and Semisimple Rings
* `RingTheory.ArtinCleanPI.artinWedderburn_simpleArtinian_matrixEquiv`,
  `RingTheory.ArtinCleanPI.artinWedderburn_simpleArtinian_exists_divisionRing`,
  `RingTheory.ArtinCleanPI.matrix_divisionRing_isSimple_isArtinian`,
  `RingTheory.ArtinCleanPI.artinWedderburn_simpleArtinian_iff`,
  `RingTheory.ArtinCleanPI.artinWedderburn_simpleArtinian_unique`,
  `RingTheory.ArtinCleanPI.artinWedderburn_simpleArtinian_algEquiv`, and
  `RingTheory.ArtinCleanPI.artinWedderburn_simpleArtinian_algEquiv_of_isAlgClosed`: complete
  existence, characterization, uniqueness, algebra, and split algebra forms for simple Artinian
  rings.
* `RingTheory.ArtinCleanPI.artinWedderburn_semisimple_piMatrixEquiv`,
  `RingTheory.ArtinCleanPI.artinWedderburn_semisimple_iff_piMatrix`,
  `RingTheory.ArtinCleanPI.artinWedderburnSemisimplePresentation`,
  `RingTheory.ArtinCleanPI.artinWedderburnSemisimpleAlgebraPresentation`,
  `RingTheory.ArtinCleanPI.artinWedderburn_blockCount_unique`,
  `RingTheory.ArtinCleanPI.artinWedderburn_blocks_unique`, and
  `RingTheory.ArtinCleanPI.artinWedderburn_algEquiv_piMatrix`: complete existence,
  characterization, presentation, block-uniqueness, and algebra forms for semisimple rings.
* `RingTheory.ArtinCleanPI.artinWedderburn_witness_fin_two_rat` and
  `RingTheory.ArtinCleanPI.artinWedderburn_witness_prod_fin_two_rat`: concrete non-vacuity
  witnesses on `Matrix (Fin 2) (Fin 2) ℚ` and `Matrix (Fin 2) (Fin 2) ℚ × ℚ`.
-/

public section

namespace RingTheory.ArtinCleanPI

universe u v w w'

/-! ### Section 1: Schur's Lemma -/

section Schur

/-- **Schur's lemma (bijectivity form).** Any nonzero `R`-linear map between simple `R`-modules is
bijective: its kernel is a proper submodule of the domain and hence `⊥`, while its range is a
nonzero submodule of the codomain and hence `⊤`. -/
theorem schur_endomorphism_bijective_of_ne_zero {R : Type*} {M N : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [IsSimpleModule R M] [IsSimpleModule R N] {f : M →ₗ[R] N} (hf : f ≠ 0) :
    Function.Bijective f := by
  have hker : LinearMap.ker f = ⊥ := by
    rcases eq_bot_or_eq_top (LinearMap.ker f) with h | h
    · exact h
    · exfalso
      apply hf
      ext x
      have hx : x ∈ LinearMap.ker f := h.symm ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hx
  have hrange : LinearMap.range f = ⊤ := by
    rcases eq_bot_or_eq_top (LinearMap.range f) with h | h
    · exfalso
      apply hf
      ext x
      have hx : f x ∈ LinearMap.range f := LinearMap.mem_range_self f x
      rw [h] at hx
      exact (Submodule.mem_bot R).mp hx
    · exact h
  exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩

/-- **Schur's lemma (unit form).** Every nonzero `R`-linear endomorphism of a simple `R`-module
is a unit in `Module.End R M`. -/
theorem schur_endomorphism_isUnit_of_ne_zero {R : Type*} {M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [IsSimpleModule R M]
    {f : Module.End R M} (hf : f ≠ 0) :
    IsUnit f := by
  have hbij : Function.Bijective f := schur_endomorphism_bijective_of_ne_zero hf
  let e : M ≃ₗ[R] M := LinearEquiv.ofBijective f hbij
  refine ⟨⟨f, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · ext x
    exact e.apply_symm_apply x
  · ext x
    exact e.symm_apply_apply x

/-- **Schur's lemma (division ring form).** The endomorphism ring of a simple `R`-module admits
a `DivisionRing` structure compatible with its canonical `Ring` structure. -/
theorem schur_endomorphism_isDivisionRing (R : Type*) (M : Type*)
    [Ring R] [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    ∃ d : DivisionRing (Module.End R M),
      d.toRing = (inferInstance : Ring (Module.End R M)) := by
  classical
  exact ⟨inferInstance, rfl⟩

/-- **Schur's lemma over an algebraically closed field.** For a finite-dimensional simple module
`S` over a `k`-algebra `A`, where `k` is algebraically closed, the endomorphism algebra
`Module.End A S` is canonically isomorphic as a `k`-algebra to `k`. -/
noncomputable def schurEndomorphismAlgEquivSelfOfIsAlgClosed
    (k : Type*) (A : Type*) (S : Type*)
    [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
    [IsSimpleModule A S] [FiniteDimensional k S] :
    Module.End A S ≃ₐ[k] k :=
  TauCeti.endAlgEquivSelfOfIsSimpleModule

/-- The inverse of `schurEndomorphismAlgEquivSelfOfIsAlgClosed` is the structure map
`algebraMap k (Module.End A S)`. -/
@[simp]
theorem schurEndomorphismAlgEquivSelfOfIsAlgClosed_symm_apply
    (k : Type*) (A : Type*) (S : Type*)
    [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
    [IsSimpleModule A S] [FiniteDimensional k S] (c : k) :
    (schurEndomorphismAlgEquivSelfOfIsAlgClosed k A S).symm c =
      algebraMap k (Module.End A S) c :=
  TauCeti.endAlgEquivSelfOfIsSimpleModule_symm_apply c

/-- The scalar associated to an endomorphism by `schurEndomorphismAlgEquivSelfOfIsAlgClosed`
recovers the action of that endomorphism on every element of `S`. -/
@[simp]
theorem schurEndomorphismAlgEquivSelfOfIsAlgClosed_smul
    (k : Type*) (A : Type*) (S : Type*)
    [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
    [IsSimpleModule A S] [FiniteDimensional k S] (f : Module.End A S) (s : S) :
    schurEndomorphismAlgEquivSelfOfIsAlgClosed k A S f • s = f s :=
  TauCeti.endAlgEquivSelfOfIsSimpleModule_smul f s

end Schur

/-! ### Section 2: Jacobson Density Theorem and Double Centralizer -/

section JacobsonDensity

/-- **Jacobson density theorem (finite-set form).** For a semisimple `R`-module `M`, any
endomorphism `f` in the double centralizer `Module.End (Module.End R M) M` agrees with scalar
multiplication by some single element `r : R` on any finite subset `s` of `M`. -/
theorem jacobsonDensity_finset_exists {R : Type*} {M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [IsSemisimpleModule R M]
    (f : Module.End (Module.End R M) M) (s : Finset M) :
    ∃ r : R, ∀ m ∈ s, f m = r • m :=
  jacobson_density f s

/-- **Jacobson density theorem (finite-tuple form).** For a simple `R`-module `M`, any finite
tuple `v : Fin k → M` linearly independent over `D = Module.End R M` can be carried to an
arbitrary target tuple `w : Fin k → M` by scalar multiplication with a single element `r : R`. -/
theorem jacobsonDensity_finiteTuple_exists {R : Type*} {M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] [IsSimpleModule R M]
    {k : ℕ} {v : Fin k → M} (hv : LinearIndependent (Module.End R M) v)
    (w : Fin k → M) :
    ∃ r : R, ∀ i : Fin k, r • v i = w i :=
  hv.exists_smul_eq w

/-- **Double centralizer theorem (bijectivity form).** If `M` is a faithful semisimple `R`-module
which is finitely generated over `Module.End R M`, then the canonical ring homomorphism
`R → Module.End (Module.End R M) M` is bijective. -/
theorem jacobsonDensity_doubleCentralizer_bijective (R : Type*) (M : Type*)
    [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [FaithfulSMul R M] [Module.Finite (Module.End R M) M] :
    Function.Bijective (Module.toModuleEnd (Module.End R M) M (S := R)) :=
  TauCeti.toModuleEnd_moduleEnd_bijective R M

/-- **Double centralizer theorem over a simple ring.** Any nontrivial semisimple module `M` over
a simple ring `R` is automatically faithful; if `M` is finite over `Module.End R M`, then the
double-centralizer map `R → Module.End (Module.End R M) M` is bijective. -/
theorem jacobsonDensity_doubleCentralizer_bijective_of_isSimpleRing (R : Type*) (M : Type*)
    [Ring R] [AddCommGroup M] [Module R M]
    [IsSimpleRing R] [IsSemisimpleModule R M] [Nontrivial M]
    [Module.Finite (Module.End R M) M] :
    Function.Bijective (Module.toModuleEnd (Module.End R M) M (S := R)) := by
  have : FaithfulSMul R M := TauCeti.faithfulSMul_of_isSimpleRing (R := R) (M := M)
  exact jacobsonDensity_doubleCentralizer_bijective R M

/-- **Double centralizer theorem (ring equivalence form).** A faithful semisimple `R`-module `M`
finite over `Module.End R M` yields a canonical ring isomorphism
`R ≃+* Module.End (Module.End R M) M`. -/
noncomputable def jacobsonDensityRingEquivDoubleCentralizer (R : Type*) (M : Type*)
    [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [FaithfulSMul R M] [Module.Finite (Module.End R M) M] :
    R ≃+* Module.End (Module.End R M) M :=
  TauCeti.ringEquivEndEnd R M

/-- The double centralizer isomorphism acts on `M` by left scalar multiplication. -/
@[simp]
theorem jacobsonDensityRingEquivDoubleCentralizer_apply {R : Type*} {M : Type*}
    [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [FaithfulSMul R M] [Module.Finite (Module.End R M) M]
    (r : R) (m : M) :
    jacobsonDensityRingEquivDoubleCentralizer R M r m = r • m :=
  TauCeti.ringEquivEndEnd_apply r m

/-- The inverse of the double centralizer isomorphism realizes every `Module.End R M`-linear
endomorphism as scalar multiplication by an element of `R`. -/
@[simp]
theorem jacobsonDensityRingEquivDoubleCentralizer_symm_smul {R : Type*} {M : Type*}
    [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [FaithfulSMul R M] [Module.Finite (Module.End R M) M]
    (f : Module.End (Module.End R M) M) (m : M) :
    (jacobsonDensityRingEquivDoubleCentralizer R M).symm f • m = f m :=
  TauCeti.ringEquivEndEnd_symm_smul f m

/-- Helper: given a `D`-basis `Fin n` of a `D`-vector space `M`, `Module.End D M` is ring
isomorphic to `Matrix (Fin n) (Fin n) Dᵐᵒᵖ`. -/
private noncomputable def endEquivMatrixMulOppositeOfBasis {D : Type*} {M : Type*}
    [DivisionRing D] [AddCommGroup M] [Module D M] {n : ℕ}
    (b : Module.Basis (Fin n) D M) :
    Module.End D M ≃+* Matrix (Fin n) (Fin n) Dᵐᵒᵖ :=
  let eCoord : M ≃ₗ[D] (Fin n → D) := b.equivFun
  let eConj : Module.End D M ≃+* Module.End D (Fin n → D) := eCoord.conjRingEquiv
  let eVec : Module.End D (Fin n → D) ≃+* Matrix (Fin n) (Fin n) (Module.End D D) :=
    endVecRingEquivMatrixEnd (Fin n) D D
  let eSelf : Module.End D D ≃+* Dᵐᵒᵖ := (RingEquiv.moduleEndSelf D).symm
  eConj.trans (eVec.trans eSelf.mapMatrix)

/-- **Matrix realization via Jacobson density.** If `M` is a faithful simple `R`-module that is
finite over its division ring of endomorphisms `D = Module.End R M` with `finrank D M = n`, then
`R` is ring isomorphic to `Matrix (Fin n) (Fin n) (Module.End R M)ᵐᵒᵖ`. -/
theorem jacobsonDensity_matrixEquiv_of_finrank (R : Type*) (M : Type*)
    [Ring R] [AddCommGroup M] [Module R M] [IsSimpleModule R M]
    [FaithfulSMul R M] [Module.Finite (Module.End R M) M] {n : ℕ}
    (hn : Module.finrank (Module.End R M) M = n) :
    Nonempty (R ≃+* Matrix (Fin n) (Fin n) (Module.End R M)ᵐᵒᵖ) := by
  classical
  let eDC : R ≃+* Module.End (Module.End R M) M :=
    jacobsonDensityRingEquivDoubleCentralizer R M
  let b : Module.Basis (Fin n) (Module.End R M) M :=
    Module.finBasisOfFinrankEq (Module.End R M) M hn
  exact ⟨eDC.trans (endEquivMatrixMulOppositeOfBasis b)⟩

end JacobsonDensity

/-! ### Section 3: Artin--Wedderburn Theorem for Simple Artinian Rings -/

section SimpleArtinian

/-- **Artin--Wedderburn theorem for simple Artinian rings (endomorphism form).** Every simple
Artinian ring `R` is ring isomorphic to `Matrix (Fin n) (Fin n) (Module.End R I)ᵐᵒᵖ` for some
positive integer `n` and minimal left ideal `I` of `R`. -/
theorem artinWedderburn_simpleArtinian_matrixEquiv (R : Type*)
    [Ring R] [IsSimpleRing R] [IsArtinianRing R] :
    ∃ (n : ℕ) (_ : NeZero n) (I : Ideal R) (_ : IsSimpleModule R I),
      Nonempty (R ≃+* Matrix (Fin n) (Fin n) (Module.End R I)ᵐᵒᵖ) :=
  IsSimpleRing.exists_ringEquiv_matrix_end_mulOpposite R

/-- **Artin--Wedderburn theorem for simple Artinian rings (division ring form).** Every simple
Artinian ring `R` is ring isomorphic to `Matrix (Fin n) (Fin n) D` for some `n > 0` and some
division ring `D` in the same universe as `R`. -/
theorem artinWedderburn_simpleArtinian_exists_divisionRing (R : Type u)
    [Ring R] [IsSimpleRing R] [IsArtinianRing R] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D),
      Nonempty (R ≃+* Matrix (Fin n) (Fin n) D) :=
  IsSimpleRing.exists_ringEquiv_matrix_divisionRing R

/-- **Converse of simple Artin--Wedderburn.** For any division ring `D` and any `n : ℕ` with
`NeZero n`, the matrix ring `Matrix (Fin n) (Fin n) D` is both simple and Artinian. -/
theorem matrix_divisionRing_isSimple_isArtinian (D : Type*) [DivisionRing D]
    (n : ℕ) [NeZero n] :
    IsSimpleRing (Matrix (Fin n) (Fin n) D) ∧ IsArtinianRing (Matrix (Fin n) (Fin n) D) := by
  have hSimple : IsSimpleRing (Matrix (Fin n) (Fin n) D) := inferInstance
  have hSemisimple : IsSemisimpleRing (Matrix (Fin n) (Fin n) D) := inferInstance
  have hArtinian : IsArtinianRing (Matrix (Fin n) (Fin n) D) :=
    (IsSimpleRing.isSemisimpleRing_iff_isArtinianRing (R := Matrix (Fin n) (Fin n) D)).mp
      hSemisimple
  exact ⟨hSimple, hArtinian⟩

/-- **Characterization of simple Artinian rings.** A ring `R` is simple and Artinian if and only
if it is ring isomorphic to `Matrix (Fin n) (Fin n) D` for some positive integer `n` and some
division ring `D`. -/
theorem artinWedderburn_simpleArtinian_iff (R : Type u) [Ring R] :
    (IsSimpleRing R ∧ IsArtinianRing R) ↔
      ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D),
        Nonempty (R ≃+* Matrix (Fin n) (Fin n) D) := by
  constructor
  · rintro ⟨hSimple, hArtinian⟩
    exact artinWedderburn_simpleArtinian_exists_divisionRing R
  · rintro ⟨n, hn, D, hD, ⟨e⟩⟩
    obtain ⟨hSimple, hArtinian⟩ := matrix_divisionRing_isSimple_isArtinian D n
    exact ⟨IsSimpleRing.of_ringEquiv e.symm hSimple, e.symm.isArtinianRing⟩

/-- **Uniqueness of simple Artin--Wedderburn data.** If a ring `R` is isomorphic to both
`Matrix (Fin n) (Fin n) D` and `Matrix (Fin m) (Fin m) E` with `D`, `E` division rings and
`n, m > 0`, then `n = m` and `D` is ring isomorphic to `E`. -/
theorem artinWedderburn_simpleArtinian_unique {R : Type*} [Ring R]
    {D E : Type*} [DivisionRing D] [DivisionRing E]
    {n m : ℕ} [NeZero n]
    (f : R ≃+* Matrix (Fin n) (Fin n) D)
    (g : R ≃+* Matrix (Fin m) (Fin m) E) :
    n = m ∧ Nonempty (D ≃+* E) :=
  TauCeti.wedderburn_data_unique f g

/-- **Artin--Wedderburn theorem for simple Artinian algebras.** Every simple Artinian
`R₀`-algebra `R` is `R₀`-algebra isomorphic to `Matrix (Fin n) (Fin n) D` for some positive
integer `n` and some division `R₀`-algebra `D`. -/
theorem artinWedderburn_simpleArtinian_algEquiv (R₀ : Type*) (R : Type u)
    [CommSemiring R₀] [Ring R] [Algebra R₀ R] [IsSimpleRing R] [IsArtinianRing R] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D) (_ : Algebra R₀ D),
      Nonempty (R ≃ₐ[R₀] Matrix (Fin n) (Fin n) D) :=
  IsSimpleRing.exists_algEquiv_matrix_divisionRing R₀ R

/-- **Split simple Artin--Wedderburn over an algebraically closed field.** Every
finite-dimensional simple algebra `R` over an algebraically closed field `F` is `F`-algebra
isomorphic to `Matrix (Fin n) (Fin n) F` for some positive integer `n`. -/
theorem artinWedderburn_simpleArtinian_algEquiv_of_isAlgClosed (F : Type*) (R : Type*)
    [Field F] [IsAlgClosed F] [Ring R] [Algebra F R]
    [IsSimpleRing R] [FiniteDimensional F R] :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (R ≃ₐ[F] Matrix (Fin n) (Fin n) F) :=
  IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed F R

end SimpleArtinian

/-! ### Section 4: Artin--Wedderburn Theorem for Semisimple Rings and Witnesses -/

section Semisimple

/-- **Artin--Wedderburn theorem for semisimple rings (opposite division ring form).** Every
semisimple ring `R` is ring isomorphic to a finite direct product of matrix rings over opposites
of division rings `D i` (realized canonically as `Module.End R (S i)` for simple left ideals
`S i`). -/
theorem artinWedderburn_semisimple_piMatrixEquiv (R : Type u)
    [Ring R] [IsSemisimpleRing R] :
    ∃ (k : ℕ) (D : Fin k → Type u) (n : Fin k → ℕ) (_ : ∀ i, DivisionRing (D i)),
      (∀ i, NeZero (n i)) ∧
      Nonempty (R ≃+* Π i : Fin k, Matrix (Fin (n i)) (Fin (n i)) (D i)ᵐᵒᵖ) := by
  obtain ⟨k, D, n, hD, hn, ⟨e⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  let eOp :
      (Π i : Fin k, Matrix (Fin (n i)) (Fin (n i)) (D i)) ≃+*
      (Π i : Fin k, Matrix (Fin (n i)) (Fin (n i)) ((D i)ᵐᵒᵖ)ᵐᵒᵖ) :=
    RingEquiv.piCongrRight fun i ↦ (RingEquiv.opOp (D i)).mapMatrix
  exact ⟨k, fun i ↦ (D i)ᵐᵒᵖ, n, fun _ ↦ inferInstance, hn, ⟨e.trans eOp⟩⟩

/-- **Characterization of semisimple rings.** A ring `R` is semisimple if and only if it is ring
isomorphic to a finite direct product of positive-size matrix rings over division rings. -/
theorem artinWedderburn_semisimple_iff_piMatrix (R : Type u) [Ring R] :
    IsSemisimpleRing R ↔
      ∃ (k : ℕ) (D : Fin k → Type u) (n : Fin k → ℕ) (_ : ∀ i, DivisionRing (D i)),
        (∀ i, NeZero (n i)) ∧
        Nonempty (R ≃+* Π i : Fin k, Matrix (Fin (n i)) (Fin (n i)) (D i)) := by
  constructor
  · intro _
    exact IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  · rintro ⟨k, D, n, hD, _, ⟨e⟩⟩
    exact e.symm.isSemisimpleRing

/-- **Canonical Artin--Wedderburn presentation of a semisimple ring.** Packages the block count,
division rings, matrix degrees, and ring equivalence in `TauCeti.WedderburnPresentation`. -/
noncomputable def artinWedderburnSemisimplePresentation (R : Type u)
    [Ring R] [IsSemisimpleRing R] :
    TauCeti.WedderburnPresentation.{u, u} R :=
  IsSemisimpleRing.wedderburnPresentation R

/-- **Canonical Artin--Wedderburn presentation of a semisimple algebra.** Packages the block
count, coefficient division algebras, matrix degrees, and algebra equivalence in
`TauCeti.WedderburnAlgebraPresentation`. -/
noncomputable def artinWedderburnSemisimpleAlgebraPresentation (K : Type v) (A : Type u)
    [CommSemiring K] [Ring A] [Algebra K A] [IsSemisimpleRing A] :
    TauCeti.WedderburnAlgebraPresentation.{u, v, u} K A :=
  IsSemisimpleRing.wedderburnAlgebraPresentation K A

/-- **Uniqueness of the Wedderburn block count.** Any two `TauCeti.WedderburnPresentation`s of
the same ring `R` have the same number of simple matrix blocks. -/
theorem artinWedderburn_blockCount_unique {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R)
    (Q : TauCeti.WedderburnPresentation.{u, w'} R) :
    P.blockCount = Q.blockCount :=
  P.blockCount_eq Q

/-- **Full block uniqueness for Artin--Wedderburn presentations.** Any two
`TauCeti.WedderburnPresentation`s `P` and `Q` of `R` differ only by a permutation of their
blocks, with equal matrix degrees and isomorphic division rings on matched blocks. -/
theorem artinWedderburn_blocks_unique {R : Type u} [Ring R]
    (P : TauCeti.WedderburnPresentation.{u, w} R)
    (Q : TauCeti.WedderburnPresentation.{u, w'} R) :
    ∃ σ : Fin P.blockCount ≃ Fin Q.blockCount,
      ∀ i : Fin P.blockCount,
        P.degree i = Q.degree (σ i) ∧
        Nonempty (P.divisionRing i ≃+* Q.divisionRing (σ i)) := by
  obtain ⟨σ, hσ⟩ := RingEquiv.wedderburn_blocks_unique P.equiv Q.equiv
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨hcard, hdiv⟩ := hσ i
  simp only [Fintype.card_fin] at hcard
  exact ⟨hcard, hdiv⟩

/-- **Artin--Wedderburn theorem for semisimple algebras.** Every semisimple `K`-algebra `A` is
`K`-algebra isomorphic to a finite direct product of positive-size matrix algebras over division
`K`-algebras. -/
theorem artinWedderburn_algEquiv_piMatrix (K : Type v) (A : Type u)
    [CommSemiring K] [Ring A] [Algebra K A] [IsSemisimpleRing A] :
    ∃ (k : ℕ) (D : Fin k → Type u) (n : Fin k → ℕ)
      (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra K (D i)),
      (∀ i, NeZero (n i)) ∧
      Nonempty (A ≃ₐ[K] Π i : Fin k, Matrix (Fin (n i)) (Fin (n i)) (D i)) :=
  IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing K A

/-- Helper: explicit `1`-block Wedderburn presentation of `Matrix (Fin 2) (Fin 2) ℚ`. -/
private def oneBlockMatrixTwoRatPresentation :
    TauCeti.WedderburnPresentation.{0, 0} (Matrix (Fin 2) (Fin 2) ℚ) where
  blockCount := 1
  divisionRing _ := ℚ
  instDivisionRing _ := inferInstance
  degree _ := 2
  instNeZeroDegree _ := inferInstance
  equiv :=
    { toFun := fun A _ ↦ A
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        funext i
        fin_cases i
        rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- **Concrete non-vacuity witness for simple Artinian and semisimple structure.** The matrix
ring `Matrix (Fin 2) (Fin 2) ℚ` is simple, Artinian, and semisimple, and its canonical
Artin--Wedderburn presentation has exactly `1` block. -/
theorem artinWedderburn_witness_fin_two_rat :
    IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
    IsArtinianRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
    IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
    (artinWedderburnSemisimplePresentation (Matrix (Fin 2) (Fin 2) ℚ)).blockCount = 1 := by
  obtain ⟨hSimple, hArtinian⟩ := matrix_divisionRing_isSimple_isArtinian ℚ 2
  have hSemisimple : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance
  have hCount :
      (artinWedderburnSemisimplePresentation (Matrix (Fin 2) (Fin 2) ℚ)).blockCount = 1 :=
    artinWedderburn_blockCount_unique
      (artinWedderburnSemisimplePresentation (Matrix (Fin 2) (Fin 2) ℚ))
      oneBlockMatrixTwoRatPresentation
  exact ⟨hSimple, hArtinian, hSemisimple, hCount⟩

/-- Helper: `1 × 1` matrices over `ℚ` are ring isomorphic to `ℚ`. -/
private def ratRingEquivMatrixOne : ℚ ≃+* Matrix (Fin 1) (Fin 1) ℚ where
  toFun q := Matrix.of fun _ _ ↦ q
  invFun M := M 0 0
  left_inv _ := rfl
  right_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  map_mul' a b := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  map_add' _ _ := rfl

/-- Helper: explicit `2`-block Wedderburn presentation of `Matrix (Fin 2) (Fin 2) ℚ × ℚ`. -/
private def twoBlockProdRatPresentation :
    TauCeti.WedderburnPresentation.{0, 0} (Matrix (Fin 2) (Fin 2) ℚ × ℚ) where
  blockCount := 2
  divisionRing _ := ℚ
  instDivisionRing _ := inferInstance
  degree i := if i = 0 then 2 else 1
  instNeZeroDegree i := by
    fin_cases i <;> exact inferInstance
  equiv :=
    { toFun := fun p i ↦
        match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => ratRingEquivMatrixOne p.2
      invFun := fun f ↦ (f 0, ratRingEquivMatrixOne.symm (f 1))
      left_inv := fun ⟨A, q⟩ ↦ by
        ext <;> simp [ratRingEquivMatrixOne]
      right_inv := fun f ↦ by
        funext i
        fin_cases i
        · rfl
        · exact ratRingEquivMatrixOne.apply_symm_apply (f 1)
      map_mul' := fun p q ↦ by
        funext i
        fin_cases i
        · rfl
        · exact map_mul ratRingEquivMatrixOne p.2 q.2
      map_add' := fun p q ↦ by
        funext i
        fin_cases i
        · rfl
        · exact map_add ratRingEquivMatrixOne p.2 q.2 }

/-- **Concrete multi-block non-vacuity witness.** The product ring `Matrix (Fin 2) (Fin 2) ℚ × ℚ`
is semisimple and its canonical Artin--Wedderburn presentation has exactly `2` blocks. -/
theorem artinWedderburn_witness_prod_fin_two_rat :
    IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ × ℚ) ∧
    (artinWedderburnSemisimplePresentation
      (Matrix (Fin 2) (Fin 2) ℚ × ℚ)).blockCount = 2 := by
  have hSemisimple : IsSemisimpleRing (Matrix (Fin 2) (Fin 2) ℚ × ℚ) := inferInstance
  have hCount :
      (artinWedderburnSemisimplePresentation
        (Matrix (Fin 2) (Fin 2) ℚ × ℚ)).blockCount = 2 :=
    artinWedderburn_blockCount_unique
      (artinWedderburnSemisimplePresentation (Matrix (Fin 2) (Fin 2) ℚ × ℚ))
      twoBlockProdRatPresentation
  exact ⟨hSemisimple, hCount⟩

end Semisimple

end RingTheory.ArtinCleanPI
