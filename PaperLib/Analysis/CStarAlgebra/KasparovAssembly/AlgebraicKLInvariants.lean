/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.ReducedK0.Basic
public import PaperLib.Algebra.KTheory.WhiteheadGroup.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.CategoryTheory.GrothendieckGroup.Split

import PaperLib.Algebra.KTheory.ReducedK0.Augmentation
import PaperLib.Algebra.KTheory.ReducedK0.Prod
import PaperLib.Algebra.KTheory.WhiteheadGroup.Splitting
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Bass Negative $K$-Theory, Hermitian Symmetric $L_0$, and Regular Noetherian Sharpness

This module provides canonical algebraic $K$- and $L$-theory invariants (under standard Lean axioms)
used to formulate the Farrell--Jones conjecture predicates and regular Noetherian vanishing results.

## Main definitions & results

* Ring anti-involutions & group-ring involutions: `IsRingInvolution`, `groupRingInvolution`,
  `isRingInvolution_groupRingInvolution`, `groupRingInvolution_mapDomain`,
  `isRingInvolution_of_commRing`.
* **Bass negative algebraic $K$-theory**: `negToLaurent`, `BassNegativeK`, `BassNegativeK.map`,
  `BassNegativeK.map_id`, `BassNegativeK.map_comp`.
* **Hermitian symmetric $L_0$ & quadratic $L_0^h$**: `NonsingularHermitianForm`, `HermitianL0`,
  `HermitianL0.of`, `HermitianL0.map`, `HermitianL0.rankModTwo`, `nontrivial_hermitianL0`,
  `subsingleton_hermitianL0_of_subsingleton`, `hermitianL0_int_one_add_neg_one`,
  `NonsingularQuadraticForm`, `QuadraticL0`, `QuadraticL0.of`, `QuadraticL0.map`,
  `QuadraticL0.toHermitianL0`, `nontrivial_quadraticL0_of_isUnit_two`,
  `subsingleton_quadraticL0_of_subsingleton`.
* **Regular Noetherian rings & $K$-theory sharpness**: `IsRegularNoetherianRing`,
  `isRegularNoetherianRing_int`, `isRegularNoetherianRing_of_field`,
  `not_isRegularNoetherianRing_zmod_four`, `subsingleton_whiteheadGroup_punit`,
  `subsingleton_reducedProjectiveK0_int`, `not_subsingleton_reducedProjectiveK0_int_prod`,
  `not_subsingleton_whiteheadGroup_zmod_five`.
* **Additive crossed-product categories**: `AdditiveCrossedProduct`,
  `AdditiveCrossedProduct.KaroubiK0`, `AdditiveCrossedProduct.karoubiInclK0Hom`.

## References

* H. Bass, *Algebraic K-Theory*, W. A. Benjamin, New York, 1968.
* C. T. C. Wall, *Surgery on Compact Manifolds*, 2nd ed., AMS, 1999, `doi:10.1090/surv/069`.
* A. A. Ranicki, *Algebraic L-Theory and Topological Manifolds*, Cambridge Univ. Press, 1992.
* J. F. Davis and W. Lück, *Spaces over a category and assembly maps in isomorphism conjectures in
  K- and L-theory*, K-Theory **15** (1998), 201--252, `doi:10.1023/a:1007784106877`.
* A. Bartels and H. Reich, *Coefficients for the Farrell-Jones conjecture*, Adv. Math. **209**
  (2007), 337--362, `doi:10.1016/j.aim.2006.05.005`.

## Tags

Bass negative K-theory, Hermitian L0, quadratic L0, regular Noetherian ring, crossed product
-/

public section

open CategoryTheory TauCeti

namespace PaperLib

namespace AlgebraicKLInvariants

universe u

section RingInvolution

/-- A ring homomorphism `ι : R →+* Rᵐᵒᵖ` is a **ring anti-involution** if applying
`r ↦ MulOpposite.unop (ι r)` twice is the identity on `R`. -/
def IsRingInvolution {R : Type u} [Ring R] (ι : R →+* Rᵐᵒᵖ) : Prop :=
  ∀ r : R, MulOpposite.unop (ι (MulOpposite.unop (ι r))) = r

/-- Definitional characterization of `PaperLib.AlgebraicKLInvariants.IsRingInvolution`. -/
@[grind =]
theorem isRingInvolution_iff {R : Type u} [Ring R] (ι : R →+* Rᵐᵒᵖ) :
    IsRingInvolution ι ↔ ∀ r : R, MulOpposite.unop (ι (MulOpposite.unop (ι r))) = r :=
  Iff.rfl

/-- Canonical involution on a group ring `R[G]` induced by a ring homomorphism `ι : R →+* Rᵐᵒᵖ`,
sending `r · g` to `op (unop (ι r) · g⁻¹)`. -/
noncomputable def groupRingInvolution (G : Type u) [Group G] {R : Type u} [Ring R]
    (ι : R →+* Rᵐᵒᵖ) : MonoidAlgebra R G →+* (MonoidAlgebra R G)ᵐᵒᵖ :=
  MonoidAlgebra.liftNCRingHom
    ((MonoidAlgebra.singleOneRingHom (R := R) (M := G)).op.comp ι)
    { toFun := fun g ↦ MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : R))
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun g h ↦ by
        rw [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, mul_inv_rev, mul_one] }
    fun r g ↦ by
      change Commute (MulOpposite.op (MonoidAlgebra.single (1 : G) (MulOpposite.unop (ι r))))
        (MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : R)))
      rw [Commute, SemiconjBy, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, mul_one, one_mul, mul_one]

/-- Defining equation of `PaperLib.AlgebraicKLInvariants.groupRingInvolution` on a monomial
`MonoidAlgebra.single g r`. -/
@[simp, grind =]
theorem groupRingInvolution_single (G : Type u) [Group G] {R : Type u} [Ring R]
    (ι : R →+* Rᵐᵒᵖ) (g : G) (r : R) :
    groupRingInvolution G ι (MonoidAlgebra.single g r) =
      MulOpposite.op (MonoidAlgebra.single g⁻¹ (MulOpposite.unop (ι r))) := by
  change MonoidAlgebra.liftNCRingHom _ _ _ (MonoidAlgebra.single g r) = _
  rw [MonoidAlgebra.liftNCRingHom_single]
  change MulOpposite.op (MonoidAlgebra.single (1 : G) (MulOpposite.unop (ι r))) *
      MulOpposite.op (MonoidAlgebra.single g⁻¹ (1 : R)) = _
  rw [← MulOpposite.op_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul]

/-- The group-ring involution induced by a ring anti-involution is again a ring anti-involution. -/
theorem isRingInvolution_groupRingInvolution (G : Type u) [Group G] {R : Type u} [Ring R]
    {ι : R →+* Rᵐᵒᵖ} (hι : IsRingInvolution ι) :
    IsRingInvolution (groupRingInvolution G ι) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, MulOpposite.unop_add, map_add, MulOpposite.unop_add, ha, hb]
  | single g r => simp [hι r]

/-- Subgroup inclusions `R[H] →+* R[G]` intertwine the induced group-ring involutions. -/
theorem groupRingInvolution_mapDomain {G R : Type u} [Group G] [Ring R]
    (ι : R →+* Rᵐᵒᵖ) (H : Subgroup G) (x : MonoidAlgebra R H) :
    MulOpposite.unop (groupRingInvolution G ι (MonoidAlgebra.mapDomainRingHom R H.subtype x)) =
      MonoidAlgebra.mapDomainRingHom R H.subtype
        (MulOpposite.unop (groupRingInvolution H ι x)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, MulOpposite.unop_add, ha, hb, map_add, MulOpposite.unop_add, map_add]
  | single h r =>
    simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- On any commutative ring `R`, `MulOpposite.op` defines a canonical ring anti-involution. -/
theorem isRingInvolution_of_commRing (R : Type u) [CommRing R] :
    IsRingInvolution ((RingHom.id R).toOpposite fun _ _ ↦ Commute.all _ _) :=
  fun _ ↦ rfl

end RingInvolution

section BassNegativeKTheory

/-- The negative-polynomial embedding `R[X] →+* R[T;T⁻¹]` sending `X ↦ T⁻¹` (for any unital
ring `R`, not necessarily commutative). -/
noncomputable def negToLaurent (R : Type u) [Ring R] : Polynomial R →+* LaurentPolynomial R :=
  AddMonoidAlgebra.mapDomainRingHom R
    ⟨⟨fun n : ℕ ↦ -(n : ℤ), by simp⟩, fun a b ↦ by dsimp; omega⟩

/-- Naturality of `Polynomial.toLaurent` under ring homomorphisms. -/
theorem mapRingHom_comp_toLaurent {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    (AddMonoidAlgebra.mapRingHom ℤ φ).comp (Polynomial.toLaurent (R := A)) =
      (Polynomial.toLaurent (R := B)).comp (Polynomial.mapRingHom φ) := by
  apply Polynomial.ringHom_ext
  · intro a
    change AddMonoidAlgebra.mapRingHom ℤ φ (Polynomial.toLaurent (Polynomial.C a)) =
      Polynomial.toLaurent (Polynomial.map φ (Polynomial.C a))
    rw [Polynomial.map_C, Polynomial.toLaurent_C, Polynomial.toLaurent_C]
    exact AddMonoidAlgebra.mapRingHom_single φ (0 : ℤ) a
  · change AddMonoidAlgebra.mapRingHom ℤ φ (Polynomial.toLaurent Polynomial.X) =
      Polynomial.toLaurent (Polynomial.map φ Polynomial.X)
    rw [Polynomial.map_X, Polynomial.toLaurent_X, Polynomial.toLaurent_X]
    change AddMonoidAlgebra.mapRingHom ℤ φ (AddMonoidAlgebra.single (1 : ℤ) (1 : A)) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : B)
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]

/-- Naturality of `PaperLib.AlgebraicKLInvariants.negToLaurent` under ring homomorphisms. -/
theorem mapRingHom_comp_negToLaurent {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    (AddMonoidAlgebra.mapRingHom ℤ φ).comp (negToLaurent A) =
      (negToLaurent B).comp (Polynomial.mapRingHom φ) := by
  have hC {R : Type u} [Ring R] (r : R) :
      negToLaurent R (Polynomial.C r) = AddMonoidAlgebra.single (0 : ℤ) r := by
    rw [← Polynomial.monomial_zero_left]
    simp [negToLaurent, Polynomial.monomial, -LaurentPolynomial.single_eq_C_mul_T]
  have hX (R : Type u) [Ring R] :
      negToLaurent R Polynomial.X = AddMonoidAlgebra.single (-1 : ℤ) (1 : R) := by
    rw [show (Polynomial.X : Polynomial R) = Polynomial.monomial 1 1 by
      simp [← Polynomial.C_mul_X_pow_eq_monomial]]
    simp [negToLaurent, Polynomial.monomial, -LaurentPolynomial.single_eq_C_mul_T]
  apply Polynomial.ringHom_ext
  · intro a
    change AddMonoidAlgebra.mapRingHom ℤ φ (negToLaurent A (Polynomial.C a)) =
      negToLaurent B (Polynomial.map φ (Polynomial.C a))
    rw [Polynomial.map_C, hC, hC, AddMonoidAlgebra.mapRingHom_single]
  · change AddMonoidAlgebra.mapRingHom ℤ φ (negToLaurent A Polynomial.X) =
      negToLaurent B (Polynomial.map φ Polynomial.X)
    rw [Polynomial.map_X, hX, hX, AddMonoidAlgebra.mapRingHom_single, map_one]

/-- Functor from unital rings to `AddCommGrpCat.{u}` used to iterate Bass's contracting functor
$L F(R) = \mathrm{coker}(F(R[t]) \oplus F(R[t^{-1}]) \to F(R[t, t^{-1}]))$. -/
structure BassRingFunctor : Type (u + 1) where
  /-- Value on a unital ring `R`. -/
  obj : (R : Type u) → [Ring R] → AddCommGrpCat.{u}
  /-- Induced additive homomorphism on a ring homomorphism `f : R →+* S`. -/
  map : ∀ {R S : Type u} [Ring R] [Ring S], (R →+* S) → (obj R →+ obj S)
  /-- Identity preservation. -/
  map_id : ∀ (R : Type u) [Ring R], map (RingHom.id R) = AddMonoidHom.id (obj R)
  /-- Composition preservation. -/
  map_comp : ∀ {R S T : Type u} [Ring R] [Ring S] [Ring T] (g : S →+* T) (f : R →+* S),
    map (g.comp f) = (map g).comp (map f)

/-- One step of Bass's contracting functor
$L F(R) = \mathrm{coker}(F(R[t]) \oplus F(R[t^{-1}]) \to F(R[t, t^{-1}]))$. -/
noncomputable def bassContractStep (F : BassRingFunctor.{u}) : BassRingFunctor.{u} := by
  let sub (R : Type u) [Ring R] : AddSubgroup (F.obj (LaurentPolynomial R)) :=
    (F.map (Polynomial.toLaurent (R := R))).range ⊔ (F.map (negToLaurent R)).range
  refine
    { obj := fun R _ ↦ AddCommGrpCat.of (F.obj (LaurentPolynomial R) ⧸ sub R)
      map := fun {R S} _ _ f ↦
        QuotientAddGroup.map (sub R) (sub S) (F.map (AddMonoidAlgebra.mapRingHom ℤ f))
          (sup_le ?_ ?_)
      map_id := fun R _ ↦ ?_
      map_comp := fun {R S T} _ _ _ g f ↦ ?_ }
  · rintro _ ⟨x, rfl⟩
    rw [AddSubgroup.mem_comap, ← AddMonoidHom.comp_apply, ← F.map_comp,
      mapRingHom_comp_toLaurent f, F.map_comp, AddMonoidHom.comp_apply]
    exact AddSubgroup.mem_sup_left ⟨F.map (Polynomial.mapRingHom f) x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    rw [AddSubgroup.mem_comap, ← AddMonoidHom.comp_apply, ← F.map_comp,
      mapRingHom_comp_negToLaurent f, F.map_comp, AddMonoidHom.comp_apply]
    exact AddSubgroup.mem_sup_right ⟨F.map (Polynomial.mapRingHom f) x, rfl⟩
  · refine AddMonoidHom.ext fun x ↦ ?_
    induction x using QuotientAddGroup.induction_on with | H y =>
    change QuotientAddGroup.mk (F.map (AddMonoidAlgebra.mapRingHom ℤ (RingHom.id R)) y) =
      QuotientAddGroup.mk y
    rw [AddMonoidAlgebra.mapRingHom_id, F.map_id, AddMonoidHom.id_apply]
  · refine AddMonoidHom.ext fun x ↦ ?_
    induction x using QuotientAddGroup.induction_on with | H y =>
    change QuotientAddGroup.mk (F.map (AddMonoidAlgebra.mapRingHom ℤ (g.comp f)) y) =
      QuotientAddGroup.mk
        (F.map (AddMonoidAlgebra.mapRingHom ℤ g) (F.map (AddMonoidAlgebra.mapRingHom ℤ f) y))
    rw [AddMonoidAlgebra.mapRingHom_comp, F.map_comp, AddMonoidHom.comp_apply]

/-- Iterated Bass negative $K$-theory functor $L^m K_0$. -/
noncomputable def bassNegativeKFunctor : ℕ → BassRingFunctor.{u}
  | 0 =>
    { obj := fun R _ ↦ AddCommGrpCat.of (ExactK0.{u} (finiteProjectiveModulesExactStructure R))
      map := fun f ↦ f.finiteProjectiveModulesK0Extend
      map_id := fun R _ ↦ RingHom.finiteProjectiveModulesK0Extend_id (R := R)
      map_comp := fun g f ↦ RingHom.finiteProjectiveModulesK0Extend_comp f g }
  | m + 1 => bassContractStep (bassNegativeKFunctor m)

/-- **Bass negative algebraic $K$-theory** $K_{-m}(R)$ (`BassNegativeK m R`):
defined inductively via Bass's contracting functor $L$, with $K_0(R) = \mathrm{ExactK}_0(R)$ at
$m = 0$ and
$$K_{-(m+1)}(R) = L(K_{-m})(R) = \mathrm{coker}\bigl(K_{-m}(R[t]) \oplus K_{-m}(R[t^{-1}]) \to
K_{-m}(R[t, t^{-1}])\bigr).$$ -/
noncomputable def BassNegativeK (m : ℕ) (R : Type u) [Ring R] : Type u :=
  (bassNegativeKFunctor.{u} m).obj R

/-- Additive commutative group structure on Bass negative algebraic $K$-theory
`PaperLib.AlgebraicKLInvariants.BassNegativeK m R`. -/
noncomputable instance instAddCommGroupBassNegativeK (m : ℕ) (R : Type u) [Ring R] :
    AddCommGroup (BassNegativeK m R) :=
  inferInstanceAs (AddCommGroup ((bassNegativeKFunctor.{u} m).obj R))

/-- Functorial induced homomorphism `BassNegativeK m R →+ BassNegativeK m S` for `f : R →+* S`. -/
noncomputable def BassNegativeK.map (m : ℕ) {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    BassNegativeK m R →+ BassNegativeK m S :=
  (bassNegativeKFunctor.{u} m).map f

/-- Identity functoriality for `PaperLib.AlgebraicKLInvariants.BassNegativeK.map`. -/
theorem BassNegativeK.map_id (m : ℕ) (R : Type u) [Ring R] :
    BassNegativeK.map m (RingHom.id R) = AddMonoidHom.id (BassNegativeK m R) :=
  (bassNegativeKFunctor.{u} m).map_id R

/-- Composition functoriality for `PaperLib.AlgebraicKLInvariants.BassNegativeK.map`. -/
theorem BassNegativeK.map_comp (m : ℕ) {R S T : Type u} [Ring R] [Ring S] [Ring T]
    (g : S →+* T) (f : R →+* S) :
    BassNegativeK.map m (g.comp f) = (BassNegativeK.map m g).comp (BassNegativeK.map m f) :=
  (bassNegativeKFunctor.{u} m).map_comp g f

end BassNegativeKTheory

section HermitianWittL0

/-- Rectangular entrywise conjugate-transpose `A^*` of an `m × n` matrix over a ring with
anti-involution `ι : R →+* Rᵐᵒᵖ`, defined by `(A^*) i j = unop (ι (A j i))`. -/
def invTransposeRect {R : Type u} [Ring R] (ι : R →+* Rᵐᵒᵖ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ MulOpposite.unop (ι (A j i))

/-- Entrywise conjugate-transpose `A^*` of a square `n × n` matrix over a ring with anti-involution
`ι : R →+* Rᵐᵒᵖ`. -/
abbrev invTranspose {R : Type u} [Ring R] (ι : R →+* Rᵐᵒᵖ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  invTransposeRect ι A

/-- A nonsingular `ι`-Hermitian matrix of rank `n` over `(R, ι)`: a matrix `M ∈ GL_n(R)` with
`invTranspose ι M = M`. -/
structure NonsingularHermitianForm (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) where
  /-- Matrix rank of the free module `R^n`. -/
  rank : ℕ
  /-- The underlying `n × n` matrix over `R`. -/
  mat : Matrix (Fin rank) (Fin rank) R
  /-- Nonsingularity (`mat` is invertible in `Matrix (Fin rank) (Fin rank) R`). -/
  isUnit : IsUnit mat
  /-- `ι`-Hermitian symmetry `invTranspose ι mat = mat`. -/
  hermitian : invTranspose ι mat = mat

private lemma isUnit_fromBlocks_diag {R : Type u} [Ring R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)) := by
  obtain ⟨uA, huA⟩ := hA
  obtain ⟨uB, huB⟩ := hB
  have h1 : Matrix.fromBlocks A 0 0 B *
      Matrix.fromBlocks (↑uA⁻¹ : Matrix _ _ R) 0 0 (↑uB⁻¹ : Matrix _ _ R) = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [← huA, ← huB, Matrix.fromBlocks_one]
  have h2 : Matrix.fromBlocks (↑uA⁻¹ : Matrix _ _ R) 0 0 (↑uB⁻¹ : Matrix _ _ R) *
      Matrix.fromBlocks A 0 0 B = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [← huA, ← huB, Matrix.fromBlocks_one]
  have hu : IsUnit (Matrix.fromBlocks A 0 0 B) :=
    ⟨⟨Matrix.fromBlocks A 0 0 B,
      Matrix.fromBlocks (↑uA⁻¹ : Matrix _ _ R) 0 0 (↑uB⁻¹ : Matrix _ _ R), h1, h2⟩, rfl⟩
  exact hu.map (Matrix.reindexRingEquiv R finSumFinEquiv).toRingHom

/-- Direct sum (block diagonal) of two nonsingular `ι`-Hermitian forms. -/
def NonsingularHermitianForm.directSum {R : Type u} [Ring R] {ι : R →+* Rᵐᵒᵖ}
    (P Q : NonsingularHermitianForm R ι) : NonsingularHermitianForm R ι where
  rank := P.rank + Q.rank
  mat := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.mat 0 0 Q.mat)
  isUnit := isUnit_fromBlocks_diag P.isUnit Q.isUnit
  hermitian := by
    ext i j
    simp only [invTranspose, invTransposeRect, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero, MulOpposite.unop_zero]
    · exact congrFun (congrFun P.hermitian i₁) j₁
    · exact congrFun (congrFun Q.hermitian i₂) j₂

/-- General **metabolic** `ι`-Hermitian form `[[0, 1], [1, B]]` of rank `k + k` over `(R, ι)` for
any `ι`-Hermitian `k × k` block `B`. -/
def NonsingularHermitianForm.metabolic {R : Type u} [Ring R] {ι : R →+* Rᵐᵒᵖ}
    (k : ℕ) (B : Matrix (Fin k) (Fin k) R) (hB : invTranspose ι B = B) :
    NonsingularHermitianForm R ι where
  rank := k + k
  mat := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 1 B)
  isUnit := by
    have h1 : Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) 1 1 B *
        Matrix.fromBlocks (-B) 1 1 0 = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    have h2 : Matrix.fromBlocks (-B) 1 1 (0 : Matrix (Fin k) (Fin k) R) *
        Matrix.fromBlocks 0 1 1 B = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    have hu : IsUnit (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) 1 1 B) :=
      ⟨⟨Matrix.fromBlocks 0 1 1 B, Matrix.fromBlocks (-B) 1 1 0, h1, h2⟩, rfl⟩
    exact hu.map (Matrix.reindexRingEquiv R finSumFinEquiv).toRingHom
  hermitian := by
    ext i j
    simp only [invTranspose, invTransposeRect, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero, MulOpposite.unop_zero]
    · by_cases h : j₂ = i₁
      · subst h; simp
      · simp [h, Ne.symm h]
    · by_cases h : j₁ = i₂
      · subst h; simp
      · simp [h, Ne.symm h]
    · exact congrFun (congrFun hB i₂) j₂

/-- Standard hyperbolic `ι`-Hermitian plane `[[0, 1], [1, 0]]` of rank `2` over `(R, ι)`. -/
def NonsingularHermitianForm.hyperbolicPlane (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) :
    NonsingularHermitianForm R ι :=
  NonsingularHermitianForm.metabolic (ι := ι) 1 0 (by ext i j; simp [invTransposeRect])

/-- Change of rings `f_* : NonsingularHermitianForm R ιR → NonsingularHermitianForm S ιS` along an
involution-preserving ring homomorphism `f : R →+* S`. -/
def NonsingularHermitianForm.map {R S : Type u} [Ring R] [Ring S]
    {ιR : R →+* Rᵐᵒᵖ} {ιS : S →+* Sᵐᵒᵖ} (f : R →+* S)
    (hf : ∀ r : R, MulOpposite.unop (ιS (f r)) = f (MulOpposite.unop (ιR r)))
    (P : NonsingularHermitianForm R ιR) : NonsingularHermitianForm S ιS where
  rank := P.rank
  mat := P.mat.map f
  isUnit := P.isUnit.map (f.mapMatrix (m := Fin P.rank))
  hermitian := by
    ext i j
    simp only [invTranspose, invTransposeRect, Matrix.of_apply, Matrix.map_apply, hf]
    exact congrArg f (congrFun (congrFun P.hermitian i) j)

/-- Generating Witt relations for the **Hermitian symmetric $L_0$-group** `HermitianL0 R ι`:
direct-sum additivity `[P ⊕ Q] = [P] + [Q]`, general rectangular module-isometry congruence
`U^* P U = Q` (`U V = 1`, `V U = 1`, so forms over the zero ring or non-IBN rings are properly
identified across module isomorphisms), and vanishing of all metabolic forms `[[0, 1], [1, B]]`. -/
def hermitianL0RelSubgroup (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) :
    AddSubgroup (FreeAbelianGroup (NonsingularHermitianForm R ι)) :=
  AddSubgroup.closure <|
    ({ x | ∃ P Q : NonsingularHermitianForm R ι,
        x = FreeAbelianGroup.of (P.directSum Q) - FreeAbelianGroup.of P - FreeAbelianGroup.of Q } ∪
      { x | ∃ (P Q : NonsingularHermitianForm R ι)
          (U : Matrix (Fin P.rank) (Fin Q.rank) R) (V : Matrix (Fin Q.rank) (Fin P.rank) R),
          U * V = 1 ∧ V * U = 1 ∧ invTransposeRect ι U * P.mat * U = Q.mat ∧
          x = FreeAbelianGroup.of P - FreeAbelianGroup.of Q } ∪
      { x | ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) R) (hB : invTranspose ι B = B),
        x = FreeAbelianGroup.of (NonsingularHermitianForm.metabolic k B hB) })

/-- **Hermitian symmetric Witt / $L_0$-group** $L_0(R, \iota)$ of a ring with anti-involution
`(R, ι)`: the Grothendieck group of nonsingular `ι`-Hermitian free forms modulo module isometry
and metabolic forms. -/
def HermitianL0 (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) : Type u :=
  FreeAbelianGroup (NonsingularHermitianForm R ι) ⧸ hermitianL0RelSubgroup R ι

/-- Additive commutative group structure on the Hermitian symmetric Witt / $L_0$-group
`PaperLib.AlgebraicKLInvariants.HermitianL0 R ι`. -/
instance instAddCommGroupHermitianL0 (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) :
    AddCommGroup (HermitianL0 R ι) :=
  inferInstanceAs
    (AddCommGroup (FreeAbelianGroup (NonsingularHermitianForm R ι) ⧸ hermitianL0RelSubgroup R ι))

/-- Canonical class `[P] ∈ HermitianL0 R ι` of a nonsingular `ι`-Hermitian form `P`. -/
def HermitianL0.of {R : Type u} [Ring R] {ι : R →+* Rᵐᵒᵖ}
    (P : NonsingularHermitianForm R ι) : HermitianL0 R ι :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

private lemma map_matrix_mul_rect {R S : Type u} [Ring R] [Ring S] (f : R →+* S) {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Functorial induced homomorphism `HermitianL0 R ιR →+ HermitianL0 S ιS` for an
involution-preserving ring homomorphism `f : R →+* S`. -/
noncomputable def HermitianL0.map {R S : Type u} [Ring R] [Ring S]
    {ιR : R →+* Rᵐᵒᵖ} {ιS : S →+* Sᵐᵒᵖ} (f : R →+* S)
    (hf : ∀ r : R, MulOpposite.unop (ιS (f r)) = f (MulOpposite.unop (ιR r))) :
    HermitianL0 R ιR →+ HermitianL0 S ιS :=
  QuotientAddGroup.map (hermitianL0RelSubgroup R ιR) (hermitianL0RelSubgroup S ιS)
    (FreeAbelianGroup.map (NonsingularHermitianForm.map f hf)) <| by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro x ((⟨P, Q, rfl⟩ | ⟨P, Q, U, V, hUV, hVU, hcong, rfl⟩) | ⟨k, B, hB, rfl⟩)
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
      have hds : NonsingularHermitianForm.map f hf (P.directSum Q) =
          (P.map f hf).directSum (Q.map f hf) := by
        cases P; cases Q
        simp only [NonsingularHermitianForm.directSum, NonsingularHermitianForm.map,
          NonsingularHermitianForm.mk.injEq, heq_eq_eq, true_and]
        ext i j
        change f ((Matrix.fromBlocks _ 0 0 _) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
          (Matrix.fromBlocks (Matrix.map _ f) 0 0 (Matrix.map _ f))
            (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
        cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
      simp only [map_sub, FreeAbelianGroup.map_of_apply, hds]
      exact AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P.map f hf, Q.map f hf, rfl⟩))
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
      simp only [map_sub, FreeAbelianGroup.map_of_apply]
      have hUV' : U.map f * V.map f = 1 := by
        rw [← map_matrix_mul_rect, hUV]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have hVU' : V.map f * U.map f = 1 := by
        rw [← map_matrix_mul_rect, hVU]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have hcong' : invTransposeRect ιS (U.map f) * P.mat.map f * U.map f = Q.mat.map f := by
        have hmap_inv : invTransposeRect ιS (U.map f) = (invTransposeRect ιR U).map f := by
          ext i j; simp [invTransposeRect, hf]
        rw [hmap_inv, ← map_matrix_mul_rect, ← map_matrix_mul_rect, hcong]
      exact AddSubgroup.subset_closure (Or.inl (Or.inr
        ⟨P.map f hf, Q.map f hf, U.map f, V.map f, hUV', hVU', hcong', rfl⟩))
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap, FreeAbelianGroup.map_of_apply]
      have hBf : invTranspose ιS (B.map f) = B.map f := by
        ext i j
        simp only [invTranspose, invTransposeRect, Matrix.of_apply, Matrix.map_apply, hf]
        exact congrArg f (congrFun (congrFun hB i) j)
      have hmet : NonsingularHermitianForm.map f hf (NonsingularHermitianForm.metabolic k B hB) =
          NonsingularHermitianForm.metabolic k (B.map f) hBf := by
        dsimp only [NonsingularHermitianForm.map, NonsingularHermitianForm.metabolic]
        congr 1
        ext i j
        change f ((Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) 1 1 B)
            (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
          (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) S) 1 1 (B.map f))
            (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
        rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
          rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero,
            Matrix.map_apply]
        · by_cases h : i₁ = j₂ <;> simp [Matrix.one_apply, h]
        · by_cases h : i₂ = j₁ <;> simp [Matrix.one_apply, h]
      rw [hmet]
      exact AddSubgroup.subset_closure (Or.inr ⟨k, B.map f, hBf, rfl⟩)

/-- Over any ring with invariant basis number (`InvariantBasisNumber R`), mutually inverse
rectangular matrices `U : M_{m,n}(R)` and `V : M_{n,m}(R)` force `m = n` (via left-`R`-linear
row-vector multiplication `v ↦ v ᵥ* U`). -/
private lemma rank_eq_of_rect_inv {R : Type u} [Ring R] [InvariantBasisNumber R] {m n : ℕ}
    (U : Matrix (Fin m) (Fin n) R) (V : Matrix (Fin n) (Fin m) R)
    (hUV : U * V = 1) (hVU : V * U = 1) : m = n := by
  let fU : (Fin m → R) →ₗ[R] (Fin n → R) :=
    { toFun := fun v ↦ Matrix.vecMul v U
      map_add' := fun v w ↦ Matrix.add_vecMul U v w
      map_smul' := fun r v ↦ by
        ext j
        simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_assoc] }
  let fV : (Fin n → R) →ₗ[R] (Fin m → R) :=
    { toFun := fun v ↦ Matrix.vecMul v V
      map_add' := fun v w ↦ Matrix.add_vecMul V v w
      map_smul' := fun r v ↦ by
        ext j
        simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_assoc] }
  let e : (Fin m → R) ≃ₗ[R] (Fin n → R) :=
    LinearEquiv.ofLinearMap fU fV
      (LinearMap.ext fun v ↦ by
        change Matrix.vecMul (Matrix.vecMul v V) U = v
        rw [Matrix.vecMul_vecMul, hVU, Matrix.vecMul_one])
      (LinearMap.ext fun v ↦ by
        change Matrix.vecMul (Matrix.vecMul v U) V = v
        rw [Matrix.vecMul_vecMul, hUV, Matrix.vecMul_one])
  exact InvariantBasisNumber.eq_of_fin_equiv e

/-- Rank parity homomorphism `HermitianL0 R ι →+ ZMod 2` for any ring with invariant basis number
(`InvariantBasisNumber R`, e.g. any nontrivial commutative ring or division ring): module-isometric
forms have equal rank and every metabolic form has even rank `k + k ≡ 0 (mod 2)`. -/
noncomputable def HermitianL0.rankModTwo {R : Type u} [Ring R] [InvariantBasisNumber R]
    (ι : R →+* Rᵐᵒᵖ) : HermitianL0 R ι →+ ZMod 2 :=
  QuotientAddGroup.lift (hermitianL0RelSubgroup R ι)
    (FreeAbelianGroup.lift fun P : NonsingularHermitianForm R ι ↦ (P.rank : ZMod 2)) <| by
    intro x hx
    refine AddSubgroup.closure_induction (p := fun y _ ↦
        FreeAbelianGroup.lift (fun P : NonsingularHermitianForm R ι ↦ (P.rank : ZMod 2)) y = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro y ((⟨P, Q, rfl⟩ | ⟨P, Q, U, V, hUV, hVU, -, rfl⟩) | ⟨k, B, hB, rfl⟩)
      · simp [NonsingularHermitianForm.directSum, Nat.cast_add]
      · simp [rank_eq_of_rect_inv U V hUV hVU]
      · have hlift :
            (FreeAbelianGroup.lift fun P : NonsingularHermitianForm R ι ↦ (P.rank : ZMod 2))
            (FreeAbelianGroup.of (NonsingularHermitianForm.metabolic k B hB)) =
              ((k + k : ℕ) : ZMod 2) := by
          simp [NonsingularHermitianForm.metabolic]
        rw [hlift, Nat.cast_add, ← two_mul]
        change (0 : ZMod 2) * (k : ZMod 2) = 0
        exact zero_mul _
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro a _ ha; rw [map_neg, ha, neg_zero]

/-- Non-triviality witness (under standard Lean axioms): `HermitianL0 R ι` is nontrivial for every
ring `R` with invariant basis number (witnessed by the rank-`1` unit form `[1]`, of odd rank). -/
theorem nontrivial_hermitianL0 (R : Type u) [Ring R] [InvariantBasisNumber R] (ι : R →+* Rᵐᵒᵖ) :
    Nontrivial (HermitianL0 R ι) := by
  let P1 : NonsingularHermitianForm R ι :=
    { rank := 1, mat := 1, isUnit := isUnit_one
      hermitian := by
        ext i j; fin_cases i; fin_cases j; simp [invTranspose, invTransposeRect, Matrix.one_apply] }
  refine ⟨⟨HermitianL0.of P1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (HermitianL0.rankModTwo ι) h
  have hL : HermitianL0.rankModTwo ι (HermitianL0.of P1) = (1 : ZMod 2) := by
    change FreeAbelianGroup.lift (fun P : NonsingularHermitianForm R ι ↦ (P.rank : ZMod 2))
      (FreeAbelianGroup.of P1) = 1; simp [P1]
  rw [hL, map_zero] at h1; exact one_ne_zero h1

/-- Zero-ring boundary witness (under standard Lean axioms): over any `[Subsingleton R]`, every
nonsingular Hermitian form is isometric to the rank-`0` form, so `HermitianL0 R ι` vanishes. -/
theorem subsingleton_hermitianL0_of_subsingleton (R : Type u) [Ring R] [Subsingleton R]
    (ι : R →+* Rᵐᵒᵖ) : Subsingleton (HermitianL0 R ι) := by
  let P0 : NonsingularHermitianForm R ι :=
    { rank := 0, mat := 0
      isUnit := ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
      hermitian := Subsingleton.elim _ _ }
  have hP0_zero : HermitianL0.of P0 = 0 := by
    have hds : P0.directSum P0 = P0 := by
      simp only [NonsingularHermitianForm.directSum, P0]; congr 1; exact Subsingleton.elim _ _
    have hrel : FreeAbelianGroup.of (P0.directSum P0) - FreeAbelianGroup.of P0 -
        FreeAbelianGroup.of P0 ∈ hermitianL0RelSubgroup R ι :=
      AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P0, P0, rfl⟩))
    rw [hds, sub_self, zero_sub] at hrel
    exact (QuotientAddGroup.eq_zero_iff _).mpr (by simpa using neg_mem hrel)
  have hof_zero : ∀ P : NonsingularHermitianForm R ι, HermitianL0.of P = 0 := fun P ↦ by
    have hrel : FreeAbelianGroup.of P - FreeAbelianGroup.of P0 ∈ hermitianL0RelSubgroup R ι :=
      AddSubgroup.subset_closure (Or.inl (Or.inr ⟨P, P0, 0, 0, Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩))
    exact ((QuotientAddGroup.eq).mpr
      (by simpa [sub_eq_add_neg, add_comm] using neg_mem hrel)).trans hP0_zero
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H y =>
  induction y using FreeAbelianGroup.induction_on with
  | zero => rfl
  | of P => exact hof_zero P
  | neg P _ => change -(HermitianL0.of P) = 0; rw [hof_zero P, neg_zero]
  | add a b ha hb =>
    have hmk : (QuotientAddGroup.mk (a + b) : HermitianL0 R ι) =
        (QuotientAddGroup.mk a : HermitianL0 R ι) + (QuotientAddGroup.mk b : HermitianL0 R ι) := rfl
    rw [hmk, ha, hb]; exact add_zero (0 : HermitianL0 R ι)

/-- Metabolic cancellation witness over `ℤ` (under standard Lean axioms): with the identity
anti-involution, `[⟨1⟩] + [⟨-1⟩] = 0` in `HermitianL0 ℤ` (congruent to `[[0, 1], [1, 1]]`). -/
theorem hermitianL0_int_one_add_neg_one :
    let ι : ℤ →+* ℤᵐᵒᵖ := (RingHom.id ℤ).toOpposite fun _ _ ↦ Commute.all _ _
    let Ppos : NonsingularHermitianForm ℤ ι :=
      { rank := 1, mat := 1, isUnit := isUnit_one
        hermitian := by ext i j; fin_cases i; fin_cases j; simp [invTranspose, invTransposeRect] }
    let Pneg : NonsingularHermitianForm ℤ ι :=
      { rank := 1, mat := -1, isUnit := isUnit_one.neg
        hermitian := by ext i j; fin_cases i; fin_cases j; simp [invTranspose, invTransposeRect] }
    HermitianL0.of Ppos + HermitianL0.of Pneg = 0 := by
  intro ι Ppos Pneg
  let M : NonsingularHermitianForm ℤ ι :=
    NonsingularHermitianForm.metabolic (ι := ι) 1 1 (by
      ext i j; fin_cases i; fin_cases j; simp [invTranspose, invTransposeRect])
  let U : Matrix (Fin (Ppos.directSum Pneg).rank) (Fin M.rank) ℤ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 0 ∧ j.1 = 1 then 1
      else if i.1 = 1 ∧ j.1 = 0 then 1 else 0
  let V : Matrix (Fin M.rank) (Fin (Ppos.directSum Pneg).rank) ℤ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then 1
      else if i.1 = 1 ∧ j.1 = 1 then -1 else 0
  have hUV : U * V = (1 : Matrix (Fin (Ppos.directSum Pneg).rank)
      (Fin (Ppos.directSum Pneg).rank) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hVU : V * U = (1 : Matrix (Fin M.rank) (Fin M.rank) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hcong : invTransposeRect ι U * (Ppos.directSum Pneg).mat * U = M.mat := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hds : HermitianL0.of (Ppos.directSum Pneg) = HermitianL0.of Ppos + HermitianL0.of Pneg := by
    have hrel : FreeAbelianGroup.of (Ppos.directSum Pneg) - FreeAbelianGroup.of Ppos -
        FreeAbelianGroup.of Pneg ∈ hermitianL0RelSubgroup ℤ ι :=
      AddSubgroup.subset_closure (Or.inl (Or.inl ⟨Ppos, Pneg, rfl⟩))
    have hq : (QuotientAddGroup.mk
        (FreeAbelianGroup.of (Ppos.directSum Pneg) - FreeAbelianGroup.of Ppos -
          FreeAbelianGroup.of Pneg) : HermitianL0 ℤ ι) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hrel
    change HermitianL0.of (Ppos.directSum Pneg) - HermitianL0.of Ppos -
      HermitianL0.of Pneg = 0 at hq
    exact sub_eq_zero.mp (by rw [sub_sub] at hq; exact hq)
  have hM0 : HermitianL0.of M = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (Or.inr ⟨1, 1, _, rfl⟩))
  have hrelC : FreeAbelianGroup.of (Ppos.directSum Pneg) - FreeAbelianGroup.of M ∈
      hermitianL0RelSubgroup ℤ ι :=
    AddSubgroup.subset_closure
      (Or.inl (Or.inr ⟨Ppos.directSum Pneg, M, U, V, hUV, hVU, hcong, rfl⟩))
  have hqC : HermitianL0.of (Ppos.directSum Pneg) = HermitianL0.of M := by
    have h0 : (QuotientAddGroup.mk
        (FreeAbelianGroup.of (Ppos.directSum Pneg) - FreeAbelianGroup.of M) : HermitianL0 ℤ ι) =
        0 := (QuotientAddGroup.eq_zero_iff _).mpr hrelC
    change HermitianL0.of (Ppos.directSum Pneg) - HermitianL0.of M = 0 at h0
    exact sub_eq_zero.mp h0
  rw [← hds, hqC, hM0]

end HermitianWittL0

section QuadraticL0

private lemma invTransposeRect_add {R : Type u} [Ring R] (ι : R →+* Rᵐᵒᵖ) {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) :
    invTransposeRect ι (A + B) = invTransposeRect ι A + invTransposeRect ι B := by
  ext i j; simp [invTransposeRect]

private lemma invTransposeRect_sub {R : Type u} [Ring R] (ι : R →+* Rᵐᵒᵖ) {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) :
    invTransposeRect ι (A - B) = invTransposeRect ι A - invTransposeRect ι B := by
  ext i j; simp [invTransposeRect]

private lemma invTransposeRect_mul {R : Type u} [Ring R] (ι : R →+* Rᵐᵒᵖ) {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    invTransposeRect ι (A * B) = invTransposeRect ι B * invTransposeRect ι A := by
  ext i j
  simp [invTransposeRect, Matrix.mul_apply, map_sum, map_mul, MulOpposite.unop_mul]

private lemma invTransposeRect_invTransposeRect {R : Type u} [Ring R] {ι : R →+* Rᵐᵒᵖ}
    (hι : IsRingInvolution ι) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    invTransposeRect ι (invTransposeRect ι A) = A := by
  ext i j; exact hι (A i j)

private lemma invTransposeRect_map {R S : Type u} [Ring R] [Ring S]
    {ιR : R →+* Rᵐᵒᵖ} {ιS : S →+* Sᵐᵒᵖ} (f : R →+* S)
    (hf : ∀ r : R, MulOpposite.unop (ιS (f r)) = f (MulOpposite.unop (ιR r)))
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    invTransposeRect ιS (A.map f) = (invTransposeRect ιR A).map f := by
  ext i j; simp [invTransposeRect, hf]

/-- A nonsingular `ι`-quadratic form of rank `n` over `(R, ι)` (Wall--Ranicki): a representative
matrix `mat ∈ M_n(R)` whose symmetrization `mat + invTranspose ι mat` is invertible in
`M_n(R)`. -/
structure NonsingularQuadraticForm (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) where
  /-- Matrix rank of the free module `R^n`. -/
  rank : ℕ
  /-- Representative `n × n` matrix `ψ` of the quadratic form `[ψ] ∈ Q_+(R^n)`. -/
  mat : Matrix (Fin rank) (Fin rank) R
  /-- Nonsingularity of the symmetrization `ψ + ψ^*`. -/
  isUnit_symm : IsUnit (mat + invTranspose ι mat)

/-- Direct sum (block diagonal) of two nonsingular `ι`-quadratic forms. -/
def NonsingularQuadraticForm.directSum {R : Type u} [Ring R] {ι : R →+* Rᵐᵒᵖ}
    (P Q : NonsingularQuadraticForm R ι) : NonsingularQuadraticForm R ι where
  rank := P.rank + Q.rank
  mat := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.mat 0 0 Q.mat)
  isUnit_symm := by
    have hsum : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.mat 0 0 Q.mat) +
        invTranspose ι
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P.mat 0 0 Q.mat)) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (P.mat + invTranspose ι P.mat) 0 0
            (Q.mat + invTranspose ι Q.mat)) := by
      ext i j
      simp only [Matrix.add_apply, invTranspose, invTransposeRect, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    rw [hsum]
    exact isUnit_fromBlocks_diag P.isUnit_symm Q.isUnit_symm

/-- Standard hyperbolic `ι`-quadratic form `H_+(R^k) = [[0, 1], [0, 0]]` of rank `k + k` over
`(R, ι)`. -/
def NonsingularQuadraticForm.hyperbolic (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) (k : ℕ) :
    NonsingularQuadraticForm R ι where
  rank := k + k
  mat := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R)
      (0 : Matrix (Fin k) (Fin k) R) (0 : Matrix (Fin k) (Fin k) R))
  isUnit_symm := by
    have hsum : Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R)
            (0 : Matrix (Fin k) (Fin k) R) (0 : Matrix (Fin k) (Fin k) R)) +
        invTranspose ι (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R)
            (0 : Matrix (Fin k) (Fin k) R) (0 : Matrix (Fin k) (Fin k) R))) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) (1 : Matrix (Fin k) (Fin k) R)
            (1 : Matrix (Fin k) (Fin k) R) (0 : Matrix (Fin k) (Fin k) R)) := by
      ext i j
      simp only [Matrix.add_apply, invTranspose, invTransposeRect, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          map_zero, MulOpposite.unop_zero, add_zero, zero_add]
      by_cases h : j₁ = i₂
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hsum]
    let J : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R := Matrix.fromBlocks 0 1 1 0
    have hsq : J * J = 1 := by
      dsimp only [J]
      rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
    have hu : IsUnit J := ⟨⟨J, J, hsq, hsq⟩, rfl⟩
    exact hu.map (Matrix.reindexRingEquiv R finSumFinEquiv).toRingHom

/-- Change of rings `f_* : NonsingularQuadraticForm R ιR → NonsingularQuadraticForm S ιS` along an
involution-preserving ring homomorphism `f : R →+* S`. -/
def NonsingularQuadraticForm.map {R S : Type u} [Ring R] [Ring S]
    {ιR : R →+* Rᵐᵒᵖ} {ιS : S →+* Sᵐᵒᵖ} (f : R →+* S)
    (hf : ∀ r : R, MulOpposite.unop (ιS (f r)) = f (MulOpposite.unop (ιR r)))
    (P : NonsingularQuadraticForm R ιR) : NonsingularQuadraticForm S ιS where
  rank := P.rank
  mat := P.mat.map f
  isUnit_symm := by
    have hsum : P.mat.map f + invTranspose ιS (P.mat.map f) =
        (P.mat + invTranspose ιR P.mat).map f := by
      rw [invTranspose, invTransposeRect_map f hf]
      ext i j; simp
    rw [hsum]
    exact P.isUnit_symm.map (f.mapMatrix (m := Fin P.rank))

/-- Generating Witt relations for the **Wall--Ranicki free quadratic $L_0^h$-group**
`QuadraticL0 R ι`: direct-sum additivity `[P ⊕ Q] = [P] + [Q]`, quadratic module-isometry
`U^* P U = Q + (A - A^*)` (`U V = 1`, `V U = 1`, accounting for both module isomorphisms and
change of quadratic representative in `Q_+(R^n)`), and vanishing of standard hyperbolic quadratic
forms `H_+(R^k) = [[0, 1], [0, 0]]`. -/
def quadraticL0RelSubgroup (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) :
    AddSubgroup (FreeAbelianGroup (NonsingularQuadraticForm R ι)) :=
  AddSubgroup.closure <|
    ({ x | ∃ P Q : NonsingularQuadraticForm R ι,
        x = FreeAbelianGroup.of (P.directSum Q) - FreeAbelianGroup.of P - FreeAbelianGroup.of Q } ∪
      { x | ∃ (P Q : NonsingularQuadraticForm R ι)
          (U : Matrix (Fin P.rank) (Fin Q.rank) R) (V : Matrix (Fin Q.rank) (Fin P.rank) R)
          (A : Matrix (Fin Q.rank) (Fin Q.rank) R),
          U * V = 1 ∧ V * U = 1 ∧
          invTransposeRect ι U * P.mat * U = Q.mat + (A - invTranspose ι A) ∧
          x = FreeAbelianGroup.of P - FreeAbelianGroup.of Q } ∪
      { x | ∃ k : ℕ,
        x = FreeAbelianGroup.of (NonsingularQuadraticForm.hyperbolic R ι k) })

/-- **Wall--Ranicki free quadratic $L_0^h$-group** $L_0^h(R, \iota)$ of a ring with anti-involution
`(R, ι)`: the Grothendieck group of nonsingular `ι`-quadratic forms on finitely generated free
`R`-modules modulo quadratic module-isometry and hyperbolic forms. -/
def QuadraticL0 (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) : Type u :=
  FreeAbelianGroup (NonsingularQuadraticForm R ι) ⧸ quadraticL0RelSubgroup R ι

/-- Additive commutative group structure on `PaperLib.AlgebraicKLInvariants.QuadraticL0 R ι`. -/
instance instAddCommGroupQuadraticL0 (R : Type u) [Ring R] (ι : R →+* Rᵐᵒᵖ) :
    AddCommGroup (QuadraticL0 R ι) :=
  inferInstanceAs
    (AddCommGroup (FreeAbelianGroup (NonsingularQuadraticForm R ι) ⧸ quadraticL0RelSubgroup R ι))

/-- Canonical class `[P] ∈ QuadraticL0 R ι` of a nonsingular `ι`-quadratic form `P`. -/
def QuadraticL0.of {R : Type u} [Ring R] {ι : R →+* Rᵐᵒᵖ}
    (P : NonsingularQuadraticForm R ι) : QuadraticL0 R ι :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

/-- Functorial induced homomorphism `QuadraticL0 R ιR →+ QuadraticL0 S ιS` for an
involution-preserving ring homomorphism `f : R →+* S`. -/
noncomputable def QuadraticL0.map {R S : Type u} [Ring R] [Ring S]
    {ιR : R →+* Rᵐᵒᵖ} {ιS : S →+* Sᵐᵒᵖ} (f : R →+* S)
    (hf : ∀ r : R, MulOpposite.unop (ιS (f r)) = f (MulOpposite.unop (ιR r))) :
    QuadraticL0 R ιR →+ QuadraticL0 S ιS :=
  QuotientAddGroup.map (quadraticL0RelSubgroup R ιR) (quadraticL0RelSubgroup S ιS)
    (FreeAbelianGroup.map (NonsingularQuadraticForm.map f hf)) <| by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro x ((⟨P, Q, rfl⟩ | ⟨P, Q, U, V, A, hUV, hVU, hcong, rfl⟩) | ⟨k, rfl⟩)
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
      have hds : NonsingularQuadraticForm.map f hf (P.directSum Q) =
          (P.map f hf).directSum (Q.map f hf) := by
        cases P; cases Q
        simp only [NonsingularQuadraticForm.directSum, NonsingularQuadraticForm.map,
          NonsingularQuadraticForm.mk.injEq, heq_eq_eq, true_and]
        ext i j
        change f ((Matrix.fromBlocks _ 0 0 _) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
          (Matrix.fromBlocks (Matrix.map _ f) 0 0 (Matrix.map _ f))
            (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
        cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
      simp only [map_sub, FreeAbelianGroup.map_of_apply, hds]
      exact AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P.map f hf, Q.map f hf, rfl⟩))
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
      simp only [map_sub, FreeAbelianGroup.map_of_apply]
      have hUV' : U.map f * V.map f = 1 := by
        rw [← map_matrix_mul_rect, hUV]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have hVU' : V.map f * U.map f = 1 := by
        rw [← map_matrix_mul_rect, hVU]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have hcong' : invTransposeRect ιS (U.map f) * P.mat.map f * U.map f =
          Q.mat.map f + (A.map f - invTranspose ιS (A.map f)) := by
        dsimp only [invTranspose] at hcong ⊢
        rw [invTransposeRect_map f hf, ← map_matrix_mul_rect, ← map_matrix_mul_rect, hcong,
          invTransposeRect_map f hf]
        ext i j; simp
      exact AddSubgroup.subset_closure (Or.inl (Or.inr
        ⟨P.map f hf, Q.map f hf, U.map f, V.map f, A.map f, hUV', hVU', hcong', rfl⟩))
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap, FreeAbelianGroup.map_of_apply]
      have hhyp : NonsingularQuadraticForm.map f hf (NonsingularQuadraticForm.hyperbolic R ιR k) =
          NonsingularQuadraticForm.hyperbolic S ιS k := by
        simp only [NonsingularQuadraticForm.map, NonsingularQuadraticForm.hyperbolic,
          NonsingularQuadraticForm.mk.injEq, heq_eq_eq, true_and]
        ext i j
        change f ((Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) R) 1 0 0)
            (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) =
          (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) S) 1 0 0)
            (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
        rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
          rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero]
        by_cases h : i₁ = j₂ <;> simp [Matrix.one_apply, h]
      rw [hhyp]
      exact AddSubgroup.subset_closure (Or.inr ⟨k, rfl⟩)

/-- Canonical symmetrization homomorphism `1 + T : QuadraticL0 R ι →+ HermitianL0 R ι` sending a
nonsingular quadratic form `ψ` to the nonsingular Hermitian form `ψ + ψ^*`. -/
noncomputable def QuadraticL0.toHermitianL0 {R : Type u} [Ring R] {ι : R →+* Rᵐᵒᵖ}
    (hι : IsRingInvolution ι) : QuadraticL0 R ι →+ HermitianL0 R ι :=
  let symm (P : NonsingularQuadraticForm R ι) : NonsingularHermitianForm R ι :=
    { rank := P.rank
      mat := P.mat + invTranspose ι P.mat
      isUnit := P.isUnit_symm
      hermitian := by
        rw [invTranspose, invTransposeRect_add, invTransposeRect_invTransposeRect hι, add_comm] }
  QuotientAddGroup.map (quadraticL0RelSubgroup R ι) (hermitianL0RelSubgroup R ι)
    (FreeAbelianGroup.map symm) <| by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro x ((⟨P, Q, rfl⟩ | ⟨P, Q, U, V, A, hUV, hVU, hcong, rfl⟩) | ⟨k, rfl⟩)
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
      have hds : symm (P.directSum Q) = (symm P).directSum (symm Q) := by
        cases P; cases Q
        simp only [symm, NonsingularQuadraticForm.directSum, NonsingularHermitianForm.directSum,
          NonsingularHermitianForm.mk.injEq, heq_eq_eq, true_and]
        ext i j
        simp only [Matrix.add_apply, invTranspose, invTransposeRect, Matrix.of_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply]
        rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
          rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
          simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      simp only [map_sub, FreeAbelianGroup.map_of_apply, hds]
      exact AddSubgroup.subset_closure (Or.inl (Or.inl ⟨symm P, symm Q, rfl⟩))
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap]
      simp only [map_sub, FreeAbelianGroup.map_of_apply]
      have hcong' : invTransposeRect ι U * (symm P).mat * U = (symm Q).mat := by
        have htr := congrArg (invTranspose ι) hcong
        dsimp only [invTranspose] at hcong htr ⊢
        rw [invTransposeRect_mul, invTransposeRect_mul, invTransposeRect_invTransposeRect hι,
          invTransposeRect_add, invTransposeRect_sub, invTransposeRect_invTransposeRect hι] at htr
        calc invTransposeRect ι U * (P.mat + invTransposeRect ι P.mat) * U
            = invTransposeRect ι U * P.mat * U +
                invTransposeRect ι U * invTransposeRect ι P.mat * U := by
              rw [Matrix.mul_add, Matrix.add_mul]
          _ = (Q.mat + (A - invTransposeRect ι A)) +
                (invTransposeRect ι Q.mat + (invTransposeRect ι A - A)) := by
              rw [hcong, Matrix.mul_assoc, htr]
          _ = Q.mat + invTransposeRect ι Q.mat := by abel
      exact AddSubgroup.subset_closure
        (Or.inl (Or.inr ⟨symm P, symm Q, U, V, hUV, hVU, hcong', rfl⟩))
    · rw [SetLike.mem_coe, AddSubgroup.mem_comap, FreeAbelianGroup.map_of_apply]
      have h0 : invTranspose ι (0 : Matrix (Fin k) (Fin k) R) = 0 := by
        ext i j; simp [invTransposeRect]
      have hmet : symm (NonsingularQuadraticForm.hyperbolic R ι k) =
          NonsingularHermitianForm.metabolic k 0 h0 := by
        dsimp only [symm, NonsingularQuadraticForm.hyperbolic, NonsingularHermitianForm.metabolic]
        congr 1
        ext i j
        simp only [Matrix.add_apply, invTranspose, invTransposeRect, Matrix.of_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply]
        rcases finSumFinEquiv.symm i with i₁ | i₂ <;>
          rcases finSumFinEquiv.symm j with j₁ | j₂ <;>
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            map_zero, MulOpposite.unop_zero, add_zero, zero_add]
        by_cases h : j₁ = i₂
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hmet]
      exact AddSubgroup.subset_closure (Or.inr ⟨k, 0, h0, rfl⟩)

/-- Non-triviality witness (under standard Lean axioms): `QuadraticL0 R ι` is nontrivial whenever
`R` has invariant basis number and `2` is a unit in `R`, witnessed by the rank-`1` form `[1]`. -/
theorem nontrivial_quadraticL0_of_isUnit_two (R : Type u) [Ring R] [InvariantBasisNumber R]
    {ι : R →+* Rᵐᵒᵖ} (hι : IsRingInvolution ι) (h2 : IsUnit (2 : R)) :
    Nontrivial (QuadraticL0 R ι) := by
  let P1 : NonsingularQuadraticForm R ι :=
    { rank := 1, mat := 1
      isUnit_symm := by
        obtain ⟨u, hu⟩ := h2
        have hsum : (1 : Matrix (Fin 1) (Fin 1) R) + invTranspose ι 1 =
            Matrix.diagonal (fun _ : Fin 1 ↦ (2 : R)) := by
          ext i j; fin_cases i; fin_cases j
          simp [invTranspose, invTransposeRect, one_add_one_eq_two]
        rw [hsum]; refine ⟨⟨Matrix.diagonal (fun _ : Fin 1 ↦ (2 : R)),
          Matrix.diagonal (fun _ : Fin 1 ↦ (↑u⁻¹ : R)), ?_, ?_⟩, rfl⟩ <;>
          (ext i j; fin_cases i; fin_cases j; simp [← hu]) }
  refine ⟨⟨QuadraticL0.of P1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun x ↦ HermitianL0.rankModTwo ι (QuadraticL0.toHermitianL0 hι x)) h
  have hmap : QuadraticL0.toHermitianL0 hι (QuadraticL0.of P1) =
      HermitianL0.of
        { rank := P1.rank, mat := P1.mat + invTranspose ι P1.mat, isUnit := P1.isUnit_symm
          hermitian := by
            rw [invTranspose, invTransposeRect_add, invTransposeRect_invTransposeRect hι,
              add_comm] } := by
    change QuotientAddGroup.mk (FreeAbelianGroup.map _ (FreeAbelianGroup.of P1)) = _
    rw [FreeAbelianGroup.map_of_apply]; rfl
  have hL : HermitianL0.rankModTwo ι (QuadraticL0.toHermitianL0 hι (QuadraticL0.of P1)) =
      (1 : ZMod 2) := by
    rw [hmap]; change FreeAbelianGroup.lift (fun P : NonsingularHermitianForm R ι ↦
      (P.rank : ZMod 2)) (FreeAbelianGroup.of _) = 1; simp [P1]
  rw [hL, map_zero, map_zero] at h1; exact one_ne_zero h1

/-- Zero-ring boundary witness (under standard Lean axioms): over any `[Subsingleton R]`, every
nonsingular quadratic form is isometric to the rank-`0` form, so `QuadraticL0 R ι` vanishes. -/
theorem subsingleton_quadraticL0_of_subsingleton (R : Type u) [Ring R] [Subsingleton R]
    (ι : R →+* Rᵐᵒᵖ) : Subsingleton (QuadraticL0 R ι) := by
  let P0 : NonsingularQuadraticForm R ι :=
    { rank := 0, mat := 0
      isUnit_symm := ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩ }
  have hP0_zero : QuadraticL0.of P0 = 0 := by
    have hds : P0.directSum P0 = P0 := by
      simp only [NonsingularQuadraticForm.directSum, P0]; congr 1; exact Subsingleton.elim _ _
    have hrel : FreeAbelianGroup.of (P0.directSum P0) - FreeAbelianGroup.of P0 -
        FreeAbelianGroup.of P0 ∈ quadraticL0RelSubgroup R ι :=
      AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P0, P0, rfl⟩))
    rw [hds, sub_self, zero_sub] at hrel
    have hmem : FreeAbelianGroup.of P0 ∈ quadraticL0RelSubgroup R ι := by
      simpa using neg_mem hrel
    exact (QuotientAddGroup.eq_zero_iff _).mpr hmem
  have hof_zero : ∀ P : NonsingularQuadraticForm R ι, QuadraticL0.of P = 0 := fun P ↦ by
    have hrel : FreeAbelianGroup.of P - FreeAbelianGroup.of P0 ∈ quadraticL0RelSubgroup R ι :=
      AddSubgroup.subset_closure (Or.inl (Or.inr ⟨P, P0, 0, 0, 0, Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩))
    exact ((QuotientAddGroup.eq).mpr
      (by simpa [sub_eq_add_neg, add_comm] using neg_mem hrel)).trans hP0_zero
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H y =>
  induction y using FreeAbelianGroup.induction_on with
  | zero => rfl
  | of P => exact hof_zero P
  | neg P _ => exact (congrArg Neg.neg (hof_zero P)).trans neg_zero
  | add a b ha hb =>
    have hmk : (QuotientAddGroup.mk (a + b) : QuadraticL0 R ι) =
        (QuotientAddGroup.mk a : QuadraticL0 R ι) + (QuotientAddGroup.mk b : QuadraticL0 R ι) :=
      rfl
    rw [hmk, ha, hb]
    exact add_zero (0 : QuadraticL0 R ι)

end QuadraticL0

/-! ## Regular Noetherian Rings and Algebraic $K$-Theory Sharpness -/

section RegularNoetherianAndKTheorySharpness

/-- A ring $R$ is **regular Noetherian** if it is left Noetherian (`IsNoetherianRing R`) and every
finitely generated left $R$-module has finite projective dimension. -/
def IsRegularNoetherianRing (R : Type u) [Ring R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (M : ModuleCat.{u} R), Module.Finite R M → ∃ n : ℕ, HasProjectiveDimensionLE M n

@[grind =]
theorem isRegularNoetherianRing_iff (R : Type u) [Ring R] :
    IsRegularNoetherianRing R ↔
      IsNoetherianRing R ∧
        ∀ (M : ModuleCat.{u} R), Module.Finite R M → ∃ n : ℕ, HasProjectiveDimensionLE M n :=
  Iff.rfl

/-- Positive `[Nontrivial]` witness: $\mathbb{Z}$ is a regular Noetherian ring. -/
theorem isRegularNoetherianRing_int : IsRegularNoetherianRing ℤ :=
  ⟨inferInstance, fun _ _ ↦ ⟨1, inferInstance⟩⟩

/-- Positive `[Nontrivial]` witness: every field $K$ is a regular Noetherian ring. -/
theorem isRegularNoetherianRing_of_field (K : Type u) [Field K] : IsRegularNoetherianRing K := by
  refine ⟨inferInstance, fun M _ ↦ ⟨0, ?_⟩⟩
  have : Module.Projective K M := inferInstance
  have : Projective M := inferInstance
  exact projective_iff_hasProjectiveDimensionLT_one.mp this

/-- Negative `[Nontrivial]` non-tautology witness: $\mathbb{Z}/4\mathbb{Z}$ is Noetherian but not
regular, since $(\mathbb{Z}/4\mathbb{Z})/(2)$ has infinite projective dimension. -/
theorem not_isRegularNoetherianRing_zmod_four : ¬ IsRegularNoetherianRing (ZMod 4) := by
  intro hreg
  let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  let M := ZMod 4 ⧸ I
  have hmemI : ∀ x : ZMod 4, x ∈ I ↔ 2 * x = 0 := fun x ↦ by
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ by
        rw [hc, ← mul_assoc]; exact (show (2 : ZMod 4) * 2 = 0 by decide) ▸ zero_mul c,
      fun hx ↦ by change ∃ c : ZMod 4, x = 2 * c; revert x hx; decide⟩
  have hnotproj : ¬ HasProjectiveDimensionLE (ModuleCat.of (ZMod 4) M) 0 := fun h0 ↦ by
    have hMP : Module.Projective (ZMod 4) M := (_root_.IsProjective.iff_projective M).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr h0)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property I.mkQ LinearMap.id
      (Submodule.mkQ_surjective I)
    have h1 : I.mkQ (s (I.mkQ 1)) = I.mkQ 1 :=
      congrArg (fun g : M →ₗ[ZMod 4] M ↦ g (I.mkQ 1)) hs
    have h2 : (2 : ZMod 4) * s (I.mkQ 1) = 0 := by
      have hq2 : I.mkQ 2 = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Ideal.subset_span rfl
      rw [← smul_eq_mul, ← s.map_smul, ← map_smul, smul_eq_mul, mul_one, hq2, map_zero]
    rw [show I.mkQ (s (I.mkQ 1)) = 0 by rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      hmemI]] at h1
    have h21 : (2 : ZMod 4) * 1 = 0 :=
      (hmemI 1).mp ((Submodule.Quotient.mk_eq_zero I).mp h1.symm)
    revert h21; decide
  let mulTwo : ZMod 4 →ₗ[ZMod 4] LinearMap.ker I.mkQ :=
    { toFun := fun x ↦ ⟨2 * x, by rw [LinearMap.mem_ker, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, hmemI]; revert x; decide⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add 2 x y)
      map_smul' := fun r x ↦ Subtype.ext (by simp [mul_left_comm]) }
  have hker_mulTwo : LinearMap.ker mulTwo = I := by
    ext x
    simp only [LinearMap.mem_ker, mulTwo, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mk_eq_zero]
    exact (hmemI x).symm
  have hsurj_mulTwo : Function.Surjective mulTwo := fun ⟨y, hy⟩ ↦ by
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton] at hy
    rcases hy with ⟨x, rfl⟩; exact ⟨x, Subtype.ext rfl⟩
  let e : M ≃ₗ[ZMod 4] LinearMap.ker I.mkQ :=
    (Submodule.quotEquivOfEq I (LinearMap.ker mulTwo) hker_mulTwo.symm).trans
      (mulTwo.quotKerEquivOfSurjective hsurj_mulTwo)
  obtain ⟨n, hn⟩ := hreg.2 (ModuleCat.of (ZMod 4) M)
    (Module.Finite.of_surjective I.mkQ (Submodule.mkQ_surjective I))
  induction n with
  | zero => exact hnotproj hn
  | succ n ih =>
    have hker : HasProjectiveDimensionLE (ModuleCat.of (ZMod 4) (LinearMap.ker I.mkQ)) n :=
      (LinearMap.hasProjectiveDimensionLE_succ_iff_ker (Submodule.mkQ_surjective I) n).mp hn
    exact ih (hasProjectiveDimensionLT_of_iso e.symm.toModuleIso (n + 1))

/-- Base case: the Whitehead group $\mathrm{Wh}(1)$ of the trivial group vanishes. -/
theorem subsingleton_whiteheadGroup_punit : Subsingleton (WhiteheadGroup PUnit.{u + 1}) :=
  inferInstance

/-- Base case: the reduced projective class group $\widetilde{K}_0(\mathbb{Z})$ vanishes. -/
theorem subsingleton_reducedProjectiveK0_int : Subsingleton (ReducedProjectiveK0 ℤ) :=
  inferInstance

/-- Sharpness witness: $\widetilde{K}_0(\mathbb{Z} \times \mathbb{Z}) \cong \mathbb{Z}$ is
nontrivial. -/
theorem not_subsingleton_reducedProjectiveK0_int_prod :
    ¬ Subsingleton (ReducedProjectiveK0 (ℤ × ℤ)) :=
  not_subsingleton_iff_nontrivial.mpr reducedProjectiveK0IntProdEquiv.symm.injective.nontrivial

private noncomputable def zmodFiveChar : Multiplicative (ZMod 5) →* ℂ :=
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hζ5 : ζ ^ 5 = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul,
      show ((5 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
  { toFun := fun x ↦ ζ ^ (Multiplicative.toAdd x).val
    map_one' := by simp
    map_mul' := fun a b ↦ by
      rw [toAdd_mul, ZMod.val_add, ← pow_add]
      set m : ℕ := (Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val
      calc ζ ^ (m % 5) = (ζ ^ 5) ^ (m / 5) * ζ ^ (m % 5) := by rw [hζ5, one_pow, one_mul]
        _ = ζ ^ (5 * (m / 5) + m % 5) := by rw [← pow_mul, ← pow_add]
        _ = ζ ^ m := by rw [Nat.div_add_mod m 5] }

private noncomputable def zmodFiveCyclotomicHom :
    MonoidAlgebra ℤ (Multiplicative (ZMod 5)) →+* ℂ :=
  (MonoidAlgebra.lift ℤ ℂ (Multiplicative (ZMod 5)) zmodFiveChar).toRingHom

private lemma zmodFiveCyclotomicHom_single (h : Multiplicative (ZMod 5)) (c : ℤ) :
    zmodFiveCyclotomicHom (MonoidAlgebra.single h c) = (c : ℂ) * zmodFiveChar h := by
  change (MonoidAlgebra.lift ℤ ℂ (Multiplicative (ZMod 5)) zmodFiveChar)
    (MonoidAlgebra.single h c) = _
  rw [MonoidAlgebra.lift_single, zsmul_eq_mul]

/-- **Iconic torsion sharpness counterexample** (Higman--Bass): the finite cyclic group
$\mathbb{Z}/5\mathbb{Z}$ has nontrivial Whitehead group $\mathrm{Wh}(\mathbb{Z}/5\mathbb{Z}) \ne 0$,
witnessed by the unit $u = -1 + g + g^{-1} \in \mathbb{Z}[\mathbb{Z}/5\mathbb{Z}]^\times$ with
inverse $-1 + g^2 + g^3$ and the cyclotomic norm character at $e^{2\pi i / 5}$. -/
theorem not_subsingleton_whiteheadGroup_zmod_five :
    ¬ Subsingleton (WhiteheadGroup (Multiplicative (ZMod 5))) := by
  let G := Multiplicative (ZMod 5)
  let normUnits : ℂˣ →* ℝˣ :=
    { toFun := fun z ↦ Units.mk0 ‖(z : ℂ)‖ (norm_ne_zero_iff.mpr z.ne_zero)
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp }
  let Ψ : AlgebraicK1 (MonoidAlgebra ℤ G) →* ℝˣ :=
    normUnits.comp
      ((PaperLib.Algebra.KTheory.AlgebraicK1.det ℂ).comp (AlgebraicK1.map zmodFiveCyclotomicHom))
  have hΨ : ∀ (ε : ℤˣ) (h : G),
      Ψ (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G)
        (MonoidAlgebra.unitsSingle (ε, toUnits h))) = 1 := fun ε h ↦ by
    ext
    simp only [Ψ, normUnits, MonoidHom.comp_apply, AlgebraicK1.map_ofUnits,
      PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.val_mk0, Units.val_one, Units.coe_map, MonoidAlgebra.coe_unitsSingle]
    change ‖zmodFiveCyclotomicHom (MonoidAlgebra.single h (ε : ℤ))‖ = 1
    have hnorm : ‖zmodFiveChar h‖ = 1 := by
      change ‖Complex.exp (2 * Real.pi * Complex.I / 5) ^ (Multiplicative.toAdd h).val‖ = 1
      rw [norm_pow, show (2 * ↑Real.pi * Complex.I / 5 : ℂ) =
        ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [zmodFiveCyclotomicHom_single, norm_mul, hnorm, mul_one]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  let uVal : MonoidAlgebra ℤ G := -1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 5)) 1 +
    MonoidAlgebra.single (Multiplicative.ofAdd (4 : ZMod 5)) 1
  let uInv : MonoidAlgebra ℤ G := -1 + MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 5)) 1 +
    MonoidAlgebra.single (Multiplicative.ofAdd (3 : ZMod 5)) 1
  have huv : uVal * uInv = 1 := by
    have hs (a b : ZMod 5) : MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : ℤ) *
        MonoidAlgebra.single (Multiplicative.ofAdd b) (1 : ℤ) =
        MonoidAlgebra.single (Multiplicative.ofAdd (a + b)) (1 : ℤ) := by
      rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, mul_one]
    simp only [uVal, uInv, add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, hs]
    rw [show (1 : ZMod 5) + 2 = 3 by decide, show (1 : ZMod 5) + 3 = 4 by decide,
      show (4 : ZMod 5) + 2 = 1 by decide, show (4 : ZMod 5) + 3 = 2 by decide]; abel
  let u : (MonoidAlgebra ℤ G)ˣ := ⟨uVal, uInv, huv, (mul_comm uInv uVal).trans huv⟩
  have hφu : zmodFiveCyclotomicHom uVal = ((2 * Real.cos (2 * Real.pi / 5) - 1 : ℝ) : ℂ) := by
    dsimp only [uVal]
    rw [map_add, map_add, map_neg, map_one, zmodFiveCyclotomicHom_single,
      zmodFiveCyclotomicHom_single, Int.cast_one, one_mul, one_mul]
    have h4 : zmodFiveChar (Multiplicative.ofAdd (4 : ZMod 5)) =
        Complex.exp (-(2 * Real.pi * Complex.I / 5)) := by
      change Complex.exp (2 * Real.pi * Complex.I / 5) ^ (4 : ZMod 5).val = _
      rw [show (4 : ZMod 5).val = 4 from rfl, ← Complex.exp_nat_mul,
        show ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
          -(2 * ↑Real.pi * Complex.I / 5) + 2 * ↑Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h1 : zmodFiveChar (Multiplicative.ofAdd (1 : ZMod 5)) =
        Complex.exp (2 * Real.pi * Complex.I / 5) := by
      change Complex.exp (2 * Real.pi * Complex.I / 5) ^ (1 : ZMod 5).val = _
      rw [show (1 : ZMod 5).val = 1 from rfl, pow_one]
    rw [h1, h4]
    have hcos : Complex.exp (2 * Real.pi * Complex.I / 5) +
        Complex.exp (-(2 * Real.pi * Complex.I / 5)) =
        2 * ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos,
        show (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, ← neg_mul]; ring
    rw [show ((2 * Real.cos (2 * Real.pi / 5) - 1 : ℝ) : ℂ) =
      2 * ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) - 1 by push_cast; rfl]
    linear_combination hcos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (2 * Real.pi / 5) := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hcos_lt : Real.cos (2 * Real.pi / 5) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hnorm_lt : ‖zmodFiveCyclotomicHom uVal‖ < 1 := by
    rw [hφu, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  intro hsub
  have heval : (WhiteheadGroup.lift Ψ hΨ
      (WhiteheadGroup.mk G (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) u)) : ℝ) =
      ‖zmodFiveCyclotomicHom uVal‖ := by
    simp only [WhiteheadGroup.lift_mk, Ψ, normUnits, MonoidHom.comp_apply,
      AlgebraicK1.map_ofUnits, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits,
      MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]; rfl
  have h1 : (WhiteheadGroup.lift Ψ hΨ
      (WhiteheadGroup.mk G (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) u)) : ℝ) = 1 := by
    rw [Subsingleton.elim (WhiteheadGroup.mk G (AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) u)) 1,
      map_one, Units.val_one]
  linarith [heval.symm.trans h1]

end RegularNoetherianAndKTheorySharpness

/-! ## Section 5: Additive Crossed-Product Categories and Karoubi Split $K_0$ -/

section AdditiveCrossedProductSection
open CategoryTheory CategoryTheory.Limits

universe uA

/-- The **additive crossed-product category** $\mathcal{C} \rtimes_{\mathrm{act}} H$
(Bartels--Reich 2007, *Adv. Math.* 209, §2) for a small preadditive category `C` with a strict
additive left `G`-action `act : G → (C ⥤ C)` (`act 1 = 𝟭 C`, `act (g * h) = act h ⋙ act g`) and
`H : Subgroup G`, with morphisms `Π₀ h : H, (X.obj ⟶ (act h.1).obj Y.obj)`. -/
structure AdditiveCrossedProduct {G : Type uA} [Group G] (C : Type uA) [Category.{uA} C]
    [Preadditive C] (act : G → (C ⥤ C)) (H : Subgroup G) : Type uA where
  /-- Underlying object of `C`. -/
  obj : C

namespace AdditiveCrossedProduct
variable {G : Type uA} [Group G] {C : Type uA} [Category.{uA} C] [Preadditive C]
  {act : G → (C ⥤ C)} {H : Subgroup G}

/-- Morphism space `Π₀ h : H, (X.obj ⟶ (act h.1).obj Y.obj)` in `C ⋊_act H`. -/
abbrev Hom (X Y : AdditiveCrossedProduct C act H) : Type uA :=
  Π₀ h : H, (X.obj ⟶ (act h.1).obj Y.obj)

/-- Single basis morphism `fh · h` in `Hom X Y`. -/
noncomputable abbrev mkSingle (X Y : AdditiveCrossedProduct C act H) (h : H)
    (fh : X.obj ⟶ (act h.1).obj Y.obj) : Hom X Y := by
  classical
  exact DFinsupp.single h fh

private lemma single_congr {X Y : AdditiveCrossedProduct C act H} {g₁ g₂ : H} (hg : g₁ = g₂)
    (u : X.obj ⟶ (act g₁.1).obj Y.obj) (v : X.obj ⟶ (act g₂.1).obj Y.obj)
    (huv : u = v ≫ eqToHom (by rw [hg])) : mkSingle X Y g₁ u = mkSingle X Y g₂ v := by
  classical
  subst hg; simp [huv]

private lemma hom_ind {X Y : AdditiveCrossedProduct C act H} (P : Hom X Y → Prop) (h0 : P 0)
    (hadd : ∀ (h : H) (fh : X.obj ⟶ (act h.1).obj Y.obj) (r : Hom X Y), P r →
      P (mkSingle X Y h fh + r)) (f : Hom X Y) : P f := by
  classical
  exact DFinsupp.induction (p := P) f h0 fun h fh r _ _ hr ↦ hadd h fh r hr

/-- Single convolution summand `(f_g · g) ∘ (k_h · h) = (f_g ≫ (act g)(k_h)) · (g * h)`. -/
@[expose]
noncomputable def singleTerm (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y Z : AdditiveCrossedProduct C act H} (g : H) (fg : X.obj ⟶ (act g.1).obj Y.obj)
    (h : H) (kh : Y.obj ⟶ (act h.1).obj Z.obj) : Hom X Z :=
  mkSingle X Z (g * h) (fg ≫ (act g.1).map kh ≫
    eqToHom (congrArg (fun F : C ⥤ C ↦ F.obj Z.obj) (hmul g.1 h.1).symm))

/-- Twisted convolution composition of morphisms in `AdditiveCrossedProduct C act H`. -/
@[expose]
noncomputable def compHom (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y Z : AdditiveCrossedProduct C act H} (f : Hom X Y) (k : Hom Y Z) : Hom X Z := by
  classical
  exact f.sum fun g fg ↦ k.sum fun h kh ↦ singleTerm hmul g fg h kh

private lemma compHom_add_left (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y Z : AdditiveCrossedProduct C act H} (f₁ f₂ : Hom X Y) (k : Hom Y Z) :
    compHom hmul (f₁ + f₂) k = compHom hmul f₁ k + compHom hmul f₂ k := by
  classical
  exact DFinsupp.sum_add_index
    (fun _ ↦ DFinsupp.sum_eq_zero fun _ ↦ by simp [singleTerm]) fun _ _ _ ↦ by
      simp only [DFinsupp.sum, singleTerm, mkSingle, Preadditive.add_comp, DFinsupp.single_add,
        Finset.sum_add_distrib]

private lemma compHom_zero_left (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y Z : AdditiveCrossedProduct C act H} (k : Hom Y Z) :
    compHom (X := X) hmul 0 k = 0 := by classical exact DFinsupp.sum_zero_index

private lemma compHom_zero_right (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y Z : AdditiveCrossedProduct C act H} (f : Hom X Y) :
    compHom (Z := Z) hmul f 0 = 0 := by
  classical exact DFinsupp.sum_eq_zero fun _ ↦ DFinsupp.sum_zero_index

variable [∀ g, (act g).Additive]

private lemma compHom_add_right (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y Z : AdditiveCrossedProduct C act H} (f : Hom X Y) (k₁ k₂ : Hom Y Z) :
    compHom hmul f (k₁ + k₂) = compHom hmul f k₁ + compHom hmul f k₂ := by
  classical
  have hi : ∀ (g : H) (fg : X.obj ⟶ (act g.1).obj Y.obj),
      (k₁ + k₂).sum (singleTerm hmul g fg) =
        k₁.sum (singleTerm hmul g fg) + k₂.sum (singleTerm hmul g fg) := fun _ _ ↦
    DFinsupp.sum_add_index (fun _ ↦ by simp [singleTerm]) fun _ _ _ ↦ by
      simp [singleTerm, Preadditive.add_comp, Preadditive.comp_add]
  simp only [compHom, hi]; simp only [DFinsupp.sum, Finset.sum_add_distrib]

private lemma compHom_single_single (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y Z : AdditiveCrossedProduct C act H} (g : H) (fg : X.obj ⟶ (act g.1).obj Y.obj)
    (h : H) (kh : Y.obj ⟶ (act h.1).obj Z.obj) :
    compHom hmul (mkSingle X Y g fg) (mkSingle Y Z h kh) =
      mkSingle X Z (g * h) (fg ≫ (act g.1).map kh ≫
        eqToHom (congrArg (fun F : C ⥤ C ↦ F.obj Z.obj) (hmul g.1 h.1).symm)) := by
  classical
  exact (DFinsupp.sum_single_index (DFinsupp.sum_eq_zero fun _ ↦ by simp [singleTerm])).trans
    (DFinsupp.sum_single_index (by simp [singleTerm]))

private lemma functor_map_congr {D : Type uA} [Category.{uA} D] {F₁ F₂ : D ⥤ D} (hF : F₁ = F₂)
    {A B : D} (u : A ⟶ B) : eqToHom (congrArg (fun F : D ⥤ D ↦ F.obj A) hF) ≫ F₂.map u =
      F₁.map u ≫ eqToHom (congrArg (fun F : D ⥤ D ↦ F.obj B) hF) := by subst hF; simp

private lemma compHom_id_left (h1 : act 1 = 𝟭 C) (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y : AdditiveCrossedProduct C act H} (f : Hom X Y) :
    compHom hmul (mkSingle X X 1 (eqToHom (congrArg (fun F : C ⥤ C ↦ F.obj X.obj) h1.symm))) f =
      f := by
  classical
  exact hom_ind (fun w ↦ compHom hmul (mkSingle X X 1 _) w = w) (compHom_zero_right hmul _)
    (fun h kh _ ih ↦ by
      rw [compHom_add_right, ih, compHom_single_single]; congr 1
      refine single_congr (one_mul h) _ kh ?_
      have hc := functor_map_congr h1.symm kh; simp only [Functor.id_obj, Functor.id_map] at hc
      simp only [Subgroup.coe_one]; rw [← Category.assoc, hc, Category.assoc, eqToHom_trans]) f

private lemma compHom_id_right (h1 : act 1 = 𝟭 C) (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {X Y : AdditiveCrossedProduct C act H} (f : Hom X Y) :
    compHom hmul f (mkSingle Y Y 1 (eqToHom (congrArg (fun F : C ⥤ C ↦ F.obj Y.obj) h1.symm))) =
      f := by
  classical
  exact hom_ind (fun w ↦ compHom hmul w (mkSingle Y Y 1 _) = w) (compHom_zero_left hmul _)
    (fun g fg _ ih ↦ by
      rw [compHom_add_left, ih, compHom_single_single]; congr 1
      refine single_congr (mul_one g) _ fg ?_
      simp only [Subgroup.coe_one, eqToHom_map, eqToHom_trans]) f

private lemma compHom_assoc (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g)
    {W X Y Z : AdditiveCrossedProduct C act H} (f : Hom W X) (k : Hom X Y) (l : Hom Y Z) :
    compHom hmul (compHom hmul f k) l = compHom hmul f (compHom hmul k l) := by
  classical
  refine hom_ind (fun w ↦ compHom hmul (compHom hmul w k) l = compHom hmul w (compHom hmul k l))
    (by rw [compHom_zero_left, compHom_zero_left, compHom_zero_left]) (fun g fg _ ihf ↦ ?_) f
  simp only [compHom_add_left, ihf]; congr 1
  refine hom_ind (fun w ↦ compHom hmul (compHom hmul (mkSingle W X g fg) w) l =
      compHom hmul (mkSingle W X g fg) (compHom hmul w l))
    (by rw [compHom_zero_right, compHom_zero_left, compHom_zero_left, compHom_zero_right])
    (fun h kh _ ihk ↦ ?_) k
  simp only [compHom_add_right, compHom_add_left, ihk]; congr 1
  refine hom_ind (fun w ↦ compHom hmul (compHom hmul (mkSingle W X g fg) (mkSingle X Y h kh)) w =
      compHom hmul (mkSingle W X g fg) (compHom hmul (mkSingle X Y h kh) w))
    (by rw [compHom_zero_right, compHom_zero_right, compHom_zero_right]) (fun m lm _ ihl ↦ ?_) l
  rw [compHom_add_right, compHom_add_right, compHom_add_right, ihl]; congr 1
  simp only [compHom_single_single]
  refine single_congr (mul_assoc g h m) _ _ ?_
  have hc := functor_map_congr (hmul g.1 h.1).symm lm
  simp only [Functor.comp_obj, Functor.comp_map] at hc
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]; congr 2
  exact (Category.assoc _ _ _).symm.trans ((hc =≫ _).trans (by simp))

/-- Small category structure on `AdditiveCrossedProduct C act H` for a strict `G`-action. -/
@[expose, instance_reducible]
noncomputable def instCat (h1 : act 1 = 𝟭 C) (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g) :
    Category.{uA} (AdditiveCrossedProduct C act H) where
  Hom := Hom
  id X := mkSingle X X 1 (eqToHom (congrArg (fun F : C ⥤ C ↦ F.obj X.obj) h1.symm))
  comp := compHom hmul
  id_comp := by intro _ _ f; exact compHom_id_left h1 hmul f
  comp_id := by intro _ _ f; exact compHom_id_right h1 hmul f
  assoc := by intro _ _ _ _ f k l; exact compHom_assoc hmul f k l

/-- Preadditive structure on `AdditiveCrossedProduct C act H`. -/
@[expose, instance_reducible]
noncomputable def preadditive (h1 : act 1 = 𝟭 C)
    (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g) :
    @Preadditive (AdditiveCrossedProduct C act H) (instCat h1 hmul) :=
  let _ : Category.{uA} (AdditiveCrossedProduct C act H) := instCat h1 hmul
  { homGroup := fun X Y ↦ inferInstanceAs (AddCommGroup (Hom X Y))
    add_comp := by intro _ _ _ f₁ f₂ k; exact compHom_add_left hmul f₁ f₂ k
    comp_add := by intro _ _ _ f k₁ k₂; exact compHom_add_right hmul f k₁ k₂ }

/-- Finite biproducts on `AdditiveCrossedProduct C act H`, inherited objectwise from `C`. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] (h1 : act 1 = 𝟭 C)
    (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g) :
    @HasFiniteBiproducts (AdditiveCrossedProduct C act H) (instCat h1 hmul)
      (@Preadditive.preadditiveHasZeroMorphisms _ (instCat h1 hmul) (preadditive h1 hmul)) := by
  classical
  let _ : Category.{uA} (AdditiveCrossedProduct C act H) := instCat h1 hmul
  let _ : Preadditive (AdditiveCrossedProduct C act H) := preadditive h1 hmul
  refine ⟨fun n ↦ ⟨fun F ↦ ?_⟩⟩
  let e1 (A : C) : A ⟶ (act 1).obj A := eqToHom (congrArg (fun K : C ⥤ C ↦ K.obj A) h1.symm)
  have hcomp1 {A B D : C} (u : A ⟶ B) (v : B ⟶ D) :
      compHom hmul (mkSingle (H := H) ⟨A⟩ ⟨B⟩ 1 (u ≫ e1 B))
        (mkSingle (H := H) ⟨B⟩ ⟨D⟩ 1 (v ≫ e1 D)) =
        mkSingle (H := H) ⟨A⟩ ⟨D⟩ 1 ((u ≫ v) ≫ e1 D) := by
    rw [compHom_single_single]; refine single_congr (one_mul 1) _ _ ?_
    have hc := functor_map_congr h1.symm (v ≫ e1 D)
    simp only [Functor.id_obj, Functor.id_map] at hc
    simp only [e1, Subgroup.coe_one, Category.assoc, ← Category.assoc (eqToHom _) ((act 1).map _),
      hc, eqToHom_trans]
  let ptX : AdditiveCrossedProduct C act H := ⟨biproduct fun i ↦ (F i).obj⟩
  let bc : Bicone F :=
    { pt := ptX
      π := fun j ↦ mkSingle ptX (F j) 1 (biproduct.π (fun i ↦ (F i).obj) j ≫ e1 _)
      ι := fun j ↦ mkSingle (F j) ptX 1 (biproduct.ι (fun i ↦ (F i).obj) j ≫ e1 _)
      ι_π := fun j j' ↦ by
        change compHom hmul _ _ = _; rw [hcomp1]; split_ifs with h
        · subst h; simp [e1]; rfl
        · rw [biproduct.ι_π_ne _ h, zero_comp]; exact DFinsupp.single_zero 1 }
  refine hasBiproduct_of_total bc ?_
  have ht : ∀ j : Fin n, bc.π j ≫ bc.ι j = mkSingle ptX ptX 1
      ((biproduct.π (fun i ↦ (F i).obj) j ≫ biproduct.ι (fun i ↦ (F i).obj) j) ≫ e1 _) :=
    fun _ ↦ hcomp1 _ _
  have hsum : (∑ j : Fin n, mkSingle ptX ptX 1
      ((biproduct.π (fun i ↦ (F i).obj) j ≫ biproduct.ι (fun i ↦ (F i).obj) j) ≫ e1 _)) =
      mkSingle ptX ptX 1
        (∑ j : Fin n, (biproduct.π (fun i ↦ (F i).obj) j ≫ biproduct.ι (fun i ↦ (F i).obj) j) ≫
          e1 _) :=
    (map_sum (DFinsupp.singleAddHom (β := fun i : H ↦ ptX.obj ⟶ (act i.1).obj ptX.obj) 1) _ _).symm
  simp_rw [ht]; rw [hsum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]; rfl

/-- Subgroup inclusion additive map `Hom_H X Y →+ Hom_⊤ ⟨X.obj⟩ ⟨Y.obj⟩`. -/
noncomputable def inclMap {X Y : AdditiveCrossedProduct C act H} :
    Hom X Y →+ Hom (⟨X.obj⟩ : AdditiveCrossedProduct C act (⊤ : Subgroup G)) ⟨Y.obj⟩ := by
  classical
  exact DFinsupp.sumAddHom fun h ↦
    DFinsupp.singleAddHom (β := fun i : (⊤ : Subgroup G) ↦ X.obj ⟶ (act i.1).obj Y.obj)
      ⟨h.1, trivial⟩

omit [∀ g, (act g).Additive] in
private lemma inclMap_single (X Y : AdditiveCrossedProduct C act H) (h : H)
    (fh : X.obj ⟶ (act h.1).obj Y.obj) :
    inclMap (mkSingle X Y h fh) =
      mkSingle (H := ⊤) ⟨X.obj⟩ ⟨Y.obj⟩ ⟨h.1, trivial⟩ fh := by
  classical simp [inclMap, mkSingle]

/-- Subgroup inclusion functor `C ⋊_act H ⥤ C ⋊_act ⊤`. -/
noncomputable def inclFunctor (h1 : act 1 = 𝟭 C)
    (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g) (H : Subgroup G) :
    @Functor _ (instCat (H := H) h1 hmul) _ (instCat (H := ⊤) h1 hmul) :=
  let _ : Category.{uA} (AdditiveCrossedProduct C act H) := instCat h1 hmul
  let _ : Category.{uA} (AdditiveCrossedProduct C act (⊤ : Subgroup G)) := instCat h1 hmul
  { obj := fun X ↦ ⟨X.obj⟩, map := fun f ↦ inclMap f
    map_id := by intro X; exact inclMap_single X X 1 _
    map_comp := by
      classical intro X Y Z (f : Hom X Y) (k : Hom Y Z)
      refine hom_ind (fun w ↦ inclMap (compHom hmul w k) = compHom hmul (inclMap w) (inclMap k))
        (by simp [compHom_zero_left]) (fun g fg _ ihf ↦ ?_) f
      simp only [compHom_add_left, map_add, ihf]; congr 1
      refine hom_ind (fun w ↦ inclMap (compHom hmul (mkSingle X Y g fg) w) =
          compHom hmul (inclMap (mkSingle X Y g fg)) (inclMap w))
        (by simp [compHom_zero_right]) (fun h kh _ ihk ↦ ?_) k
      simp only [compHom_add_right, map_add, ihk]; congr 1
      simp only [compHom_single_single, inclMap_single]; rfl }

/-- Split Grothendieck group $K_0(\mathrm{Idem}(\mathcal{C} \rtimes_{\mathrm{act}} H))$ of the
Karoubi idempotent completion of the additive crossed-product category `C ⋊_act H`. -/
noncomputable abbrev KaroubiK0 [HasFiniteBiproducts C] (h1 : act 1 = 𝟭 C)
    (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g) (H : Subgroup G) : Type uA :=
  let _ := instCat (H := H) h1 hmul
  let _ := preadditive (H := H) h1 hmul
  let _ := hasFiniteBiproducts (C := C) (H := H) h1 hmul
  let _ := hasBinaryBiproducts_of_finite_biproducts
    (Idempotents.Karoubi (AdditiveCrossedProduct C act H))
  SplitK0.{uA} (Idempotents.Karoubi (AdditiveCrossedProduct C act H))

/-- Induced split-`K_0` homomorphism `K_0(Idem(C ⋊_act H)) →+ K_0(Idem(C ⋊_act G))` along subgroup
inclusion `H ≤ ⊤`. -/
noncomputable def karoubiInclK0Hom [HasFiniteBiproducts C] (h1 : act 1 = 𝟭 C)
    (hmul : ∀ g h : G, act (g * h) = act h ⋙ act g) (H : Subgroup G) :
    KaroubiK0 (C := C) (act := act) h1 hmul H →+
      KaroubiK0 (C := C) (act := act) h1 hmul (⊤ : Subgroup G) :=
  let _ := instCat (H := H) h1 hmul
  let _ := preadditive (H := H) h1 hmul
  let _ := hasFiniteBiproducts (C := C) (H := H) h1 hmul
  let _ := hasBinaryBiproducts_of_finite_biproducts
    (Idempotents.Karoubi (AdditiveCrossedProduct C act H))
  let _ := instCat (H := (⊤ : Subgroup G)) h1 hmul
  let _ := preadditive (H := (⊤ : Subgroup G)) h1 hmul
  let _ := hasFiniteBiproducts (C := C) (H := (⊤ : Subgroup G)) h1 hmul
  let _ := hasBinaryBiproducts_of_finite_biproducts
    (Idempotents.Karoubi (AdditiveCrossedProduct C act (⊤ : Subgroup G)))
  let ι : AdditiveCrossedProduct C act H ⥤ AdditiveCrossedProduct C act (⊤ : Subgroup G) :=
    inclFunctor (C := C) (act := act) h1 hmul H
  have _ : ι.Additive := ⟨by intro _ _ f₁ f₂; exact map_add inclMap f₁ f₂⟩
  let ιK : Idempotents.Karoubi (AdditiveCrossedProduct C act H) ⥤
      Idempotents.Karoubi (AdditiveCrossedProduct C act (⊤ : Subgroup G)) :=
    { obj := fun P ↦ ⟨ι.obj P.X, ι.map P.p, by rw [← ι.map_comp, P.idem]⟩
      map := fun {P Q} f ↦ ⟨ι.map f.f, by dsimp only; rw [← ι.map_comp, ← ι.map_comp, f.comm]⟩
      map_id := by intro _; exact Idempotents.Karoubi.Hom.ext rfl
      map_comp := by intro _ _ _ f g; exact Idempotents.Karoubi.Hom.ext (ι.map_comp f.f g.f) }
  have _ : ιK.Additive := ⟨by intro _ _ _ _; exact Idempotents.Karoubi.Hom.ext ι.map_add⟩
  SplitK0.map ιK
end AdditiveCrossedProduct
end AdditiveCrossedProductSection
end AlgebraicKLInvariants

end PaperLib
