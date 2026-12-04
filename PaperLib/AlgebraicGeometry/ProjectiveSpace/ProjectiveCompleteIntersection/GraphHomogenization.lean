module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.SecantVariety
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import PaperLib.RingTheory.Jacobian.ZariskiTangent
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.FieldTheory.IsAlgClosed.Projective
import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
import PaperLib.RingTheory.Regular.Permutability
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Graph Homogenization, Graded Regularity, and the Projective Complete Intersection Dichotomy

For homogeneous `P : Fin s → MvPolynomial (Fin m) R` of degree `d ≥ 1`, this module develops the
affine and homogenized graph equations in `R[Z, X, Y]`, proves regularity lifting, Laurent-kernel
primality, irrelevant saturation, Jacobian transversality on `{Z ≠ 0}`, the field regularity
criterion, the five-way projective complete intersection dichotomy over algebraically closed
fields (`2 ≤ d`), and concrete quadratic witnesses over `ℚ` and `ℂ` under standard Lean axioms.

## Main declarations

* Definitions & ideals: `graphVarEquivFin`, `graphAffinePoly`, `graphAffineIdeal`,
  `graphHomogPoly`, `graphHomogIdeal`, `graphHomogHomogeneousIdeal`, `baseIdeal`, `dehomogZ`,
  `homogenizeZ`, `graphLaurentAlgHom`.
* Regularity & saturation: `isRegular_Z_cons_graphHomogPoly`, `isRegular_graphHomogPoly`,
  `isSMulRegular_Z_quotient_graphHomogIdeal`, `graphHomogIdeal_eq_ker_graphLaurentAlgHom`,
  `isPrime_graphHomogIdeal`, `isSaturated_graphHomogHomogeneousIdeal`,
  `homogenizeZ_mem_graphHomogIdeal`, `isRegular_mvPolynomial_iff_ringKrullDim_add_eq`,
  `isRegular_mvPolynomial_iff_ringKrullDim_eq_sub`, `not_isRegular_mvPolynomial_of_lt`.
* Jacobian & dichotomy: `eval_pderiv_inr_inr_graphHomogPoly`,
  `linearIndependent_jacobiRow_graphHomogPoly`, `rank_jacobiMatrixAt_graphHomogPoly`,
  `finrank_zariskiTangentSubspace_graphHomogPoly`, `finrank_iInter_ker_jacobiRow_graphHomogPoly`,
  `projGraphClosure`, `graphHomogZeroLocus`, `baseGraphZeroLocus`,
  `bijOn_projHyperplaneMap_baseGraphZeroLocus`, `affineConeDim_projGraphClosure`,
  `affineConeDim_baseGraphZeroLocus_eq_iff`, `graphHomogZeroLocus_eq_projGraphClosure_tfae`.
* Witnesses: `ciWitnessPoly`, `nonCIWitnessPoly`, `isRegular_ciWitnessPoly_rat`,
  `isPrime_and_isSaturated_graphHomogIdeal_ciWitness_rat`,
  `affineConeDim_and_graphHomogZeroLocus_eq_ciWitness_complex`,
  `not_isRegular_nonCIWitnessPoly_rat`, `not_isSMulRegular_Z_nonCIWitness_rat`,
  `affineConeDim_and_graphHomogZeroLocus_ne_nonCIWitness_complex`.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977.
  DOI: `10.1007/978-1-4757-3849-0`.
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer, 1995. DOI: `10.1007/978-1-4612-5350-1`.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics **39**,
  Cambridge University Press, 1998. DOI: `10.1017/cbo9780511608681`.
-/

public section
open MvPolynomial Projectivization RingTheory.Sequence
open scoped LinearAlgebra.Projectivization
namespace PaperLib.AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
/-! ### 1. Coordinate equivalences, graph polynomials, ideals, and Laurent homomorphism -/
section Definitions
/-- Canonical coordinate equivalence `Unit ⊕ Fin m ⊕ Fin s ≃ Fin (1 + m + s)`. -/
def graphVarEquivFin (m s : ℕ) : (Unit ⊕ Fin m ⊕ Fin s) ≃ Fin (1 + m + s) :=
  let u1 : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ (), left_inv := fun ⟨⟩ ↦ rfl,
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  ((Equiv.sumAssoc Unit (Fin m) (Fin s)).symm.trans (Equiv.sumCongr (Equiv.sumCongr u1
    (Equiv.refl _)) (Equiv.refl _))).trans ((Equiv.sumCongr finSumFinEquiv
      (Equiv.refl _)).trans finSumFinEquiv)
@[simp] theorem graphVarEquivFin_inl (m s : ℕ) :
    graphVarEquivFin m s (Sum.inl ()) = 0 := by ext; simp [graphVarEquivFin]
@[simp] theorem graphVarEquivFin_inr_inl (m s : ℕ) (i : Fin m) :
    (graphVarEquivFin m s (Sum.inr (Sum.inl i)) : ℕ) = 1 + i := by simp [graphVarEquivFin]
@[simp] theorem graphVarEquivFin_inr_inr (m s : ℕ) (j : Fin s) :
    (graphVarEquivFin m s (Sum.inr (Sum.inr j)) : ℕ) = 1 + m + j := by simp [graphVarEquivFin]
variable {m s : ℕ} {R : Type*}
/-- Affine graph defining polynomial `P j (X) - Y_j` in `MvPolynomial (Fin m ⊕ Fin s) R`. -/
noncomputable def graphAffinePoly [CommRing R] (P : Fin s → MvPolynomial (Fin m) R) (j : Fin s) :
    MvPolynomial (Fin m ⊕ Fin s) R := rename Sum.inl (P j) - X (Sum.inr j)
theorem graphAffinePoly_def [CommRing R] (P : Fin s → MvPolynomial (Fin m) R) (j : Fin s) :
    graphAffinePoly P j = rename Sum.inl (P j) - X (Sum.inr j) := by rfl
/-- Ideal generated by the affine graph defining equations `P j (X) - Y_j`. -/
noncomputable def graphAffineIdeal [CommRing R] (P : Fin s → MvPolynomial (Fin m) R) :
    Ideal (MvPolynomial (Fin m ⊕ Fin s) R) := Ideal.span (Set.range (graphAffinePoly P))
theorem graphAffineIdeal_def [CommRing R] (P : Fin s → MvPolynomial (Fin m) R) :
    graphAffineIdeal P = Ideal.span (Set.range (graphAffinePoly P)) := by rfl
/-- Kernel identification `graphAffineIdeal P = RingHom.ker (aeval (Sum.elim X P))`. -/
theorem graphAffineIdeal_eq_ker_aeval [CommRing R] (P : Fin s → MvPolynomial (Fin m) R) :
    graphAffineIdeal P = RingHom.ker (aeval (Sum.elim X P)).toRingHom := by
  have hker := ker_aeval_sumElim P
  change RingHom.ker (aeval (Sum.elim X P)).toRingHom = _ at hker; rw [graphAffineIdeal_def, hker]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, graphAffinePoly_def, ← neg_sub]
    exact Submodule.neg_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩; dsimp only; rw [SetLike.mem_coe, ← neg_sub]
    exact Submodule.neg_mem _ (Ideal.subset_span (s := Set.range (graphAffinePoly P)) ⟨j, rfl⟩)
/-- Homogenized graph polynomial `P j (X) - Y_j * Z ^ (d - 1)` (`Z := X (Sum.inl ())`). -/
noncomputable def graphHomogPoly [CommRing R] (d : ℕ) (P : Fin s → MvPolynomial (Fin m) R)
    (j : Fin s) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R :=
  rename (Sum.inr ∘ Sum.inl) (P j) - X (Sum.inr (Sum.inr j)) * X (Sum.inl ()) ^ (d - 1)
theorem graphHomogPoly_def [CommRing R] (d : ℕ) (P : Fin s → MvPolynomial (Fin m) R) (j : Fin s) :
    graphHomogPoly d P j =
      rename (Sum.inr ∘ Sum.inl) (P j) - X (Sum.inr (Sum.inr j)) * X (Sum.inl ()) ^ (d - 1) := by
  rfl
/-- `graphHomogPoly d P j` is homogeneous of degree `d` when `1 ≤ d` and `P` is degree `d`. -/
theorem graphHomogPoly_isHomogeneous [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) R} (hP : ∀ j, (P j).IsHomogeneous d) (j : Fin s) :
    (graphHomogPoly d P j).IsHomogeneous d := by
  rw [graphHomogPoly_def]; refine ((hP j).rename_isHomogeneous).sub ?_
  simpa [Nat.add_sub_cancel' hd] using
    (isHomogeneous_X R (Sum.inr (Sum.inr j))).mul (isHomogeneous_X_pow (Sum.inl ()) (d - 1))
/-- Ideal generated by the homogenized graph polynomials `graphHomogPoly d P j`. -/
noncomputable def graphHomogIdeal [CommRing R] (d : ℕ) (P : Fin s → MvPolynomial (Fin m) R) :
    Ideal (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R) := Ideal.span (Set.range (graphHomogPoly d P))
theorem graphHomogIdeal_def [CommRing R] (d : ℕ) (P : Fin s → MvPolynomial (Fin m) R) :
    graphHomogIdeal d P = Ideal.span (Set.range (graphHomogPoly d P)) := by rfl
/-- Homogeneity of `graphHomogIdeal d P` when `1 ≤ d` and `P` is homogeneous of degree `d`. -/
theorem isHomogeneous_graphHomogIdeal [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) R} (hP : ∀ j, (P j).IsHomogeneous d) :
    (graphHomogIdeal d P).IsHomogeneous (homogeneousSubmodule (Unit ⊕ Fin m ⊕ Fin s) R) :=
  Ideal.homogeneous_span _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨d, graphHomogPoly_isHomogeneous hd hP j⟩)
/-- Bundled `HomogeneousIdeal` corresponding to `graphHomogIdeal d P`. -/
noncomputable def graphHomogHomogeneousIdeal [CommRing R] (d : ℕ)
    (P : Fin s → MvPolynomial (Fin m) R) (hd : 1 ≤ d) (hP : ∀ j, (P j).IsHomogeneous d) :
    HomogeneousIdeal (homogeneousSubmodule (Unit ⊕ Fin m ⊕ Fin s) R) :=
  ⟨graphHomogIdeal d P, isHomogeneous_graphHomogIdeal hd hP⟩
@[simp] theorem toIdeal_graphHomogHomogeneousIdeal [CommRing R] (d : ℕ)
    (P : Fin s → MvPolynomial (Fin m) R) (hd : 1 ≤ d) (hP : ∀ j, (P j).IsHomogeneous d) :
    (graphHomogHomogeneousIdeal d P hd hP).toIdeal = graphHomogIdeal d P := by rfl
/-- Base ideal `Ideal.span (Set.range P)` in `MvPolynomial (Fin m) R`. -/
noncomputable def baseIdeal [CommSemiring R] (P : Fin s → MvPolynomial (Fin m) R) :
    Ideal (MvPolynomial (Fin m) R) := Ideal.span (Set.range P)
theorem baseIdeal_def [CommSemiring R] (P : Fin s → MvPolynomial (Fin m) R) :
    baseIdeal P = Ideal.span (Set.range P) := by rfl
/-- If each `P j` is homogeneous of degree `d j`, then `baseIdeal P` is homogeneous. -/
theorem isHomogeneous_baseIdeal [CommSemiring R] {d : Fin s → ℕ}
    {P : Fin s → MvPolynomial (Fin m) R} (hP : ∀ j, (P j).IsHomogeneous (d j)) :
    (baseIdeal P).IsHomogeneous (homogeneousSubmodule (Fin m) R) :=
  Ideal.homogeneous_span _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨d j, hP j⟩)
/-- Dehomogenization `Z ↦ 1` from `R[Z, X, Y]` to `R[X, Y]`. -/
noncomputable def dehomogZ [CommRing R] :
    MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R →ₐ[R] MvPolynomial (Fin m ⊕ Fin s) R :=
  aeval (Sum.elim (fun _ ↦ 1) X)
@[simp] theorem dehomogZ_X_inl [CommRing R] :
    dehomogZ (m := m) (s := s) (R := R) (X (Sum.inl ())) = 1 := by simp [dehomogZ]
@[simp] theorem dehomogZ_X_inr [CommRing R] (u : Fin m ⊕ Fin s) :
    dehomogZ (m := m) (s := s) (R := R) (X (Sum.inr u)) = X u := by simp [dehomogZ]
@[simp] theorem dehomogZ_rename_inr [CommRing R] (f : MvPolynomial (Fin m ⊕ Fin s) R) :
    dehomogZ (rename Sum.inr f) = f := by
  rw [dehomogZ, aeval_rename, show (Sum.elim (fun _ : Unit ↦ (1 : MvPolynomial (Fin m ⊕ Fin s) R))
    X ∘ Sum.inr) = X from rfl, aeval_X_left_apply]
@[simp] theorem dehomogZ_rename_inr_inl [CommRing R] (p : MvPolynomial (Fin m) R) :
    dehomogZ (m := m) (s := s) (rename (Sum.inr ∘ Sum.inl) p) = rename Sum.inl p :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp : dehomogZ.comp (rename
    (Sum.inr ∘ Sum.inl)) = (rename Sum.inl : MvPolynomial (Fin m) R →ₐ[R] _)) p
@[simp] theorem dehomogZ_graphHomogPoly [CommRing R] (d : ℕ) (P : Fin s → MvPolynomial (Fin m) R)
    (j : Fin s) : dehomogZ (graphHomogPoly d P j) = graphAffinePoly P j := by
  simp [graphHomogPoly_def, graphAffinePoly_def]
/-- Explicit homogenization of `f` w.r.t. `Z := X (Sum.inl ())` of degree `f.totalDegree`. -/
noncomputable def homogenizeZ [CommRing R] (f : MvPolynomial (Fin m ⊕ Fin s) R) :
    MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R := ∑ k ∈ Finset.range (f.totalDegree + 1),
  homogeneousComponent k (rename Sum.inr f) * X (Sum.inl ()) ^ (f.totalDegree - k)
theorem homogenizeZ_def [CommRing R] (f : MvPolynomial (Fin m ⊕ Fin s) R) : homogenizeZ f =
    ∑ k ∈ Finset.range (f.totalDegree + 1),
      homogeneousComponent k (rename Sum.inr f) * X (Sum.inl ()) ^ (f.totalDegree - k) := by rfl
/-- `homogenizeZ f` is homogeneous of degree `f.totalDegree`. -/
theorem homogenizeZ_isHomogeneous [CommRing R] (f : MvPolynomial (Fin m ⊕ Fin s) R) :
    (homogenizeZ f).IsHomogeneous f.totalDegree := IsHomogeneous.sum _ _ _ fun k hk ↦ by
  simpa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))] using
    (homogeneousComponent_isHomogeneous k (rename Sum.inr f)).mul
      (isHomogeneous_X_pow (R := R) (Sum.inl ()) (f.totalDegree - k))
/-- Dehomogenizing `homogenizeZ f` at `Z = 1` recovers `f`. -/
@[simp] theorem dehomogZ_homogenizeZ [CommRing R] (f : MvPolynomial (Fin m ⊕ Fin s) R) :
    dehomogZ (homogenizeZ f) = f := by
  simp only [homogenizeZ_def, map_sum, map_mul, map_pow, dehomogZ_X_inl, one_pow, mul_one]
  rw [← map_sum, ← Finset.sum_subset (Finset.range_subset_range.mpr
    (Nat.succ_le_succ (totalDegree_rename_le Sum.inr f))), sum_homogeneousComponent,
    dehomogZ_rename_inr]
  intro k _ hk; exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hk)
/-- Laurent parametrization `R[Z, X, Y] →ₐ[R] (R[X])[T; T⁻¹]`. -/
noncomputable def graphLaurentAlgHom [CommRing R] (d : ℕ) (P : Fin s → MvPolynomial (Fin m) R) :
    MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R →ₐ[R] LaurentPolynomial (MvPolynomial (Fin m) R) :=
  aeval fun v ↦ match v with
    | Sum.inl () => LaurentPolynomial.T 1
    | Sum.inr (Sum.inl i) => LaurentPolynomial.C (X i)
    | Sum.inr (Sum.inr j) => LaurentPolynomial.C (P j) * LaurentPolynomial.T (-(d - 1 : ℤ))
@[simp] theorem graphLaurentAlgHom_X_inl [CommRing R] (d : ℕ) (P : Fin s → MvPolynomial (Fin m) R) :
    graphLaurentAlgHom d P (X (Sum.inl ())) = LaurentPolynomial.T 1 := by simp [graphLaurentAlgHom]
@[simp] theorem graphLaurentAlgHom_X_inr_inl [CommRing R] (d : ℕ)
    (P : Fin s → MvPolynomial (Fin m) R) (i : Fin m) :
    graphLaurentAlgHom d P (X (Sum.inr (Sum.inl i))) = LaurentPolynomial.C (X i) := by
  simp [graphLaurentAlgHom]
@[simp] theorem graphLaurentAlgHom_X_inr_inr [CommRing R] (d : ℕ)
    (P : Fin s → MvPolynomial (Fin m) R) (j : Fin s) :
    graphLaurentAlgHom d P (X (Sum.inr (Sum.inr j))) =
      LaurentPolynomial.C (P j) * LaurentPolynomial.T (-(d - 1 : ℤ)) := by simp [graphLaurentAlgHom]
@[simp] theorem graphLaurentAlgHom_rename_inr_inl [CommRing R] (d : ℕ)
    (P : Fin s → MvPolynomial (Fin m) R) (p : MvPolynomial (Fin m) R) :
    graphLaurentAlgHom d P (rename (Sum.inr ∘ Sum.inl) p) = LaurentPolynomial.C p :=
  let ψ : MvPolynomial (Fin m) R →ₐ[R] LaurentPolynomial (MvPolynomial (Fin m) R) :=
    { toRingHom := LaurentPolynomial.C, commutes' := fun r ↦ by
        change LaurentPolynomial.C (algebraMap R _ r) = algebraMap R _ r
        rw [LaurentPolynomial.algebraMap_apply] }
  AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [ψ] :
    (graphLaurentAlgHom d P).comp (rename (Sum.inr ∘ Sum.inl)) = ψ) p
@[simp] theorem graphLaurentAlgHom_graphHomogPoly [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (P : Fin s → MvPolynomial (Fin m) R) (j : Fin s) :
    graphLaurentAlgHom d P (graphHomogPoly d P j) = 0 := by
  rw [graphHomogPoly_def, map_sub, map_mul, map_pow, graphLaurentAlgHom_rename_inr_inl,
    graphLaurentAlgHom_X_inr_inr, graphLaurentAlgHom_X_inl, LaurentPolynomial.T_pow, mul_one,
    LaurentPolynomial.mul_T_assoc, show -(d - 1 : ℤ) + ((d - 1 : ℕ) : ℤ) = 0 by omega,
    LaurentPolynomial.T_zero, mul_one, sub_self]
/-- For `1 ≤ d`, `graphHomogIdeal d P ≤ RingHom.ker (graphLaurentAlgHom d P)`. -/
theorem graphHomogIdeal_le_ker_graphLaurentAlgHom [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (P : Fin s → MvPolynomial (Fin m) R) :
    graphHomogIdeal d P ≤ RingHom.ker (graphLaurentAlgHom d P).toRingHom :=
  Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; simp [RingHom.mem_ker,
    graphLaurentAlgHom_graphHomogPoly hd])
end Definitions
/-! ### 2. Regularity, graded permutability, primality, saturation, and field criterion -/
section RegularityAndPermutability
private noncomputable def quotZAlgHom {m s : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R →ₐ[R] MvPolynomial (Fin m ⊕ Fin s) R :=
  aeval (Sum.elim (fun _ ↦ 0) X)
private lemma quotZAlgHom_surjective {m s : ℕ} {R : Type*} [CommRing R] :
    Function.Surjective (quotZAlgHom (m := m) (s := s) (R := R)) := fun f ↦
  ⟨rename Sum.inr f, by rw [quotZAlgHom, aeval_rename]; exact aeval_X_left_apply f⟩
private lemma sub_rename_inr_quotZAlgHom_mem {m s : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R) : f - rename Sum.inr (quotZAlgHom f) ∈
      Ideal.span {(X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R)} := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp [quotZAlgHom]
  | add g h ihg ihh =>
    rw [show (g + h) - rename Sum.inr (quotZAlgHom (g + h)) = (g - rename Sum.inr (quotZAlgHom g)) +
      (h - rename Sum.inr (quotZAlgHom h)) by simp only [map_add]; ring]
    exact Ideal.add_mem _ ihg ihh
  | mul_X g v ihg => cases v with
    | inl u => cases u; simp only [quotZAlgHom, map_mul, aeval_X, Sum.elim_inl, mul_zero,
        map_zero, sub_zero]; exact Ideal.mul_mem_left _ g (Ideal.subset_span rfl)
    | inr u => rw [map_mul, show quotZAlgHom (m := m) (s := s) (R := R) (X (Sum.inr u)) = X u by
        simp [quotZAlgHom], map_mul, rename_X, ← sub_mul]; exact Ideal.mul_mem_right _ _ ihg
private lemma ker_quotZAlgHom {m s : ℕ} {R : Type*} [CommRing R] :
    RingHom.ker (quotZAlgHom (m := m) (s := s) (R := R)).toRingHom =
      Ideal.span {(X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R)} :=
  le_antisymm (fun f hf ↦ by
    have h := sub_rename_inr_quotZAlgHom_mem f; change quotZAlgHom f = 0 at hf
    rwa [hf, map_zero, sub_zero] at h) (Ideal.span_le.mpr fun _ h ↦ by
      rw [Set.mem_singleton_iff.mp h]; simp [RingHom.mem_ker, quotZAlgHom])
private lemma isRegular_rename_inl_of_isRegular {m s : ℕ} {R : Type*} [CommRing R]
    {P : Fin s → MvPolynomial (Fin m) R} (hP : IsRegular (MvPolynomial (Fin m) R) (List.ofFn P)) :
    IsRegular (MvPolynomial (Fin m ⊕ Fin s) R)
      (List.ofFn fun j ↦ rename (Sum.inl : Fin m → Fin m ⊕ Fin s) (P j)) := by
  let A := MvPolynomial (Fin m) R; have : Nontrivial A := hP.nontrivial
  have : Module.Free A (MvPolynomial (Fin s) A) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials (Fin s) A)
  have : Nontrivial (MvPolynomial (Fin s) A) := inferInstance
  have : Module.FaithfullyFlat A (MvPolynomial (Fin s) A) := inferInstance
  let e := (sumAlgEquiv R (Fin s) (Fin m)).symm.trans (renameEquiv R (Equiv.sumComm _ _))
  have heC : ∀ p : A, e (algebraMap A (MvPolynomial (Fin s) A) p) = rename Sum.inl p := fun p ↦ by
    have h1 := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr R (Fin s) (Fin m)) p
    have h2 := (sumAlgEquiv R (Fin s) (Fin m)).injective (by simpa using h1.symm :
      sumAlgEquiv R (Fin s) (Fin m) ((sumAlgEquiv R (Fin s) (Fin m)).symm
        (algebraMap A (MvPolynomial (Fin s) A) p)) = _)
    simp only [e, AlgEquiv.trans_apply, h2, renameEquiv_apply]
    change rename (Equiv.sumComm (Fin s) (Fin m)) (rename Sum.inr p) = _; rw [rename_rename]; rfl
  have hfor : List.Forall₂ (fun (r : MvPolynomial (Fin s) A) (s' : MvPolynomial (Fin m ⊕ Fin s) R)
      ↦ ∀ x, e.toAddEquiv (r • x) = s' • e.toAddEquiv x)
      ((List.ofFn P).map (algebraMap A (MvPolynomial (Fin s) A)))
      (List.ofFn fun j ↦ rename (Sum.inl : Fin m → Fin m ⊕ Fin s) (P j)) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun j _ x ↦ by
      change e (algebraMap A _ (P j) * x) = rename Sum.inl (P j) * e x; rw [map_mul, heC (P j)]
  exact (e.toAddEquiv.isRegular_congr hfor).mp (hP.of_faithfullyFlat (S := MvPolynomial (Fin s) A))

private lemma isRegular_graphAffinePoly_of_nontrivial {m s : ℕ} {R : Type*} [CommRing R]
    [Nontrivial R] (P : Fin s → MvPolynomial (Fin m) R) :
    IsRegular (MvPolynomial (Fin m ⊕ Fin s) R) (List.ofFn (graphAffinePoly P)) := by
  let g : MvPolynomial (Fin m ⊕ Fin s) R →ₐ[R] MvPolynomial (Fin m ⊕ Fin s) R :=
    aeval (Sum.elim (fun i ↦ X (Sum.inl i)) (fun j ↦ graphAffinePoly P j))
  have hgg : g.comp g = AlgHom.id R (MvPolynomial (Fin m ⊕ Fin s) R) := by
    apply MvPolynomial.algHom_ext; rintro (i | j)
    · simp [g]
    · have hg_inl : g.comp (rename Sum.inl) =
          (rename Sum.inl : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m ⊕ Fin s) R) :=
        MvPolynomial.algHom_ext fun i ↦ by simp [g]
      have hinl := AlgHom.congr_fun hg_inl (P j); rw [AlgHom.comp_apply] at hinl
      have hX_inr : g (X (Sum.inr j)) = graphAffinePoly P j := by simp [g]
      rw [AlgHom.comp_apply, AlgHom.id_apply, hX_inr, graphAffinePoly_def, map_sub, hinl, hX_inr,
        graphAffinePoly_def]; ring
  let e := AlgEquiv.ofAlgHom g g hgg hgg
  have hfor : List.Forall₂ (fun (r s' : MvPolynomial (Fin m ⊕ Fin s) R) ↦
      ∀ x, e.toAddEquiv (r • x) = s' • e.toAddEquiv x)
      ((List.finRange s).map (fun j : Fin s ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin s) R)))
      (List.ofFn (graphAffinePoly P)) := by
    rw [← List.ofFn_eq_map (f := fun j : Fin s ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin s) R)),
      List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun j _ x ↦ by
      change e (X (Sum.inr j) * x) = graphAffinePoly P j * e x
      rw [map_mul, show e (X (Sum.inr j)) = graphAffinePoly P j by simp [e, g]]
  refine (e.toAddEquiv.isRegular_congr hfor).mp ?_
  rw [show (List.finRange s).map (fun j : Fin s ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin s) R))
      = ((List.finRange s).map (Sum.inr : Fin s → Fin m ⊕ Fin s)).map (X (R := R)) by
    simp [List.map_map, Function.comp_def]]
  exact isRegular_map_X _ ((List.nodup_finRange s).map Sum.inr_injective)

private lemma hrs_hom_Z_cons_graphHomogPoly {m s d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) R} (hP : ∀ j, (P j).IsHomogeneous d) :
    ∀ r ∈ X (Sum.inl ()) :: List.ofFn (graphHomogPoly d P),
      ∃ k ≥ 1, r ∈ homogeneousSubmodule (Unit ⊕ Fin m ⊕ Fin s) R k := fun r hr ↦ by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨1, le_rfl, isHomogeneous_X R _⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨d, hd, graphHomogPoly_isHomogeneous hd hP j⟩
/-- **Graph Regularity Lifting**: `List.ofFn P` regular and `1 ≤ d` implies
`X (Sum.inl ()) :: List.ofFn (graphHomogPoly d P)` is regular. -/
theorem isRegular_Z_cons_graphHomogPoly {m s d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) R} (hP : IsRegular (MvPolynomial (Fin m) R) (List.ofFn P)) :
    IsRegular (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R)
      (X (Sum.inl ()) :: List.ofFn (graphHomogPoly d P)) := by
  let S := MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R; let Z : S := X (Sum.inl ())
  have : Nontrivial (MvPolynomial (Fin m) R) := hP.nontrivial
  have hntR : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ zero_ne_one (by
    rw [← map_zero (C : R →+* MvPolynomial (Fin m) R), ← map_one (C : R →+* _), h01])⟩⟩
  rw [isRegular_cons_iff]
  refine ⟨(isWeaklyRegular_singleton_iff S Z).mp (isWeaklyRegular_map_X [Sum.inl ()] (by simp)), ?_⟩
  let e1 : QuotSMulTop Z S ≃ₗ[S] S ⧸ (Ideal.span {Z} : Ideal S) := Submodule.quotEquivOfEq _
    (Ideal.span {Z}) (by rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul,
      Ideal.mul_top])
  let e2 : (S ⧸ (Ideal.span {Z} : Ideal S)) ≃+* MvPolynomial (Fin m ⊕ Fin s) R :=
    (Ideal.quotEquivOfEq ker_quotZAlgHom.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (quotZAlgHom_surjective (m := m) (s := s)
        (R := R))).toRingEquiv
  let e : QuotSMulTop Z S ≃+ MvPolynomial (Fin m ⊕ Fin s) R := e1.toAddEquiv.trans e2.toAddEquiv
  have hfor : List.Forall₂
      (fun (r : S) (s' : MvPolynomial (Fin m ⊕ Fin s) R) ↦ ∀ x, e (r • x) = s' • e x)
      (List.ofFn (graphHomogPoly d P)) (List.ofFn fun j ↦ quotZAlgHom (graphHomogPoly d P j)) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun j _ x ↦ by
      induction x using Submodule.Quotient.induction_on with | H y =>
      change e2 (Ideal.Quotient.mk (Ideal.span {Z}) (graphHomogPoly d P j * y)) =
        quotZAlgHom (graphHomogPoly d P j) * e2 (Ideal.Quotient.mk (Ideal.span {Z}) y)
      rw [map_mul, map_mul]; congr 1
  rw [e.isRegular_congr hfor]
  have hP_ren : ∀ j, quotZAlgHom (m := m) (s := s) (R := R) (rename (Sum.inr ∘ Sum.inl) (P j)) =
      rename Sum.inl (P j) := fun j ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by
    simp [quotZAlgHom] : quotZAlgHom.comp (rename (Sum.inr ∘ Sum.inl)) =
      (rename Sum.inl : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m ⊕ Fin s) R)) (P j)
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · rw [show (fun j ↦ quotZAlgHom (graphHomogPoly 1 P j)) = graphAffinePoly P from funext fun j ↦ by
      simp only [graphHomogPoly_def, graphAffinePoly_def, map_sub, map_mul, map_pow]
      change quotZAlgHom (rename (Sum.inr ∘ Sum.inl) (P j)) - _ = _; rw [hP_ren j]
      simp [quotZAlgHom]]
    exact isRegular_graphAffinePoly_of_nontrivial P
  · rw [show (fun j ↦ quotZAlgHom (graphHomogPoly d P j)) = fun j ↦ rename Sum.inl (P j) from
      funext fun j ↦ by
        simp only [graphHomogPoly_def, map_sub, map_mul, map_pow]
        change quotZAlgHom (rename (Sum.inr ∘ Sum.inl) (P j)) - _ = _; rw [hP_ren j]
        simp [quotZAlgHom, zero_pow (by omega : d - 1 ≠ 0)]]
    exact isRegular_rename_inl_of_isRegular hP
/-- **Regularity of homogenized graph equations**: `List.ofFn (graphHomogPoly d P)` is regular. -/
theorem isRegular_graphHomogPoly {m s d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) R} (hP_hom : ∀ j, (P j).IsHomogeneous d)
    (hP_reg : IsRegular (MvPolynomial (Fin m) R) (List.ofFn P)) :
    IsRegular (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R) (List.ofFn (graphHomogPoly d P)) :=
  (isRegular_Z_cons_graphHomogPoly hd hP_reg).sublist_of_gradedRing
    (homogeneousSubmodule (Unit ⊕ Fin m ⊕ Fin s) R)
    (List.Sublist.cons _ (List.Sublist.refl _)) (hrs_hom_Z_cons_graphHomogPoly hd hP_hom)
/-- **Regularity of `Z` modulo `graphHomogIdeal d P`**: `X (Sum.inl ())` is regular on quotient. -/
theorem isSMulRegular_Z_quotient_graphHomogIdeal {m s d : ℕ} {R : Type*} [CommRing R]
    (hd : 1 ≤ d) {P : Fin s → MvPolynomial (Fin m) R} (hP_hom : ∀ j, (P j).IsHomogeneous d)
    (hP_reg : IsRegular (MvPolynomial (Fin m) R) (List.ofFn P)) :
    IsSMulRegular (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R ⧸ graphHomogIdeal d P)
      (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R) := by
  let S := MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R
  have hw := ((isRegular_Z_cons_graphHomogPoly hd hP_reg).of_perm_of_gradedRing
    (homogeneousSubmodule (Unit ⊕ Fin m ⊕ Fin s) R) (List.perm_append_comm
      (l₁ := [X (Sum.inl ())]) (l₂ := List.ofFn (graphHomogPoly d P)))
    (hrs_hom_Z_cons_graphHomogPoly hd hP_hom)).toIsWeaklyRegular
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at hw
  exact ((Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top, graphHomogIdeal_def,
    Ideal.ofList_ofFn] : (Ideal.ofList (List.ofFn (graphHomogPoly d P)) • (⊤ : Submodule S S)) =
    graphHomogIdeal d P)).isSMulRegular_congr (X (Sum.inl ()))).mp hw.2

/-- **Kernel Characterization of `graphHomogIdeal`**:
`graphHomogIdeal d P = RingHom.ker (graphLaurentAlgHom d P)`. -/
theorem graphHomogIdeal_eq_ker_graphLaurentAlgHom {m s d : ℕ} {R : Type*} [CommRing R]
    (hd : 1 ≤ d) {P : Fin s → MvPolynomial (Fin m) R}
    (hZ : IsSMulRegular (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R ⧸ graphHomogIdeal d P)
      (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R)) :
    graphHomogIdeal d P = RingHom.ker (graphLaurentAlgHom d P).toRingHom := by
  refine le_antisymm (graphHomogIdeal_le_ker_graphLaurentAlgHom hd P) fun F hF ↦ ?_
  let S := MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R; let Z : S := X (Sum.inl ())
  let A := Localization.Away Z; let B := A ⧸ (graphHomogIdeal d P).map (algebraMap S A)
  let π : S →+* B := (Ideal.Quotient.mk _).comp (algebraMap S A)
  have hz_unit : IsUnit (π Z) := (IsLocalization.Away.algebraMap_isUnit Z).map (Ideal.Quotient.mk _)
  let f0 : MvPolynomial (Fin m) R →+* B := π.comp (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let ψ := LaurentPolynomial.eval₂ f0 hz_unit.unit
  have hcomp : ψ.comp (graphLaurentAlgHom d P).toRingHom = π := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ψ, f0, π, LaurentPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    · rintro (⟨⟨⟩⟩ | (i | j))
      · simp [ψ]; rfl
      · simp [ψ, f0]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          graphLaurentAlgHom_X_inr_inr, ψ, LaurentPolynomial.eval₂_C_mul_T]
        have hrel : π (graphHomogPoly d P j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
        rw [graphHomogPoly_def, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
        rw [show f0 (P j) = π (X (Sum.inr (Sum.inr j))) * π Z ^ (d - 1) from hrel, mul_assoc,
          show π Z ^ (d - 1) * (hz_unit.unit ^ (-(d - 1 : ℤ))).val = 1 by
            rw [← show (hz_unit.unit ^ ((d - 1 : ℕ) : ℤ)).val = π Z ^ (d - 1) by
              rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec], ← Units.val_mul,
              ← zpow_add, show ((d - 1 : ℕ) : ℤ) + -(d - 1 : ℤ) = 0 by omega, zpow_zero,
              Units.val_one], mul_one]
  have hπF : π F = 0 := by
    have h1 := RingHom.congr_fun hcomp F
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    change (graphLaurentAlgHom d P) F = 0 at hF; rw [hF, map_zero] at h1; exact h1.symm
  obtain ⟨c, hc, hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers Z) A _
    _).mp (Ideal.Quotient.eq_zero_iff_mem.mp (hπF : Ideal.Quotient.mk _ (algebraMap S A F) = 0))
  obtain ⟨n, hzn⟩ := hc; rw [← hzn] at hn
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp (hZ.pow n) F
    (by simpa [smul_eq_mul] using hn)
/-- **Primality of `graphHomogIdeal`**. -/
theorem isPrime_graphHomogIdeal {m s d : ℕ} {R : Type*} [CommRing R] [IsDomain R] (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) R} (hP_hom : ∀ j, (P j).IsHomogeneous d)
    (hP_reg : IsRegular (MvPolynomial (Fin m) R) (List.ofFn P)) :
    (graphHomogIdeal d P).IsPrime :=
  graphHomogIdeal_eq_ker_graphLaurentAlgHom hd (isSMulRegular_Z_quotient_graphHomogIdeal hd
    hP_hom hP_reg) ▸ RingHom.ker_isPrime _
/-- **Irrelevant saturation of `graphHomogHomogeneousIdeal`**. -/
theorem isSaturated_graphHomogHomogeneousIdeal {m s d : ℕ} {R : Type*} [CommRing R]
    (hd : 1 ≤ d) {P : Fin s → MvPolynomial (Fin m) R} (hP_hom : ∀ j, (P j).IsHomogeneous d)
    (hZ : IsSMulRegular (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R ⧸ graphHomogIdeal d P)
      (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R)) :
    (graphHomogHomogeneousIdeal d P hd hP_hom).IsSaturated :=
  isSaturated_of_exists_irrelevant_isSMulRegular ⟨X (Sum.inl ()),
    HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (isHomogeneous_X R (Sum.inl ())), hZ⟩
/-- **Homogenization membership**: if `dehomogZ F ∈ graphAffineIdeal P`, `F ∈ graphHomogIdeal d P`.
-/
theorem mem_graphHomogIdeal_of_isHomogeneous_of_dehomogZ_mem {m s d : ℕ} {R : Type*} [CommRing R]
    (hd : 1 ≤ d) {P : Fin s → MvPolynomial (Fin m) R} (hP_hom : ∀ j, (P j).IsHomogeneous d)
    (hZ : IsSMulRegular (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R ⧸ graphHomogIdeal d P)
      (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R))
    {F : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R} {e : ℕ} (hF : F.IsHomogeneous e)
    (hde : dehomogZ F ∈ graphAffineIdeal P) : F ∈ graphHomogIdeal d P := by
  let S := MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R; let Z : S := X (Sum.inl ())
  let A := Localization.Away Z; let z : A := IsLocalization.Away.invSelf Z
  have hZz : algebraMap S A Z * z = 1 := IsLocalization.Away.mul_invSelf Z
  let divZ : MvPolynomial (Fin m ⊕ Fin s) R →ₐ[R] A :=
    aeval fun u ↦ algebraMap S A (X (Sum.inr u)) * z
  have heval_scale : ∀ {τ : Type} (f : τ → Unit ⊕ Fin m ⊕ Fin s) {n : ℕ}
      {q : MvPolynomial τ R}, q.IsHomogeneous n →
      aeval (fun t ↦ z * algebraMap S A (X (f t))) q = z ^ n * algebraMap S A (rename f q) :=
    fun f _ q hq ↦ by
      have h2 : eval₂Hom ((algebraMap S A).comp C) (fun t ↦ algebraMap S A (X (f t))) =
          (algebraMap S A).comp (rename f).toRingHom :=
        MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun t ↦ by simp)
      rw [show aeval (fun t ↦ z * algebraMap S A (X (f t))) q = eval₂ ((algebraMap S A).comp C)
        (fun t ↦ z * algebraMap S A (X (f t))) q by simp only [aeval_def]; rfl,
        hq.eval₂_const_mul ((algebraMap S A).comp C) (fun t ↦ algebraMap S A (X (f t))) z,
        ← MvPolynomial.coe_eval₂Hom, RingHom.congr_fun h2 q]; rfl
  have hdiv_dehomog : divZ (dehomogZ F) = z ^ e * algebraMap S A F := by
    rw [← AlgHom.comp_apply, show divZ.comp dehomogZ = aeval (fun v ↦ z * algebraMap S A (X v)) by
      apply MvPolynomial.algHom_ext; rintro (⟨⟨⟩⟩ | u)
      · simp only [AlgHom.coe_comp, Function.comp_apply, dehomogZ_X_inl, map_one, aeval_X]
        rw [mul_comm, hZz]
      · simp [divZ, mul_comm]]
    simpa [rename_id] using heval_scale id hF
  have hdiv_mem : divZ (dehomogZ F) ∈ (graphHomogIdeal d P).map (algebraMap S A) := by
    rw [graphAffineIdeal_def] at hde
    refine Submodule.span_induction (fun _ hx ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
      (fun c _ _ hg ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hg) hde
    obtain ⟨j, hj⟩ := hx; rw [← hj]
    have hP_div : divZ (rename Sum.inl (P j)) = z ^ d * algebraMap S A
        (rename (Sum.inr ∘ Sum.inl) (P j)) := by
      rw [← AlgHom.comp_apply, show divZ.comp (rename Sum.inl) = aeval (fun i ↦ z *
        algebraMap S A (X (Sum.inr (Sum.inl i)))) by
          apply MvPolynomial.algHom_ext; intro i; simp [divZ, mul_comm]]
      exact heval_scale (Sum.inr ∘ Sum.inl) (hP_hom j)
    rw [show divZ (graphAffinePoly P j) = z ^ d * algebraMap S A (graphHomogPoly d P j) by
      rw [graphAffinePoly_def, graphHomogPoly_def, map_sub, map_sub, map_mul, hP_div,
        show divZ (X (Sum.inr j)) = algebraMap S A (X (Sum.inr (Sum.inr j))) * z by simp [divZ],
        mul_sub, show z ^ d * (algebraMap S A (X (Sum.inr (Sum.inr j))) * algebraMap S A (X
          (Sum.inl ()) ^ (d - 1))) = algebraMap S A (X (Sum.inr (Sum.inr j))) * (z ^ d *
          algebraMap S A (Z ^ (d - 1))) by ring, show z ^ d * algebraMap S A (Z ^ (d - 1)) = z by
          rw [map_pow, show z ^ d = z * z ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd],
            mul_assoc, ← mul_pow, mul_comm z (algebraMap S A Z), hZz, one_pow, mul_one],
        mul_comm (z ^ d)]]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
  have hmul := Ideal.mul_mem_left _ (algebraMap S A (Z ^ e)) (hdiv_dehomog ▸ hdiv_mem)
  rw [map_pow, ← mul_assoc, ← mul_pow, hZz, one_pow, one_mul] at hmul
  obtain ⟨c, hc, hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers Z) A _
    _).mp hmul; obtain ⟨n, hzn⟩ := hc; rw [← hzn] at hn
  exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp (hZ.pow n) F
    (by simpa [smul_eq_mul] using hn)
/-- Every `f ∈ graphAffineIdeal P` has `homogenizeZ f ∈ graphHomogIdeal d P`. -/
theorem homogenizeZ_mem_graphHomogIdeal {m s d : ℕ} {R : Type*} [CommRing R] (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) R} (hP_hom : ∀ j, (P j).IsHomogeneous d)
    (hZ : IsSMulRegular (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R ⧸ graphHomogIdeal d P)
      (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R))
    {f : MvPolynomial (Fin m ⊕ Fin s) R} (hf : f ∈ graphAffineIdeal P) :
    homogenizeZ f ∈ graphHomogIdeal d P :=
  mem_graphHomogIdeal_of_isHomogeneous_of_dehomogZ_mem hd hP_hom hZ
    (homogenizeZ_isHomogeneous f) (by rwa [dehomogZ_homogenizeZ])

section FieldRegularityEquiv

private lemma baseIdeal_le_idealOfVars {m s : ℕ} {K : Type*} [Field K] {d : Fin s → ℕ}
    (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j)) : baseIdeal P ≤ idealOfVars (Fin m) K :=
  Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun j ↦ by
    rw [SetLike.mem_coe, ← ker_constantCoeff, RingHom.mem_ker]
    exact (hP j).constantCoeff_eq_zero (by have := hd j; omega)

private lemma mem_ideal_of_notMem_idealOfVars_mul_mem {σ K : Type*} [Field K]
    {J : Ideal (MvPolynomial σ K)} (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    {u g : MvPolynomial σ K} (hu : u ∉ idealOfVars σ K) (hug : u * g ∈ J) : g ∈ J := by
  classical
  have hc0 : constantCoeff u ≠ 0 := by rwa [← ker_constantCoeff, RingHom.mem_ker] at hu
  by_contra hg
  have hex : ∃ k : ℕ, homogeneousComponent k g ∉ J := by
    by_contra! hall; exact hg (sum_homogeneousComponent g ▸ J.sum_mem fun k _ ↦ hall k)
  let k₀ := Nat.find hex; let u1 : MvPolynomial σ K := u - C (constantCoeff u)
  have hu1g : homogeneousComponent k₀ (u1 * g) ∈ J := by
    rw [← sum_homogeneousComponent u1, Finset.sum_mul, map_sum]
    refine J.sum_mem fun a _ ↦ ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [u1, homogeneousComponent_zero, constantCoeff_eq]
    · rw [mul_comm, (homogeneousComponent_isHomogeneous a u1).homogeneousComponent_mul_right g k₀]
      split_ifs with hak
      · exact J.mul_mem_right _ (not_not.mp (Nat.find_min hex (Nat.sub_lt_self ha hak)))
      · exact J.zero_mem
  have h1 := homogeneousComponent_mem_of_mem hJ hug k₀
  rw [show u * g = C (constantCoeff u) * g + u1 * g by simp only [u1]; ring, map_add,
    homogeneousComponent_C_mul] at h1
  have hmem_k₀ := J.mul_mem_left (C (constantCoeff u)⁻¹) ((J.add_mem_iff_left hu1g).mp h1)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at hmem_k₀
  exact Nat.find_spec hex hmem_k₀

private lemma ringKrullDim_quotient_eq_localization_idealOfVars {m : ℕ} {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin m) K)} (hI : I.IsHomogeneous (homogeneousSubmodule (Fin m) K))
    (hIne : I ≠ ⊤) :
    ringKrullDim (MvPolynomial (Fin m) K ⧸ I) =
      ringKrullDim (Localization.AtPrime (idealOfVars (Fin m) K) ⧸
        I.map (algebraMap (MvPolynomial (Fin m) K)
          (Localization.AtPrime (idealOfVars (Fin m) K)))) := by
  let R := MvPolynomial (Fin m) K; let 𝔪 := idealOfVars (Fin m) K; let Rₘ := Localization.AtPrime 𝔪
  let Q := I.map (algebraMap R Rₘ)
  have hI𝔪 : I ≤ 𝔪 := (le_idealOfVars_iff_ne_top_of_isHomogeneous hI).mpr hIne
  refine le_antisymm ?_ (by
    rw [ringKrullDim_quotient, ringKrullDim_quotient]
    refine Order.krullDim_le_of_strictMono (fun q : PrimeSpectrum.zeroLocus (Q : Set Rₘ) ↦
      ⟨PrimeSpectrum.comap (algebraMap R Rₘ) q.1, by
        rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, PrimeSpectrum.comap_asIdeal,
          ← Ideal.map_le_iff_le_comap]
        exact (PrimeSpectrum.mem_zeroLocus _ _).mp q.2⟩) fun a b hab ↦ Subtype.mk_lt_mk.mpr
      (lt_of_le_of_ne (Ideal.comap_mono hab.le) fun heq ↦ hab.ne (Subtype.ext
        (PrimeSpectrum.localization_comap_injective Rₘ 𝔪.primeCompl heq))))
  rw [ringKrullDim, Order.krullDim]; refine iSup_le fun l ↦ ?_
  obtain ⟨Q₀, hQ₀_min, hQ₀_le⟩ := Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
  let p : Ideal R := Q₀.comap (Ideal.Quotient.mk I)
  have hp_min : p ∈ I.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]; exact ⟨Q₀, hQ₀_min, rfl⟩
  have hp_prime : p.IsPrime := hp_min.1.1
  have hp𝔪 : p ≤ 𝔪 := (le_idealOfVars_iff_ne_top_of_isHomogeneous
    (hI.isHomogeneous_of_mem_minimalPrimes hp_min)).mpr hp_prime.ne_top
  have hl_le : (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
    have : Q₀.IsPrime := hQ₀_min.1.1
    rw [← ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq (Ideal.map_comap_of_surjective _
      Ideal.Quotient.mk_surjective Q₀).symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hp_min.1.2)),
      ringKrullDim_quotient]
    exact Order.LTSeries.length_le_krullDim (⟨l.length, fun i ↦ ⟨l i, hQ₀_le.trans (l.head_le i)⟩,
      fun i ↦ l.step i⟩ : LTSeries (PrimeSpectrum.zeroLocus (Q₀ : Set (R ⧸ I))))
  have : IsDomain (R ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr hp_prime
  have : Algebra.FiniteType K (R ⧸ p) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p) Ideal.Quotient.mk_surjective
  let mp : Ideal (R ⧸ p) := 𝔪.map (Ideal.Quotient.mk p)
  have hmp_max : mp.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hp𝔪)
  obtain ⟨lq, hlq_last, hlq_len⟩ := mp.exists_ltSeries_length_eq_height
  let isoP := IsLocalization.orderIsoOfPrime 𝔪.primeCompl Rₘ
  have hmp_comap : mp.comap (Ideal.Quotient.mk p) = 𝔪 := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hp𝔪]
  let mkSub : ∀ i : Fin (lq.length + 1),
      { q : Ideal R // q.IsPrime ∧ Disjoint (𝔪.primeCompl : Set R) (q : Set R) } := fun i ↦
    ⟨(lq i).asIdeal.comap (Ideal.Quotient.mk p), (lq i).isPrime.comap _, Set.disjoint_left.mpr fun
      x hx𝔪 hxi ↦ hx𝔪 (hmp_comap ▸ Ideal.comap_mono (show lq i ≤ ⟨mp, hmp_max.isPrime⟩ from
        hlq_last ▸ lq.monotone (Fin.le_last i)) hxi)⟩
  let lR_toFun : Fin (lq.length + 1) → PrimeSpectrum.zeroLocus (Q : Set Rₘ) := fun i ↦
    ⟨⟨(isoP.symm (mkSub i)).1, (isoP.symm (mkSub i)).2⟩, by
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap]
      change I ≤ (isoP.symm (mkSub i)).1.comap (algebraMap R Rₘ)
      rw [show (isoP.symm (mkSub i)).1.comap (algebraMap R Rₘ) = (isoP (isoP.symm (mkSub i))).1
        from rfl, isoP.apply_symm_apply]
      exact hp_min.1.2.trans (show p ≤ (mkSub i).1 from by
        rw [← Ideal.mk_ker (I := p), RingHom.ker_eq_comap_bot]; exact Ideal.comap_mono bot_le)⟩
  let lR : LTSeries (PrimeSpectrum.zeroLocus (Q : Set Rₘ)) :=
    ⟨lq.length, lR_toFun, fun i ↦ by
      change lR_toFun i.castSucc < lR_toFun i.succ
      dsimp only [lR_toFun]
      exact Subtype.mk_lt_mk.mpr (isoP.symm.strictMono (Subtype.mk_lt_mk.mpr (lt_of_le_of_ne
        (Ideal.comap_mono (lq.step i).le) fun h ↦ (lq.step i).ne (PrimeSpectrum.ext
          (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h)))))⟩
  exact hl_le.trans ((TauCeti.height_eq_ringKrullDim_of_isMaximal K mp).symm.le.trans (by
    rw [← hlq_len, ringKrullDim_quotient]; exact Order.LTSeries.length_le_krullDim lR))

private lemma isRegular_mvPolynomial_iff_isRegular_localization_idealOfVars {m s : ℕ}
    {K : Type*} [Field K] {d : Fin s → ℕ} (hd : ∀ j, 1 ≤ d j)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous (d j)) :
    IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) ↔
      IsRegular (Localization.AtPrime (idealOfVars (Fin m) K))
        ((List.ofFn P).map (algebraMap (MvPolynomial (Fin m) K)
          (Localization.AtPrime (idealOfVars (Fin m) K)))) := by
  let R := MvPolynomial (Fin m) K; let 𝔪 := idealOfVars (Fin m) K; let Rₘ := Localization.AtPrime 𝔪
  have hP_mem : ∀ r ∈ List.ofFn P, r ∈ 𝔪 := fun r hr ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact baseIdeal_le_idealOfVars hd hP
      (Ideal.subset_span ⟨j, rfl⟩)
  refine ⟨fun h ↦ h.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem Rₘ 𝔪 hP_mem,
    fun hreg_loc ↦ ⟨?_, fun htop ↦ by
      have h1 : (1 : R) ∈ Ideal.ofList (List.ofFn P) := by
        rw [← Ideal.mul_top (Ideal.ofList (List.ofFn P)), ← Ideal.smul_eq_mul, ← htop]
        exact Submodule.mem_top
      exact (isMaximal_idealOfVars (Fin m) K).ne_top ((Ideal.eq_top_iff_one 𝔪).mpr
        ((Ideal.span_le.mpr hP_mem : Ideal.ofList (List.ofFn P) ≤ 𝔪) h1))⟩⟩
  rw [isWeaklyRegular_iff_Fin]; intro i
  have hloc_i := hreg_loc.toIsWeaklyRegular.regular_mod_prev i.val (by simpa using i.isLt)
  simp only [List.getElem_map, List.getElem_ofFn] at hloc_i
  have hhom_take : (Ideal.ofList ((List.ofFn P).take i.val)).IsHomogeneous
      (homogeneousSubmodule (Fin m) K) := Ideal.homogeneous_span _ _ fun r hr ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hr); exact ⟨d j, hP j⟩
  exact ((Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul,
    Ideal.mul_top])).isSMulRegular_congr _).mpr (by
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hloc_i ⊢; intro g hg
      rw [smul_eq_mul, Fin.getElem_fin, List.getElem_ofFn] at hg
      have hmap := hloc_i (algebraMap R Rₘ g) (by
        change (algebraMap R Rₘ) (P ⟨i.val, _⟩) * (algebraMap R Rₘ) g ∈ _
        rw [← map_mul, Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take, ← Ideal.map_ofList]
        exact Ideal.mem_map_of_mem _ hg)
      rw [Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take, ← Ideal.map_ofList,
        IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl Rₘ] at hmap
      obtain ⟨u, hu, hug⟩ := hmap; exact mem_ideal_of_notMem_idealOfVars_mul_mem hhom_take hu hug)
private lemma baseIdeal_quotient_nontrivial {m s : ℕ} {K : Type*} [Field K] {d : Fin s → ℕ}
    (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j)) : Nontrivial (MvPolynomial (Fin m) K ⧸ baseIdeal P) :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ (isMaximal_idealOfVars (Fin m) K).ne_top
    (top_le_iff.mp (htop ▸ baseIdeal_le_idealOfVars hd hP))
/-- **Homogeneous Regularity Equivalence over a Field (additive form)**:
`IsRegular K[X] (List.ofFn P) ↔ ringKrullDim (K[X] ⧸ baseIdeal P) + s = m`. -/
theorem isRegular_mvPolynomial_iff_ringKrullDim_add_eq {m s : ℕ} {K : Type*} [Field K]
    {d : Fin s → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j)) :
    IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) ↔
      ringKrullDim (MvPolynomial (Fin m) K ⧸ baseIdeal P) + (s : WithBot ℕ∞) =
        (m : WithBot ℕ∞) := by
  let R := MvPolynomial (Fin m) K; let 𝔪 := idealOfVars (Fin m) K; let Rₘ := Localization.AtPrime 𝔪
  have hP_le := baseIdeal_le_idealOfVars hd hP
  have hIne : baseIdeal P ≠ ⊤ := fun htop ↦
    (isMaximal_idealOfVars (Fin m) K).ne_top (top_le_iff.mp (htop ▸ hP_le))
  have hCM_loc := MvPolynomial.isCohenMacaulay_localization_atPrime
    (fun (_ : Ideal K) _ ↦ Module.isCohenMacaulay_of_krullDimLE_zero) 𝔪
  have hdim_loc : ringKrullDim Rₘ = (m : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 Rₘ,
      MvPolynomial.height_eq_natCard_of_isMaximal 𝔪, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hloc_iff := hCM_loc.isRegular_iff_supportDim_add_length_eq_supportDim
    ((List.ofFn P).map (algebraMap R Rₘ)) fun r hr ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rₘ 𝔪 (P j)).mpr
        (hP_le (Ideal.subset_span ⟨j, rfl⟩))
  rw [Module.supportDim_eq_of_equiv (Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul,
      Ideal.mul_top, ← Ideal.map_ofList, baseIdeal_def, Ideal.ofList_ofFn] :
      (Ideal.ofList ((List.ofFn P).map (algebraMap R Rₘ)) • (⊤ : Submodule Rₘ Rₘ)) =
        (baseIdeal P).map (algebraMap R Rₘ))), Module.supportDim_quotient_eq_ringKrullDim,
    Module.supportDim_self_eq_ringKrullDim, List.length_map, List.length_ofFn, hdim_loc,
    ← ringKrullDim_quotient_eq_localization_idealOfVars (isHomogeneous_baseIdeal hP) hIne]
    at hloc_iff
  exact (isRegular_mvPolynomial_iff_isRegular_localization_idealOfVars hd hP).trans hloc_iff
/-- **Homogeneous Regularity Equivalence over a Field (when `s ≤ m`)**:
`IsRegular K[X] (List.ofFn P) ↔ ringKrullDim (K[X] ⧸ baseIdeal P) = ((m - s : ℕ) : WithBot ℕ∞)`.
-/
theorem isRegular_mvPolynomial_iff_ringKrullDim_eq_sub {m s : ℕ} (hsm : s ≤ m) {K : Type*}
    [Field K] {d : Fin s → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j)) :
    IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) ↔
      ringKrullDim (MvPolynomial (Fin m) K ⧸ baseIdeal P) = ((m - s : ℕ) : WithBot ℕ∞) := by
  rw [isRegular_mvPolynomial_iff_ringKrullDim_add_eq hd hP]
  have : Nontrivial (MvPolynomial (Fin m) K ⧸ baseIdeal P) := baseIdeal_quotient_nontrivial hd hP
  have : Algebra.FiniteType K (MvPolynomial (Fin m) K ⧸ baseIdeal P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have : FiniteRingKrullDim (MvPolynomial (Fin m) K ⧸ baseIdeal P) :=
    TauCeti.finiteRingKrullDim_of_finiteType K _
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp
    (ringKrullDim_ne_bot (R := MvPolynomial (Fin m) K ⧸ baseIdeal P))
  cases k with
  | top => exact (ringKrullDim_ne_top (R := MvPolynomial (Fin m) K ⧸ baseIdeal P) hk.symm).elim
  | coe k =>
    rw [← hk]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : (k : ℕ∞) + (s : ℕ∞) = (m : ℕ∞) :=
        WithBot.coe_injective (by simpa [WithBot.coe_add] using h)
      have h2 : k + s = m := Nat.cast_injective (R := ℕ∞) (by exact_mod_cast h1)
      rw [show k = m - s by omega]; rfl
    · rw [show k = m - s from Nat.cast_injective (R := ℕ∞) (WithBot.coe_injective h)]
      norm_cast; rw [Nat.sub_add_cancel hsm]
/-- Over a field `K`, no sequence of length `s > m` in `MvPolynomial (Fin m) K` of positive-degree
homogeneous polynomials can be regular. -/
theorem not_isRegular_mvPolynomial_of_lt {m s : ℕ} (hms : m < s) {K : Type*} [Field K]
    {d : Fin s → ℕ} (hd : ∀ j, 1 ≤ d j) {P : Fin s → MvPolynomial (Fin m) K}
    (hP : ∀ j, (P j).IsHomogeneous (d j)) :
    ¬ IsRegular (MvPolynomial (Fin m) K) (List.ofFn P) := by
  rw [isRegular_mvPolynomial_iff_ringKrullDim_add_eq hd hP]; intro heq
  have : Nontrivial (MvPolynomial (Fin m) K ⧸ baseIdeal P) := baseIdeal_quotient_nontrivial hd hP
  have hle : s ≤ m := by
    exact_mod_cast (le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial).trans_eq heq
  omega
end FieldRegularityEquiv
end RegularityAndPermutability
/-! ### 3. Jacobian transversality on `{Z ≠ 0}` -/
section JacobianTransversality
private lemma pderiv_rename_of_notMem_range {R α β : Type*} [CommSemiring R]
    {f : α → β} {b : β} (hb : b ∉ Set.range f) (g : MvPolynomial α R) :
    pderiv b (rename f g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C _ => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X _ k ih =>
    rw [map_mul, pderiv_mul, ih, zero_mul, zero_add, rename_X, pderiv_X, Pi.single_apply]
    split_ifs with h
    · exact (hb ⟨k, h⟩).elim
    · simp
/-- Partial derivatives of `graphHomogPoly d P j` with respect to the graph value variables
`Y_{j'} = X (Sum.inr (Sum.inr j'))`. -/
theorem eval_pderiv_inr_inr_graphHomogPoly {m s d : ℕ} {R : Type*} [CommRing R]
    (P : Fin s → MvPolynomial (Fin m) R) (p : Unit ⊕ Fin m ⊕ Fin s → R) (j j' : Fin s) :
    eval p (pderiv (Sum.inr (Sum.inr j')) (graphHomogPoly d P j)) =
      if j' = j then -(p (Sum.inl ())) ^ (d - 1) else 0 := by
  classical
  have h0 : pderiv (Sum.inr (Sum.inr j') : Unit ⊕ Fin m ⊕ Fin s)
      (rename (Sum.inr ∘ Sum.inl) (P j)) = 0 :=
    pderiv_rename_of_notMem_range (by rintro ⟨i, hi⟩; cases hi) _
  have hZ : pderiv (Sum.inr (Sum.inr j') : Unit ⊕ Fin m ⊕ Fin s)
      ((X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) R) ^ (d - 1)) = 0 := by
    rw [pderiv_pow, pderiv_X_of_ne (by simp), mul_zero]
  rw [graphHomogPoly_def, map_sub, h0, zero_sub, pderiv_mul, hZ, mul_zero, add_zero,
    pderiv_X, Pi.single_apply, map_neg, map_mul, map_pow, eval_X]
  by_cases h1 : j' = j
  · subst h1; simp
  · simp [h1, show (Sum.inr (Sum.inr j) : Unit ⊕ Fin m ⊕ Fin s) ≠ Sum.inr (Sum.inr j') from
      fun h ↦ h1 (Sum.inr.inj (Sum.inr.inj h)).symm]

/-- **Jacobian Row Independence on `{Z ≠ 0}`**: Jacobian rows of `graphHomogPoly d P` are
`K`-linearly independent at every `p` with `p (Sum.inl ()) ≠ 0`. -/
theorem linearIndependent_jacobiRow_graphHomogPoly {m s d : ℕ} {K : Type*} [Field K]
    (P : Fin s → MvPolynomial (Fin m) K) {p : Unit ⊕ Fin m ⊕ Fin s → K}
    (hp : p (Sum.inl ()) ≠ 0) :
    LinearIndependent K (TauCeti.jacobiMatrixAt (graphHomogPoly d P) p).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hcol := congrFun hc (Sum.inr (Sum.inr j))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.row_apply, TauCeti.jacobiMatrixAt_apply, eval_pderiv_inr_inr_graphHomogPoly] at hcol
  rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [hne.symm])
    (fun h ↦ (h (Finset.mem_univ j)).elim)] at hcol
  simp only [↓reduceIte] at hcol
  exact (mul_eq_zero.mp hcol).resolve_right (neg_ne_zero.mpr (pow_ne_zero _ hp))
/-- **Jacobian Rank on `{Z ≠ 0}`**: at any `p` with `p (Sum.inl ()) ≠ 0`, rank equals `s`. -/
theorem rank_jacobiMatrixAt_graphHomogPoly {m s d : ℕ} {K : Type*} [Field K]
    (P : Fin s → MvPolynomial (Fin m) K) {p : Unit ⊕ Fin m ⊕ Fin s → K}
    (hp : p (Sum.inl ()) ≠ 0) : (TauCeti.jacobiMatrixAt (graphHomogPoly d P) p).rank = s := by
  simpa using (linearIndependent_jacobiRow_graphHomogPoly P hp).rank_matrix
/-- **Tangent Space Dimension on `{Z ≠ 0}`**: `finrank K (zariskiTangentSubspace ...) = 1 + m`. -/
theorem finrank_zariskiTangentSubspace_graphHomogPoly {m s d : ℕ} {K : Type*} [Field K]
    (P : Fin s → MvPolynomial (Fin m) K) {p : Unit ⊕ Fin m ⊕ Fin s → K}
    (hp : p (Sum.inl ()) ≠ 0) :
    Module.finrank K (zariskiTangentSubspace (graphHomogPoly d P) p) = 1 + m := by
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (TauCeti.jacobiMatrixAt (graphHomogPoly d P) p).mulVecLin
  have hrange : Module.finrank K
      (LinearMap.range (TauCeti.jacobiMatrixAt (graphHomogPoly d P) p).mulVecLin) = s :=
    rank_jacobiMatrixAt_graphHomogPoly P hp
  have hdom : Module.finrank K (Unit ⊕ Fin m ⊕ Fin s → K) = 1 + m + s := by
    rw [Module.finrank_fintype_fun_eq_card]; simp [add_assoc]
  rw [hrange, hdom] at hrk; rw [zariskiTangentSubspace_def]; omega
/-- **Common Kernel Dimension of Jacobian Linear Forms on `{Z ≠ 0}`**: `finrank = 1 + m`. -/
theorem finrank_iInter_ker_jacobiRow_graphHomogPoly {m s d : ℕ} {K : Type*} [Field K]
    (P : Fin s → MvPolynomial (Fin m) K) {p : Unit ⊕ Fin m ⊕ Fin s → K}
    (hp : p (Sum.inl ()) ≠ 0) :
    let rowLin : Fin s → (Unit ⊕ Fin m ⊕ Fin s → K) →ₗ[K] K := fun j ↦
      { toFun := fun v ↦ ∑ k, eval p (pderiv k (graphHomogPoly d P j)) * v k
        map_add' := fun u w ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    Module.finrank K ↥(⨅ j : Fin s, LinearMap.ker (rowLin j)) = 1 + m := by
  intro rowLin
  rw [show (⨅ j : Fin s, LinearMap.ker (rowLin j)) =
      zariskiTangentSubspace (graphHomogPoly d P) p by
    ext v; simp only [Submodule.mem_iInf, LinearMap.mem_ker, mem_zariskiTangentSubspace_iff,
      _root_.funext_iff, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
      Pi.zero_apply]; rfl]
  exact finrank_zariskiTangentSubspace_graphHomogPoly P hp

end JacobianTransversality
/-! ### 4. Projective complete intersection dichotomy -/
section ProjectiveDichotomy
section BasicProjDefs
variable {m s : ℕ} {K : Type*} [Field K]
/-- Affine cone vector `[1 : x : P(x)]` in `Unit ⊕ Fin m ⊕ Fin s → K`. -/
def graphConeVec (P : Fin s → MvPolynomial (Fin m) K) (x : Fin m → K) :
    Unit ⊕ Fin m ⊕ Fin s → K := Sum.elim (fun _ ↦ 1) (Sum.elim x (fun j ↦ eval x (P j)))
theorem graphConeVec_def (P : Fin s → MvPolynomial (Fin m) K) (x : Fin m → K) :
    graphConeVec P x = Sum.elim (fun _ ↦ 1) (Sum.elim x (fun j ↦ eval x (P j))) := by rfl
theorem graphConeVec_ne_zero (P : Fin s → MvPolynomial (Fin m) K) (x : Fin m → K) :
    graphConeVec P x ≠ 0 := fun h ↦ by
  have h0 := congrFun h (Sum.inl ()); simp [graphConeVec_def] at h0
/-- Set of affine-chart graph points `{ [1 : x : P(x)] | x : Fin m → K }`. -/
def projGraphPoints (P : Fin s → MvPolynomial (Fin m) K) :
    Set (ℙ K (Unit ⊕ Fin m ⊕ Fin s → K)) := Set.range fun x : Fin m → K ↦
  Projectivization.mk K (graphConeVec P x) (graphConeVec_ne_zero P x)
theorem projGraphPoints_def (P : Fin s → MvPolynomial (Fin m) K) : projGraphPoints P = Set.range
    fun x : Fin m → K ↦ Projectivization.mk K (graphConeVec P x) (graphConeVec_ne_zero P x) := by
  rfl
/-- Projective Zariski closure `projZariskiClosure (projGraphPoints P)`. -/
noncomputable def projGraphClosure (P : Fin s → MvPolynomial (Fin m) K) :
    Set (ℙ K (Unit ⊕ Fin m ⊕ Fin s → K)) := projZariskiClosure (projGraphPoints P)
theorem projGraphClosure_def (P : Fin s → MvPolynomial (Fin m) K) :
    projGraphClosure P = projZariskiClosure (projGraphPoints P) := by rfl
/-- Projective zero locus `V_Q := zeroLocus (graphHomogPoly d P)`. -/
noncomputable def graphHomogZeroLocus (d : ℕ) (P : Fin s → MvPolynomial (Fin m) K) :
    Set (ℙ K (Unit ⊕ Fin m ⊕ Fin s → K)) := Projectivization.zeroLocus (graphHomogPoly d P)
theorem graphHomogZeroLocus_def (d : ℕ) (P : Fin s → MvPolynomial (Fin m) K) :
    graphHomogZeroLocus d P = Projectivization.zeroLocus (graphHomogPoly d P) := by rfl
/-- Hyperplane at infinity `H_∞ := zeroLocus {Z}` in `ℙ K (Unit ⊕ Fin m ⊕ Fin s → K)`. -/
noncomputable def hyperplaneAtInfinity (m s : ℕ) : Set (ℙ K (Unit ⊕ Fin m ⊕ Fin s → K)) :=
  Projectivization.zeroLocus (fun _ : Unit ↦
    (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K))
theorem hyperplaneAtInfinity_def (m s : ℕ) :
    (hyperplaneAtInfinity m s : Set (ℙ K (Unit ⊕ Fin m ⊕ Fin s → K))) = Projectivization.zeroLocus
      (fun _ : Unit ↦ (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K)) := by rfl
/-- Projective zero locus `V_P := zeroLocus (fun j ↦ rename Sum.inl (P j))`. -/
noncomputable def baseGraphZeroLocus (P : Fin s → MvPolynomial (Fin m) K) :
    Set (ℙ K (Fin m ⊕ Fin s → K)) :=
  Projectivization.zeroLocus (fun j : Fin s ↦ rename Sum.inl (P j))
theorem baseGraphZeroLocus_def (P : Fin s → MvPolynomial (Fin m) K) : baseGraphZeroLocus P =
    Projectivization.zeroLocus (fun j : Fin s ↦ rename Sum.inl (P j)) := by rfl
/-- Hyperplane embedding `(Fin m ⊕ Fin s → K) →ₗ[K] (Unit ⊕ Fin m ⊕ Fin s → K)`. -/
def hyperplaneInr (m s : ℕ) : (Fin m ⊕ Fin s → K) →ₗ[K] (Unit ⊕ Fin m ⊕ Fin s → K) where
  toFun v := Sum.elim (fun _ ↦ 0) v
  map_add' _ _ := by ext (x | y) <;> simp
  map_smul' _ _ := by ext (x | y) <;> simp
@[simp] theorem hyperplaneInr_apply_inl (m s : ℕ) (v : Fin m ⊕ Fin s → K) :
    hyperplaneInr m s v (Sum.inl ()) = 0 := by rfl
@[simp] theorem hyperplaneInr_apply_inr (m s : ℕ) (v : Fin m ⊕ Fin s → K) (u : Fin m ⊕ Fin s) :
    hyperplaneInr m s v (Sum.inr u) = v u := by rfl
theorem hyperplaneInr_injective (m s : ℕ) : Function.Injective (hyperplaneInr (K := K) m s) :=
  fun _ _ huv ↦ by ext i; exact congrFun huv (Sum.inr i)
/-- Projective hyperplane embedding `ℙ K (Fin m ⊕ Fin s → K) → ℙ K (Unit ⊕ Fin m ⊕ Fin s → K)`. -/
def projHyperplaneMap (m s : ℕ) : ℙ K (Fin m ⊕ Fin s → K) → ℙ K (Unit ⊕ Fin m ⊕ Fin s → K) :=
  Projectivization.map (hyperplaneInr m s) (hyperplaneInr_injective m s)
theorem projHyperplaneMap_def (m s : ℕ) : projHyperplaneMap (K := K) m s =
    Projectivization.map (hyperplaneInr m s) (hyperplaneInr_injective m s) := by rfl
end BasicProjDefs
section HyperplaneInfinityBijection
variable {m s d : ℕ} {K : Type*} [Field K]
private lemma affineCone_zeroLocus_of_isHomogeneous {σ ι : Type*}
    {e : ℕ} (he : 1 ≤ e) {f : ι → MvPolynomial σ K} (hf : ∀ i, (f i).IsHomogeneous e) :
    affineCone (Projectivization.zeroLocus f) =
      MvPolynomial.zeroLocus K (Ideal.span (Set.range f)) := by
  ext v; rw [mem_affineCone_iff, MvPolynomial.mem_zeroLocus_iff]; refine ⟨?_, fun hv ↦ ?_⟩
  · rintro (rfl | ⟨hv0, hv⟩) g hg
    · rw [aeval_zero]; exact Submodule.span_induction (p := fun q _ ↦ constantCoeff q = 0)
        (by rintro q ⟨i, rfl⟩; exact (hf i).constantCoeff_eq_zero (by omega))
        (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ hq ↦ by simp [hq]) hg
    · rw [mk_mem_zeroLocus_iff hf] at hv
      exact (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
        simp [hv i]) : Ideal.span (Set.range f) ≤ RingHom.ker (aeval v).toRingHom) hg
  · by_cases hv0 : v = 0; · exact Or.inl hv0
    · exact Or.inr ⟨hv0, (mk_mem_zeroLocus_iff hf _ _).mpr fun i ↦ by
        simpa [aeval_eq_eval] using hv _ (Ideal.subset_span ⟨i, rfl⟩)⟩
private lemma eval_hyperplaneInr_graphHomogPoly (hd : 2 ≤ d) (P : Fin s → MvPolynomial (Fin m) K)
    (v : Fin m ⊕ Fin s → K) (j : Fin s) :
    eval (hyperplaneInr m s v) (graphHomogPoly d P j) = eval v (rename Sum.inl (P j)) := by
  simp [graphHomogPoly_def, eval_rename, Function.comp_def, hyperplaneInr,
    zero_pow (by omega : d - 1 ≠ 0)]
/-- `projHyperplaneMap` maps `baseGraphZeroLocus P` bijectively onto `V_Q ∩ H_∞` for `2 ≤ d`. -/
theorem bijOn_projHyperplaneMap_baseGraphZeroLocus (hd : 2 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    Set.BijOn (projHyperplaneMap (K := K) m s) (baseGraphZeroLocus P)
      (graphHomogZeroLocus d P ∩ hyperplaneAtInfinity m s) := by
  have hQ_hom := graphHomogPoly_isHomogeneous (by omega : 1 ≤ d) hP
  have hP_hom : ∀ j, (rename Sum.inl (P j) : MvPolynomial (Fin m ⊕ Fin s) K).IsHomogeneous d :=
    fun j ↦ (hP j).rename_isHomogeneous
  refine ⟨fun L hL ↦ ?_, fun _ _ _ _ h ↦ Projectivization.map_injective _
    (hyperplaneInr_injective m s) h, fun L ⟨hLQ, hLH⟩ ↦ ?_⟩
  · induction L using Projectivization.ind with | h v hv =>
    rw [baseGraphZeroLocus_def, mk_mem_zeroLocus_iff hP_hom] at hL
    rw [projHyperplaneMap_def, map_mk]; refine ⟨?_, ?_⟩
    · rw [graphHomogZeroLocus_def, mk_mem_zeroLocus_iff hQ_hom]
      intro j; rw [eval_hyperplaneInr_graphHomogPoly hd P v j]; exact hL j
    · rw [hyperplaneAtInfinity_def, mk_mem_zeroLocus_iff (d := fun _ ↦ 1)
        (fun _ ↦ isHomogeneous_X K _)]; simp
  · have hL0 : L.rep (Sum.inl ()) = 0 := by
      rw [hyperplaneAtInfinity_def, mem_zeroLocus_iff_eval_rep (d := fun _ ↦ 1)
        (fun _ ↦ isHomogeneous_X K _)] at hLH; simpa using hLH ()
    let v : Fin m ⊕ Fin s → K := L.rep ∘ Sum.inr
    have hv : v ≠ 0 := fun hv0 ↦ L.rep_ne_zero <| by
      ext x; cases x with | inl u => cases u; exact hL0 | inr u => exact congrFun hv0 u
    have hrep : hyperplaneInr m s v = L.rep := by
      ext x; cases x with | inl u => cases u; exact hL0.symm | inr u => rfl
    refine ⟨Projectivization.mk K v hv, ?_, ?_⟩
    · rw [baseGraphZeroLocus_def, mk_mem_zeroLocus_iff hP_hom]; intro j
      rw [← eval_hyperplaneInr_graphHomogPoly hd P v j, hrep]
      exact (mem_zeroLocus_iff_eval_rep hQ_hom L).mp hLQ j
    · rw [projHyperplaneMap_def, map_mk]
      exact (show Projectivization.mk K (hyperplaneInr m s v) _ =
        Projectivization.mk K L.rep L.rep_ne_zero by simp [hrep]).trans L.mk_rep
/-- Explicit bijection `baseGraphZeroLocus P ≃ ↥(graphHomogZeroLocus d P ∩ hyperplaneAtInfinity)`.
-/
noncomputable def baseGraphEquivInterInfty (hd : 2 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    baseGraphZeroLocus P ≃ ↥(graphHomogZeroLocus d P ∩ hyperplaneAtInfinity (K := K) m s) :=
  (bijOn_projHyperplaneMap_baseGraphZeroLocus hd hP).equiv _
/-- `V_Q ∩ H_∞` has the exact same affine cone dimension as `baseGraphZeroLocus P`. -/
theorem affineConeDim_graphHomogZeroLocus_inter_hyperplaneAtInfinity (hd : 2 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    affineConeDim K (graphHomogZeroLocus d P ∩ hyperplaneAtInfinity (K := K) m s) =
      affineConeDim K (baseGraphZeroLocus P) := by
  let S₀ := MvPolynomial (Fin m ⊕ Fin s) K; let S := MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K
  let V₁ := graphHomogZeroLocus d P ∩ hyperplaneAtInfinity (K := K) m s
  let V₀ := baseGraphZeroLocus P
  have hQ_hom := graphHomogPoly_isHomogeneous (by omega : 1 ≤ d) hP
  have hP_hom : ∀ j, (rename Sum.inl (P j) : S₀).IsHomogeneous d :=
    fun j ↦ (hP j).rename_isHomogeneous
  have hcone_iff : ∀ w : Unit ⊕ Fin m ⊕ Fin s → K,
      w ∈ affineCone V₁ ↔ w (Sum.inl ()) = 0 ∧ (w ∘ Sum.inr) ∈ affineCone V₀ := fun w ↦ by
    by_cases hw0 : w = 0; · subst hw0; simp
    · rw [mem_affineCone_iff_mk_mem hw0]; simp only [V₁, graphHomogZeroLocus_def,
        hyperplaneAtInfinity_def, Set.mem_inter_iff, mk_mem_zeroLocus_iff hQ_hom,
        mk_mem_zeroLocus_iff (d := fun _ ↦ 1) (fun _ ↦ isHomogeneous_X K _), eval_X, forall_const]
      rw [and_comm]; refine and_congr_right fun hw_inl ↦ ?_
      have hrep : hyperplaneInr m s (w ∘ Sum.inr) = w := by
        ext x; cases x with | inl u => cases u; exact hw_inl.symm | inr u => rfl
      have hw' : w ∘ Sum.inr ≠ 0 := fun h ↦ hw0 (by rw [← hrep, h, map_zero])
      rw [mem_affineCone_iff_mk_mem hw', show mk K (w ∘ Sum.inr) hw' ∈ V₀ ↔ ∀ j,
        eval (w ∘ Sum.inr) (rename Sum.inl (P j)) = 0 from by
          dsimp only [V₀]; rw [baseGraphZeroLocus_def, mk_mem_zeroLocus_iff hP_hom]]
      exact forall_congr' fun j ↦ by
        rw [← eval_hyperplaneInr_graphHomogPoly hd P (w ∘ Sum.inr) j, hrep]
  let I₁ := MvPolynomial.vanishingIdeal K (affineCone V₁)
  let I₀ := MvPolynomial.vanishingIdeal K (affineCone V₀)
  let π : S →+* S₀ ⧸ I₀ := (Ideal.Quotient.mk I₀).comp quotZAlgHom.toRingHom
  have hker_eq : RingHom.ker π = I₁ := by
    ext F; rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
    have hev : ∀ v : Fin m ⊕ Fin s → K, aeval v (quotZAlgHom F) = aeval (hyperplaneInr m s v) F :=
      fun v ↦ AlgHom.congr_fun (MvPolynomial.algHom_ext fun x ↦ by
        rcases x with (⟨⟨⟩⟩ | u) <;> simp [quotZAlgHom] :
        (aeval v).comp (quotZAlgHom (m := m) (s := s) (R := K)) = aeval (hyperplaneInr m s v)) F
    refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ by rw [hev]; exact h _ ((hcone_iff _).mpr ⟨rfl, hv⟩)⟩
    obtain ⟨hw0, hw'⟩ := (hcone_iff w).mp hw
    rw [← show hyperplaneInr m s (w ∘ Sum.inr) = w by
      ext x; cases x with | inl u => cases u; exact hw0.symm | inr u => rfl, ← hev]; exact h _ hw'
  have hdim := ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hker_eq.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp
      quotZAlgHom_surjective)))
  change ringKrullDim (S ⧸ MvPolynomial.vanishingIdeal K (affineCone V₁)) =
    ringKrullDim (S₀ ⧸ MvPolynomial.vanishingIdeal K (affineCone V₀)) at hdim
  rw [ringKrullDim_quotient_vanishingIdeal_affineCone,
    ringKrullDim_quotient_vanishingIdeal_affineCone] at hdim; exact_mod_cast hdim
end HyperplaneInfinityBijection
section ClosureAndDichotomy
variable {m s d : ℕ} {K : Type*} [Field K]
private lemma ringKrullDim_quotient_radical {A : Type*} [CommRing A] (I : Ideal A) :
    ringKrullDim (A ⧸ I.radical) = ringKrullDim (A ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, show PrimeSpectrum.zeroLocus (I.radical : Set A)
    = PrimeSpectrum.zeroLocus (I : Set A) by ext p; simp [PrimeSpectrum.mem_zeroLocus]]
private lemma radical_sup_eq_radical_sup_radical {A : Type*} [CommRing A] (I J : Ideal A) :
    (I ⊔ J).radical = (I.radical ⊔ J).radical :=
  le_antisymm (Ideal.radical_mono (sup_le (Ideal.le_radical.trans le_sup_left) le_sup_right))
    (Ideal.radical_le_radical_iff.mpr (sup_le (Ideal.radical_mono le_sup_left)
      (le_sup_right.trans (Ideal.le_radical (I := I ⊔ J)))))
private lemma eval₂_eval_graphLaurentAlgHom (P : Fin s → MvPolynomial (Fin m) K) (x : Fin m → K)
    {c : K} (hc : c ≠ 0) (F : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K) :
    LaurentPolynomial.eval₂ (eval x) (Units.mk0 c hc) (graphLaurentAlgHom d P F) =
      eval (Sum.elim (fun _ ↦ c) (Sum.elim x fun j ↦ eval x (P j) * c ^ (-(d - 1 : ℤ)))) F :=
  RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp) fun u ↦ by
    rcases u with (⟨⟨⟩⟩ | (i | j)) <;> simp [neg_sub] :
    (LaurentPolynomial.eval₂ (eval x) (Units.mk0 c hc)).comp (graphLaurentAlgHom d P).toRingHom =
      eval (Sum.elim (fun _ ↦ c) (Sum.elim x fun j ↦ eval x (P j) * c ^ (-(d - 1 : ℤ))))) F
/-- **Kernel of the Laurent Parametrization**:
`vanishingIdeal K (affineCone (projGraphClosure P)) = RingHom.ker (graphLaurentAlgHom d P)`. -/
theorem vanishingIdeal_affineCone_projGraphClosure_eq_ker [Infinite K]
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    MvPolynomial.vanishingIdeal K (affineCone (projGraphClosure P)) =
      RingHom.ker (graphLaurentAlgHom d P).toRingHom := by
  rw [projGraphClosure_def, vanishingIdeal_affineCone_projZariskiClosure]
  have hev_smul : ∀ (x : Fin m → K) {c : K} (hc : c ≠ 0)
      (F : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K), eval (c • graphConeVec P (c⁻¹ • x)) F =
        LaurentPolynomial.eval₂ (eval x) (Units.mk0 c hc) (graphLaurentAlgHom d P F) :=
    fun x c hc0 F ↦ by
      rw [show c • graphConeVec P (c⁻¹ • x) = Sum.elim (fun _ ↦ c) (Sum.elim x fun j ↦ eval x
          (P j) * c ^ (-(d - 1 : ℤ))) by
        ext u; cases u with
        | inl z => cases z; simp [graphConeVec_def]
        | inr u => cases u with
          | inl i => simp [graphConeVec_def, mul_inv_cancel_left₀ hc0]
          | inr j =>
            rw [graphConeVec_def, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, Sum.elim_inr,
              (hP j).eval_smul c⁻¹ x, ← mul_assoc, show c * c⁻¹ ^ d =
              c ^ (-(d - 1 : ℤ)) by rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_one_add₀ hc0,
                show 1 + -(d : ℤ) = -(d - 1 : ℤ) by omega], mul_comm]; rfl,
        eval₂_eval_graphLaurentAlgHom]
  refine le_antisymm (fun F hF ↦ ?_) (fun F hF ↦ ?_)
  · rw [mem_vanishingIdeal_iff] at hF; rw [RingHom.mem_ker]
    obtain ⟨N, L', hL'⟩ := (graphLaurentAlgHom d P F).exists_T_pow
    have hL'_zero : L' = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ MvPolynomial.funext
        fun x ↦ by
      have hpoly := Polynomial.eq_zero_of_infinite_isRoot (Polynomial.map (eval x) L')
        ((Set.finite_singleton (0 : K)).infinite_compl.mono fun c hc0 ↦ by
          have hc0' : c ≠ 0 := Set.mem_compl_singleton_iff.mp hc0
          have hF' := hF _ (smul_mem_affineCone c
            ((mem_affineCone_iff_mk_mem (graphConeVec_ne_zero P (c⁻¹ • x))).mpr ⟨_, rfl⟩))
          rw [aeval_eq_eval, hev_smul x hc0'] at hF'
          change Polynomial.IsRoot (Polynomial.map (eval x) L') c
          rw [Polynomial.IsRoot, show Polynomial.eval c (Polynomial.map (eval x) L') =
            LaurentPolynomial.eval₂ (eval x) (Units.mk0 c hc0') (Polynomial.toLaurent L') by
              rw [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval_map]; simp, hL', map_mul,
            hF', zero_mul])
      simpa [Polynomial.coeff_map] using congrArg (fun p : Polynomial K ↦ p.coeff k) hpoly
    rw [hL'_zero, map_zero] at hL'; simpa [LaurentPolynomial.mul_T_assoc, zero_mul] using
      congrArg (· * LaurentPolynomial.T (-(N : ℤ))) hL'.symm
  · rw [mem_vanishingIdeal_iff]; intro v hv
    rcases (mem_affineCone_iff).mp hv with rfl | ⟨hv0, x, hmk⟩
    · exact (MvPolynomial.mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem (k := K)
        (S := {w : Unit ⊕ Fin m ⊕ Fin s → K | ∃ c : K, c ≠ 0 ∧ w = c • graphConeVec P 0})
        (x := 0) (v := graphConeVec P 0) fun c hc0 ↦ ⟨c, hc0, by simp⟩) F fun w ⟨c, hc0, hw⟩ ↦ by
        have hF0 := hev_smul 0 hc0 F; change (graphLaurentAlgHom d P) F = 0 at hF
        rw [smul_zero, hF, map_zero, ← hw] at hF0; simpa [aeval_eq_eval] using hF0
    · rw [mk_eq_mk_iff'] at hmk; obtain ⟨c, hc⟩ := hmk
      have hc0 : c ≠ 0 := fun h0 ↦ graphConeVec_ne_zero P x (by rw [← hc, h0, zero_smul])
      have h1 := hev_smul (c⁻¹ • x) (inv_ne_zero hc0) F; change (graphLaurentAlgHom d P) F = 0 at hF
      rw [inv_inv, smul_inv_smul₀ hc0, ← hc, inv_smul_smul₀ hc0, hF, map_zero] at h1
      simpa [aeval_eq_eval] using h1

private lemma ringKrullDim_quotient_ker_graphLaurentAlgHom (P : Fin s → MvPolynomial (Fin m) K) :
    ringKrullDim (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K ⧸
      RingHom.ker (graphLaurentAlgHom d P).toRingHom) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  let f := graphLaurentAlgHom d P; let L := LaurentPolynomial (MvPolynomial (Fin m) K)
  let A := f.range; let B := MvPolynomial (Option (Fin m)) K
  let W := Localization.Away (X none : B); let eOpt := MvPolynomial.optionEquivLeft K (Fin m)
  let ι : B →ₐ[K] A := aeval (Option.elim' ⟨LaurentPolynomial.T 1, X (Sum.inl ()), by simp [f]⟩
    fun i ↦ ⟨LaurentPolynomial.C (X i), X (Sum.inr (Sum.inl i)), by simp [f]⟩)
  have hcomp_ι : (A.val.comp ι).toRingHom =
      (Polynomial.toLaurentAlg (R := MvPolynomial (Fin m) K)).toRingHom.comp eOpt.toRingHom :=
    MvPolynomial.ringHom_ext (fun r ↦ by
      simp [ι, eOpt, LaurentPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq])
      fun o ↦ by cases o with | none => simp [ι, eOpt] | some i => simp [ι, eOpt]
  have hle : (m + 1 : Cardinal) ≤ Algebra.trdeg K A := by
    have htr := trdeg_le_of_injective ι fun x y hxy ↦ eOpt.injective (Polynomial.toLaurent_injective
      (by have h1 : (A.val.comp ι).toRingHom x = (A.val.comp ι).toRingHom y := congrArg A.val hxy
          rwa [hcomp_ι] at h1))
    rwa [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_option, Cardinal.mk_fintype,
      Fintype.card_fin, Cardinal.lift_add, Cardinal.lift_one, Cardinal.lift_natCast] at htr
  let uW := (IsLocalization.Away.algebraMap_isUnit (X none : B) : IsUnit (algebraMap B W (X none)))
  let ψW : L →ₐ[K] W :=
    { LaurentPolynomial.eval₂ ((algebraMap B W).comp (rename some).toRingHom) uW.unit with
      commutes' := fun r ↦ by
        change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.C (C r)) = algebraMap K W r
        rw [LaurentPolynomial.eval₂_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, rename_C, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply] }
  have hW_inj : Function.Injective (algebraMap B W) := IsLocalization.injective (M :=
    Submonoid.powers (X none : B)) W (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr
      (X_ne_zero none)))
  have hψW_inj : Function.Injective ψW := (injective_iff_map_eq_zero ψW).mpr fun x hx ↦ by
    obtain ⟨N, p, hp⟩ := x.exists_T_pow
    have hcomp_W : (ψW.toRingHom.comp Polynomial.toLaurentAlg.toRingHom).comp eOpt.toRingHom =
        algebraMap B W := MvPolynomial.ringHom_ext (fun r ↦ by
      change ψW (Polynomial.toLaurent (eOpt (C r))) = _
      rw [MvPolynomial.optionEquivLeft_C, Polynomial.toLaurent_C]
      change LaurentPolynomial.eval₂ _ uW.unit (LaurentPolynomial.C (C r)) = _
      rw [LaurentPolynomial.eval₂_C]; simp [MvPolynomial.algebraMap_eq]) fun o ↦ by
        cases o with
        | none =>
          change ψW (Polynomial.toLaurent (eOpt (X none))) = _
          rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.toLaurent_X]
          change LaurentPolynomial.eval₂ _ uW.unit (LaurentPolynomial.T 1) = _
          rw [LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]
        | some i =>
          change ψW (Polynomial.toLaurent (eOpt (X (some i)))) = _
          rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.toLaurent_C]
          change LaurentPolynomial.eval₂ _ uW.unit (LaurentPolynomial.C (X i)) = _
          rw [LaurentPolynomial.eval₂_C]; simp
    have hp0 : algebraMap B W (eOpt.symm p) = 0 := by
      have h1 : ψW (Polynomial.toLaurent p) = 0 := by rw [hp, map_mul, show ψW x = 0 from hx,
        zero_mul]
      simpa [RingHom.comp_apply] using (RingHom.congr_fun hcomp_W (eOpt.symm p)).symm.trans
        (by simpa [eOpt] using h1)
    have hp_zero : p = 0 := by simpa using congrArg eOpt (hW_inj (hp0.trans (map_zero _).symm))
    rw [hp_zero, map_zero] at hp; simpa [LaurentPolynomial.mul_T_assoc, zero_mul] using
      congrArg (· * LaurentPolynomial.T (-(N : ℤ))) hp.symm
  have : FaithfulSMul B W := ⟨fun {a b} h ↦ hW_inj (by simpa [Algebra.smul_def] using h 1)⟩
  have htr_W : Algebra.trdeg K W = (m + 1 : Cardinal) := by
    have h1 := lift_trdeg_add_eq K B W
    rw [trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic W (Submonoid.powers (X none : B))),
      Cardinal.lift_zero, add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_option,
      Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_add, Cardinal.lift_one,
      Cardinal.lift_natCast] at h1; simpa [Cardinal.lift_id] using h1.symm
  have hker : RingHom.ker f.toRingHom = RingHom.ker f.rangeRestrict := by
    ext q; change f q = 0 ↔ f.rangeRestrict q = 0; simp [Subtype.ext_iff]
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  rw [ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective f.rangeRestrict_surjective)),
    TauCeti.ringKrullDim_eq_toNat_trdeg K A, le_antisymm ((trdeg_le_of_injective (ψW.comp A.val)
      (hψW_inj.comp Subtype.val_injective)).trans_eq htr_W) hle]; simp
/-- **Affine Cone Dimension of `projGraphClosure P`**: `affineConeDim K (projGraphClosure P)` is
`m + 1`. -/
theorem affineConeDim_projGraphClosure [Infinite K]
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    affineConeDim K (projGraphClosure P) = m + 1 := by
  have hdim : ringKrullDim (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K ⧸ MvPolynomial.vanishingIdeal K
      (affineCone (projGraphClosure P))) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
    rw [vanishingIdeal_affineCone_projGraphClosure_eq_ker hP]
    exact ringKrullDim_quotient_ker_graphLaurentAlgHom P
  rw [ringKrullDim_quotient_vanishingIdeal_affineCone] at hdim; exact_mod_cast hdim
/-- **Projective Dimension of `projGraphClosure P`**: `projDim K (projGraphClosure P) = m`. -/
theorem projDim_projGraphClosure [Infinite K]
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    projDim K (projGraphClosure P) = m := by
  rw [projDim_def, affineConeDim_projGraphClosure hP]; omega
private lemma ringKrullDim_baseGraphIdeal_add_s {P : Fin s → MvPolynomial (Fin m) K} :
    ringKrullDim (MvPolynomial (Fin m ⊕ Fin s) K ⧸
      Ideal.span (Set.range fun j : Fin s ↦ rename Sum.inl (P j))) =
      ringKrullDim (MvPolynomial (Fin m) K ⧸ baseIdeal P) + (s : WithBot ℕ∞) := by
  let S₀ := MvPolynomial (Fin m ⊕ Fin s) K
  let J : Ideal S₀ := Ideal.span (Set.range fun j : Fin s ↦ rename Sum.inl (P j))
  let e := (renameEquiv K (Equiv.sumComm (Fin m) (Fin s))).trans (sumAlgEquiv K (Fin s) (Fin m))
  have he_inl : ∀ p : MvPolynomial (Fin m) K, e (rename Sum.inl p) = C p := fun p ↦ by
    have h1 : renameEquiv K (Equiv.sumComm (Fin m) (Fin s)) (rename Sum.inl p) =
        rename Sum.inr p := by
      change rename (Equiv.sumComm (Fin m) (Fin s)) (rename Sum.inl p) = _; rw [rename_rename]; rfl
    simpa [e, h1] using AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr K (Fin s) (Fin m)) p
  let J_out : Ideal (MvPolynomial (Fin s) (MvPolynomial (Fin m) K)) :=
    Ideal.map (C : MvPolynomial (Fin m) K →+* MvPolynomial (Fin s) (MvPolynomial (Fin m) K))
      (baseIdeal P)
  have hmap_eq : J_out = J.map (e.toRingEquiv : S₀ →+*
      MvPolynomial (Fin s) (MvPolynomial (Fin m) K)) := by
    dsimp only [J_out]; rw [baseIdeal_def, Ideal.map_span, Ideal.map_span]; congr 1; ext g
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact (exists_congr fun j ↦ by simp [he_inl]).symm
  have : IsNoetherianRing (MvPolynomial (Fin m) K ⧸ baseIdeal P) :=
    isNoetherianRing_of_surjective _ _ _ Ideal.Quotient.mk_surjective
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv J J_out e.toRingEquiv hmap_eq),
    ringKrullDim_eq_of_ringEquiv (MvPolynomial.quotientEquivQuotientMvPolynomial
      (baseIdeal P)).symm.toRingEquiv, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    Nat.card_eq_fintype_card, Fintype.card_fin]
/-- **Cone Dimension of `V_P`**:
`(affineConeDim K (baseGraphZeroLocus P) : WithBot ℕ∞) = ringKrullDim (K[X] ⧸ baseIdeal P) + s`.
-/
theorem affineConeDim_baseGraphZeroLocus_eq [IsAlgClosed K] (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    (affineConeDim K (baseGraphZeroLocus P) : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial (Fin m) K ⧸ baseIdeal P) + (s : WithBot ℕ∞) := by
  rw [← ringKrullDim_quotient_vanishingIdeal_affineCone, baseGraphZeroLocus_def,
    affineCone_zeroLocus_of_isHomogeneous hd (fun j ↦ (hP j).rename_isHomogeneous),
    vanishingIdeal_zeroLocus_eq_radical (K := K), ringKrullDim_quotient_radical]
  exact ringKrullDim_baseGraphIdeal_add_s
/-- Lower bound `m ≤ affineConeDim K (baseGraphZeroLocus P)` for positive-degree `P`. -/
theorem card_le_affineConeDim_baseGraphZeroLocus [IsAlgClosed K] (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    m ≤ affineConeDim K (baseGraphZeroLocus P) := by
  let R := MvPolynomial (Fin m) K; let 𝔪 := idealOfVars (Fin m) K
  have hsub : Set.range P ⊆ 𝔪 := Set.range_subset_iff.mpr fun j ↦ by
    dsimp only [𝔪]; rw [← ker_constantCoeff]; exact (hP j).constantCoeff_eq_zero (by omega)
  have hht := Ideal.height_le_height_add_encard_of_subset (Set.range P) (p := 𝔪) hsub
  rw [MvPolynomial.height_eq_natCard_of_isMaximal 𝔪, Nat.card_eq_fintype_card, Fintype.card_fin]
    at hht
  change (m : ℕ∞) ≤ (𝔪.map (Ideal.Quotient.mk (baseIdeal P))).height + (Set.range P).encard at hht
  have hm_prime : (𝔪.map (Ideal.Quotient.mk (baseIdeal P))).IsPrime :=
    (Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker, baseIdeal_def]; exact Ideal.span_le.mpr hsub)).isPrime
  have hle_top : (m : ℕ∞) ≤ (𝔪.map (Ideal.Quotient.mk (baseIdeal P))).height + s :=
    hht.trans (add_le_add_right (by rw [← Set.image_univ]; exact
      (Set.encard_image_le P Set.univ).trans (by simp)) _)
  have hm_le : (m : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ baseIdeal P) + (s : WithBot ℕ∞) := by
    have hle1 : (m : WithBot ℕ∞) ≤ ((𝔪.map (Ideal.Quotient.mk (baseIdeal P))).height : WithBot ℕ∞)
        + (s : WithBot ℕ∞) := by exact_mod_cast hle_top
    exact hle1.trans (add_le_add_left Ideal.height_le_ringKrullDim_of_isPrime (s : WithBot ℕ∞))
  rw [← affineConeDim_baseGraphZeroLocus_eq hd hP] at hm_le; exact_mod_cast hm_le
/-- `projGraphClosure P ⊆ graphHomogZeroLocus d P` for `1 ≤ d` and `P` homogeneous of degree `d`. -/
theorem projGraphClosure_subset_graphHomogZeroLocus (hd : 1 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    projGraphClosure P ⊆ graphHomogZeroLocus d P := by
  have hpts : projGraphPoints P ⊆ graphHomogZeroLocus d P := by
    rintro _ ⟨x, rfl⟩
    rw [graphHomogZeroLocus_def, mk_mem_zeroLocus_iff (graphHomogPoly_isHomogeneous hd hP)]
    intro j; simp [graphHomogPoly_def, eval_rename, Function.comp_def, graphConeVec_def]
  have hcone := affineCone_zeroLocus_of_isHomogeneous hd (graphHomogPoly_isHomogeneous hd hP)
  rw [← graphHomogZeroLocus_def, ← graphHomogIdeal_def] at hcone
  intro L hL; rw [← rep_mem_affineCone_iff, hcone]
  exact ((projGraphClosure_def P ▸ affineCone_projZariskiClosure (projGraphPoints P)) ▸
    MvPolynomial.zariskiClosure_le_zeroLocus_iff.mpr (hcone ▸ affineCone_mono hpts))
    (rep_mem_affineCone_iff.mpr hL)

/-- **Projective Complete Intersection Dichotomy (`ci iff sat`)**:
`affineConeDim K (baseGraphZeroLocus P) = m ↔ graphHomogZeroLocus d P = projGraphClosure P`. -/
theorem affineConeDim_baseGraphZeroLocus_eq_iff [IsAlgClosed K] (hd : 2 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    affineConeDim K (baseGraphZeroLocus P) = m ↔ graphHomogZeroLocus d P = projGraphClosure P := by
  let S := MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K; let Z : S := X (Sum.inl ())
  let I_Q := graphHomogIdeal d P; let I_G := RingHom.ker (graphLaurentAlgHom d P).toRingHom
  have hd1 : 1 ≤ d := by omega
  have hcone_VQ := affineCone_zeroLocus_of_isHomogeneous hd1 (graphHomogPoly_isHomogeneous hd1 hP)
  rw [← graphHomogZeroLocus_def, ← graphHomogIdeal_def] at hcone_VQ
  have hcone_cl : affineCone (projGraphClosure P) = MvPolynomial.zeroLocus K I_G := by
    rw [projGraphClosure_def, affineCone_projZariskiClosure, zariskiClosure_apply,
      ← vanishingIdeal_affineCone_projZariskiClosure, ← projGraphClosure_def,
      vanishingIdeal_affineCone_projGraphClosure_eq_ker hP]
  refine ⟨fun hdim ↦ ?_, fun heq ↦ ?_⟩
  · have hdim_base : ringKrullDim (MvPolynomial (Fin m) K ⧸ baseIdeal P) + (s : WithBot ℕ∞) =
        (m : WithBot ℕ∞) := by rw [← affineConeDim_baseGraphZeroLocus_eq hd1 hP, hdim]
    exact affineCone_injective (by rw [hcone_VQ, hcone_cl,
      graphHomogIdeal_eq_ker_graphLaurentAlgHom hd1 (isSMulRegular_Z_quotient_graphHomogIdeal hd1 hP
        ((isRegular_mvPolynomial_iff_ringKrullDim_add_eq (fun _ ↦ hd1) hP).mpr hdim_base))])
  · have hIG_prime : I_G.IsPrime := RingHom.ker_isPrime _
    have hrad_eq : I_Q.radical = I_G := by
      have h1 : I_Q.radical = I_G.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I_Q,
          ← vanishingIdeal_zeroLocus_eq_radical (K := K) I_G, ← hcone_VQ, heq, hcone_cl]
      rwa [hIG_prime.isRadical.radical] at h1
    let J_P : Ideal (MvPolynomial (Fin m ⊕ Fin s) K) :=
      Ideal.span (Set.range fun j : Fin s ↦ rename Sum.inl (P j))
    have hsup_ker : I_Q ⊔ Ideal.span {Z} = J_P.comap quotZAlgHom.toRingHom := by
      have hP_ren : ∀ j, quotZAlgHom (m := m) (s := s) (R := K)
          (rename (Sum.inr ∘ Sum.inl) (P j)) = rename Sum.inl (P j) := fun j ↦
        AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [quotZAlgHom] :
          quotZAlgHom.comp (rename (Sum.inr ∘ Sum.inl)) =
            (rename Sum.inl : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m ⊕ Fin s) K)) (P j)
      have hmemZ : Z ∈ J_P.comap quotZAlgHom.toRingHom := by
        dsimp only [Z, quotZAlgHom]
        rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl]
        exact J_P.zero_mem
      refine le_antisymm (sup_le (Ideal.span_le.mpr fun _ hx ↦ by
        obtain ⟨j, hj⟩ := hx; rw [← hj, SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]; change quotZAlgHom (graphHomogPoly d P j) ∈ J_P
        rw [graphHomogPoly_def, map_sub, map_mul, map_pow, hP_ren j, show quotZAlgHom (m := m)
          (s := s) (R := K) (X (Sum.inl ())) = 0 by simp [quotZAlgHom], zero_pow (by omega :
          d - 1 ≠ 0), mul_zero, sub_zero]; exact Ideal.subset_span ⟨j, rfl⟩)
        ((Ideal.span_singleton_le_iff_mem _).mpr hmemZ)) fun F hF ↦ ?_
      have hren_mem : ∀ f ∈ J_P, rename Sum.inr f ∈ I_Q ⊔ Ideal.span {Z} := fun f hf ↦ by
        refine Submodule.span_induction (fun _ hx ↦ ?_) (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
          (fun c _ _ hg ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hg) hf
        obtain ⟨j, hj⟩ := hx; rw [← hj]
        rw [show rename (Sum.inr : Fin m ⊕ Fin s → Unit ⊕ Fin m ⊕ Fin s) (rename Sum.inl (P j)) =
            graphHomogPoly d P j + (X (Sum.inr (Sum.inr j)) * Z ^ (d - 2)) * Z by
          rw [graphHomogPoly_def, rename_rename, show Z ^ (d - 1) = Z ^ (d - 2) * Z by
            rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]]; ring]
        exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩))
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
      rw [show F = rename Sum.inr (quotZAlgHom F) + (F - rename Sum.inr (quotZAlgHom F)) by ring]
      exact Ideal.add_mem _ (hren_mem _ hF) (Ideal.mem_sup_right (sub_rename_inr_quotZAlgHom_mem F))
    have hdim_LHS : ringKrullDim (S ⧸ (I_Q ⊔ Ideal.span {Z})) =
        (affineConeDim K (baseGraphZeroLocus P) : WithBot ℕ∞) := by
      let π := (Ideal.Quotient.mk J_P).comp quotZAlgHom.toRingHom
      rw [ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq (by rw [hsup_ker]; ext F; simp [π,
          Ideal.Quotient.eq_zero_iff_mem] : I_Q ⊔ Ideal.span {Z} = RingHom.ker π)).trans
          (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp
          quotZAlgHom_surjective))), ringKrullDim_baseGraphIdeal_add_s,
        ← affineConeDim_baseGraphZeroLocus_eq hd1 hP]
    have : IsDomain (S ⧸ I_G) := (Ideal.Quotient.isDomain_iff_prime I_G).mpr hIG_prime
    have hz_ne : Ideal.Quotient.mk I_G Z ≠ 0 := fun hz0 ↦ by
      have hT0 : (LaurentPolynomial.T 1 : LaurentPolynomial (MvPolynomial (Fin m) K)) = 0 := by
        simpa [Z, I_G] using RingHom.mem_ker.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz0)
      simpa using congrArg (fun p : LaurentPolynomial (MvPolynomial (Fin m) K) ↦ p.coeff 1) hT0
    have hdim_RHS : ringKrullDim (S ⧸ (I_G ⊔ Ideal.span {Z})) + 1 ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringEquiv ((DoubleQuot.quotQuotEquivQuotSup I_G
          (Ideal.span {Z})).symm.trans (Ideal.quotEquivOfEq (by rw [Ideal.map_span,
            Set.image_singleton]))), ← ringKrullDim_quotient_ker_graphLaurentAlgHom P]
      exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hz_ne)
    have hrad_sup : (I_Q ⊔ Ideal.span {Z}).radical = (I_G ⊔ Ideal.span {Z}).radical := calc
      (I_Q ⊔ Ideal.span {Z}).radical = (I_Q.radical ⊔ Ideal.span {Z}).radical :=
        radical_sup_eq_radical_sup_radical _ _
      _ = (I_G ⊔ Ideal.span {Z}).radical := by rw [hrad_eq]
    rw [← ringKrullDim_quotient_radical (I_G ⊔ Ideal.span {Z}), ← hrad_sup,
      ringKrullDim_quotient_radical, hdim_LHS] at hdim_RHS
    have h1 : affineConeDim K (baseGraphZeroLocus P) + 1 ≤ m + 1 := by exact_mod_cast hdim_RHS
    exact le_antisymm (by omega) (card_le_affineConeDim_baseGraphZeroLocus hd1 hP)
/-- Five-way equivalence for graph homogenization over `[IsAlgClosed K]` when `2 ≤ d`. -/
theorem graphHomogZeroLocus_eq_projGraphClosure_tfae [IsAlgClosed K] (hd : 2 ≤ d)
    {P : Fin s → MvPolynomial (Fin m) K} (hP : ∀ j, (P j).IsHomogeneous d) :
    List.TFAE [IsRegular (MvPolynomial (Fin m) K) (List.ofFn P),
      ringKrullDim (MvPolynomial (Fin m) K ⧸ baseIdeal P) + (s : WithBot ℕ∞) = (m : WithBot ℕ∞),
      affineConeDim K (baseGraphZeroLocus P) = m, graphHomogZeroLocus d P = projGraphClosure P,
      IsSMulRegular (MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K ⧸ graphHomogIdeal d P)
        (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin m ⊕ Fin s) K)] := by
  have hd1 : 1 ≤ d := by omega
  tfae_have 1 ↔ 2 := isRegular_mvPolynomial_iff_ringKrullDim_add_eq (fun _ ↦ hd1) hP
  tfae_have 2 ↔ 3 := by rw [← affineConeDim_baseGraphZeroLocus_eq hd1 hP]; exact_mod_cast Iff.rfl
  tfae_have 3 ↔ 4 := affineConeDim_baseGraphZeroLocus_eq_iff hd hP
  tfae_have 1 → 5 := fun h ↦ isSMulRegular_Z_quotient_graphHomogIdeal hd1 hP h
  tfae_have 5 → 4 := fun hZ ↦ affineCone_injective <| by
    rw [graphHomogZeroLocus_def, affineCone_zeroLocus_of_isHomogeneous hd1
        (graphHomogPoly_isHomogeneous hd1 hP), projGraphClosure_def, affineCone_projZariskiClosure,
      zariskiClosure_apply, ← vanishingIdeal_affineCone_projZariskiClosure, ← projGraphClosure_def,
      vanishingIdeal_affineCone_projGraphClosure_eq_ker hP, ← graphHomogIdeal_def,
      ← graphHomogIdeal_eq_ker_graphLaurentAlgHom hd1 hZ]
  tfae_finish
end ClosureAndDichotomy
end ProjectiveDichotomy
/-! ### 5. Concrete `[Nontrivial]` witnesses over `ℚ` and `ℂ` -/
section Witnesses
/-- Complete-intersection quadratic witness `![X 0 ^ 2 - X 1 * X 2]` (`m = 3, s = 1`). -/
noncomputable def ciWitnessPoly (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 3) R :=
  ![X 0 ^ 2 - X 1 * X 2]
/-- Non-complete-intersection quadratic witness `![X 0 ^ 2, X 0 * X 1]` (`m = 2, s = 2`). -/
noncomputable def nonCIWitnessPoly (R : Type*) [CommRing R] : Fin 2 → MvPolynomial (Fin 2) R :=
  ![X 0 ^ 2, X 0 * X 1]
/-- Homogeneity of `ciWitnessPoly R` in degree `2`. -/
theorem ciWitnessPoly_isHomogeneous (R : Type*) [CommRing R] :
    ∀ j : Fin 1, (ciWitnessPoly R j).IsHomogeneous 2 := fun j ↦ by
  fin_cases j; exact (isHomogeneous_X_pow 0 2).sub ((isHomogeneous_X R 1).mul (isHomogeneous_X R 2))
/-- Homogeneity of `nonCIWitnessPoly R` in degree `2`. -/
theorem nonCIWitnessPoly_isHomogeneous (R : Type*) [CommRing R] :
    ∀ j : Fin 2, (nonCIWitnessPoly R j).IsHomogeneous 2 := fun j ↦ by
  fin_cases j; exacts [isHomogeneous_X_pow 0 2, (isHomogeneous_X R 0).mul (isHomogeneous_X R 1)]
private lemma isRegular_ciWitnessPoly (K : Type*) [Field K] :
    IsRegular (MvPolynomial (Fin 3) K) (List.ofFn (ciWitnessPoly K)) := by
  have hne : (X 0 ^ 2 - X 1 * X 2 : MvPolynomial (Fin 3) K) ≠ 0 :=
    fun h ↦ by have hev := congrArg (eval ![1, 0, 0]) h; simp at hev
  have hle : Ideal.ofList [X 0 ^ 2 - X 1 * X 2] ≤ idealOfVars (Fin 3) K := by
    rw [Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem, ← ker_constantCoeff,
      RingHom.mem_ker]; exact (ciWitnessPoly_isHomogeneous K 0).constantCoeff_eq_zero (by decide)
  simpa [ciWitnessPoly, List.ofFn_succ] using (isRegular_iff _ _).mpr
    ⟨(isWeaklyRegular_singleton_iff _ _).mpr (isSMulRegular_iff_right_eq_zero_of_smul.mpr fun _ hy ↦
      (mul_eq_zero.mp hy).resolve_left hne), fun h ↦ by
        rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
        exact (isMaximal_idealOfVars (Fin 3) K).ne_top ((Ideal.eq_top_iff_one _).mpr
          (hle (h ▸ Submodule.mem_top)))⟩
/-- Positive witness over `ℚ`: `![X 0 ^ 2 - X 1 * X 2]` is regular in `MvPolynomial (Fin 3) ℚ`. -/
theorem isRegular_ciWitnessPoly_rat :
    IsRegular (MvPolynomial (Fin 3) ℚ) (List.ofFn (ciWitnessPoly ℚ)) := isRegular_ciWitnessPoly ℚ
/-- Positive witness over `ℚ`: `graphHomogIdeal 2 (ciWitnessPoly ℚ)` is prime and saturated. -/
theorem isPrime_and_isSaturated_graphHomogIdeal_ciWitness_rat :
    (graphHomogIdeal 2 (ciWitnessPoly ℚ)).IsPrime ∧ (graphHomogHomogeneousIdeal 2
      (ciWitnessPoly ℚ) (by decide) (ciWitnessPoly_isHomogeneous ℚ)).IsSaturated :=
  ⟨isPrime_graphHomogIdeal (by decide) (ciWitnessPoly_isHomogeneous ℚ) isRegular_ciWitnessPoly_rat,
    isSaturated_graphHomogHomogeneousIdeal (by decide) (ciWitnessPoly_isHomogeneous ℚ)
      (isSMulRegular_Z_quotient_graphHomogIdeal (by decide) (ciWitnessPoly_isHomogeneous ℚ)
        isRegular_ciWitnessPoly_rat)⟩
/-- Positive witness over `ℂ`: `affineConeDim ℂ V_P = 3` and `V_Q = projGraphClosure`. -/
theorem affineConeDim_and_graphHomogZeroLocus_eq_ciWitness_complex :
    affineConeDim ℂ (baseGraphZeroLocus (ciWitnessPoly ℂ)) = 3 ∧
      graphHomogZeroLocus 2 (ciWitnessPoly ℂ) = projGraphClosure (ciWitnessPoly ℂ) :=
  let h := ((graphHomogZeroLocus_eq_projGraphClosure_tfae (m := 3) (s := 1) (d := 2) (K := ℂ)
    (by decide) (ciWitnessPoly_isHomogeneous ℂ)).out 1 3).mp (isRegular_ciWitnessPoly ℂ)
  ⟨h, (affineConeDim_baseGraphZeroLocus_eq_iff (by decide) (ciWitnessPoly_isHomogeneous ℂ)).mp h⟩
private lemma not_isRegular_nonCIWitnessPoly (K : Type*) [Field K] :
    ¬ IsRegular (MvPolynomial (Fin 2) K) (List.ofFn (nonCIWitnessPoly K)) := fun hreg ↦ by
  have hw := hreg.toIsWeaklyRegular
  rw [show List.ofFn (nonCIWitnessPoly K) = [X 0 ^ 2, X 0 * X 1] by simp [nonCIWitnessPoly,
    List.ofFn_succ], isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at hw
  have hX0 := hw.2 _ (by rw [smul_eq_mul, ← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul,
    Ideal.mul_top, Ideal.mem_span_singleton]; exact ⟨X 1, by ring⟩)
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton] at hX0; obtain ⟨q, hq⟩ := hX0
  have hc := congrArg (fun f : MvPolynomial (Fin 2) K ↦ f.coeff (Finsupp.single 0 1)) hq
  simp only [coeff_X, ↓reduceIte, X_pow_eq_monomial, mul_comm, coeff_mul_monomial'] at hc
  split_ifs at hc with hle
  · have h0 := hle 0; simp at h0
  · exact one_ne_zero hc
/-- Negative witness over `ℚ`: `![X 0 ^ 2, X 0 * X 1]` is not regular over `ℚ`. -/
theorem not_isRegular_nonCIWitnessPoly_rat :
    ¬ IsRegular (MvPolynomial (Fin 2) ℚ) (List.ofFn (nonCIWitnessPoly ℚ)) :=
  not_isRegular_nonCIWitnessPoly ℚ
/-- Negative witness over `ℚ`: `Z = X (Sum.inl ())` is not regular modulo `graphHomogIdeal`. -/
theorem not_isSMulRegular_Z_nonCIWitness_rat :
    ¬ IsSMulRegular (MvPolynomial (Unit ⊕ Fin 2 ⊕ Fin 2) ℚ ⧸ graphHomogIdeal 2
      (nonCIWitnessPoly ℚ)) (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin 2 ⊕ Fin 2) ℚ) := fun hZ ↦ by
  let S := MvPolynomial (Unit ⊕ Fin 2 ⊕ Fin 2) ℚ
  let F : S := X (Sum.inr (Sum.inl 1)) * X (Sum.inr (Sum.inr 0)) -
    X (Sum.inr (Sum.inl 0)) * X (Sum.inr (Sum.inr 1))
  have hF := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hZ F (by
    rw [smul_eq_mul, show (X (Sum.inl ()) : S) * F = X (Sum.inr (Sum.inl 0)) * graphHomogPoly 2
      (nonCIWitnessPoly ℚ) 1 - X (Sum.inr (Sum.inl 1)) * graphHomogPoly 2 (nonCIWitnessPoly ℚ) 0
      by simp only [F, graphHomogPoly_def, nonCIWitnessPoly, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_mul, map_pow, rename_X, Function.comp_apply]; ring]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)))
  let p : Unit ⊕ Fin 2 ⊕ Fin 2 → ℚ := Sum.elim (fun _ ↦ 0) (Sum.elim ![0, 1] ![1, 0])
  have hev := (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; fin_cases j <;>
    simp [graphHomogPoly_def, nonCIWitnessPoly, p]) :
    graphHomogIdeal 2 (nonCIWitnessPoly ℚ) ≤ RingHom.ker (eval p)) hF
  simp [RingHom.mem_ker, F, p] at hev
/-- Negative witness over `ℂ`: `affineConeDim ℂ V_P = 3 > 2` and `V_Q ≠ projGraphClosure`. -/
theorem affineConeDim_and_graphHomogZeroLocus_ne_nonCIWitness_complex :
    affineConeDim ℂ (baseGraphZeroLocus (nonCIWitnessPoly ℂ)) = 3 ∧
      2 < affineConeDim ℂ (baseGraphZeroLocus (nonCIWitnessPoly ℂ)) ∧
      graphHomogZeroLocus 2 (nonCIWitnessPoly ℂ) ≠ projGraphClosure (nonCIWitnessPoly ℂ) := by
  have htfae := graphHomogZeroLocus_eq_projGraphClosure_tfae (m := 2) (s := 2) (d := 2) (K := ℂ)
    (by decide) (nonCIWitnessPoly_isHomogeneous ℂ)
  let I0 : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {X 0}
  have hI0 : I0.IsPrime := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr prime_X
  have hrad : (baseIdeal (nonCIWitnessPoly ℂ)).radical = I0 := le_antisymm
    (hI0.isRadical.radical_le_iff.mpr (Ideal.span_le.mpr (by
      rintro _ ⟨j, rfl⟩; fin_cases j <;> simp only [nonCIWitnessPoly]
      · exact pow_two (X 0 : MvPolynomial (Fin 2) ℂ) ▸
          Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))))
    ((Ideal.span_singleton_le_iff_mem _).mpr
      ⟨2, by rw [baseIdeal_def]; exact Ideal.subset_span ⟨0, by simp [nonCIWitnessPoly]⟩⟩)
  let π : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ := aeval ![0, X 0]
  have hsub : ∀ f : MvPolynomial (Fin 2) ℂ,
      f - rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (π f) ∈ I0 := by
    intro f; induction f using MvPolynomial.induction_on with
    | C _ => simp [π]
    | add g h ihg ihh => simpa [map_add, sub_add_sub_comm] using Ideal.add_mem _ ihg ihh
    | mul_X g i ihg =>
      fin_cases i
      · change g * X 0 - rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (π (g * X 0)) ∈ I0
        simp only [map_mul, π, aeval_X, Matrix.cons_val_zero, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · change g * X 1 - rename (fun _ : Fin 1 ↦ (1 : Fin 2)) (π (g * X 1)) ∈ I0
        rw [map_mul, show π (X 1) = X 0 by simp [π], map_mul, rename_X, ← sub_mul]
        exact Ideal.mul_mem_right _ _ ihg
  have hkerπ : RingHom.ker π.toRingHom = I0 := le_antisymm (fun f hf ↦ by
    have h := hsub f; change π f = 0 at hf; rwa [hf, map_zero, sub_zero] at h)
    ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [RingHom.mem_ker, π]))
  have hsurjπ : Function.Surjective π.toRingHom := fun q ↦ ⟨rename (fun _ ↦ 1) q,
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp [π] :
      π.comp (rename fun _ : Fin 1 ↦ (1 : Fin 2)) = AlgHom.id ℂ _) q⟩
  have hdim_P : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ baseIdeal (nonCIWitnessPoly ℂ)) = 1 := by
    rw [← ringKrullDim_quotient_radical, hrad, ringKrullDim_eq_of_ringEquiv
      ((Ideal.quotEquivOfEq hkerπ.symm).trans (RingHom.quotientKerEquivOfSurjective hsurjπ)),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hdim : affineConeDim ℂ (baseGraphZeroLocus (nonCIWitnessPoly ℂ)) = 3 := by
    have h := affineConeDim_baseGraphZeroLocus_eq (m := 2) (s := 2) (d := 2) (K := ℂ) (by decide)
      (nonCIWitnessPoly_isHomogeneous ℂ); rw [hdim_P] at h; norm_cast at h
  exact ⟨hdim, by omega, fun h ↦ not_isRegular_nonCIWitnessPoly ℂ ((htfae.out 4 1).mp h)⟩
end Witnesses
end PaperLib.AlgebraicGeometry
