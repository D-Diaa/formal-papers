/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LeftExact
public import TauCeti.LinearAlgebra.Dual.Basis
public import TauCeti.LinearAlgebra.Orientation.Exact.Pair

import TauCeti.LinearAlgebra.Ray

/-!
# Dual Orientations, Exact Sequence Duality, and Bilinear Discriminants

This module develops the orientation calculus of linear dual modules over commutative rings and
strictly linearly ordered commutative rings:

1. **Dual basis transition determinants**: for finite bases `b` and `b'` of an `R`-module `M`, the
   transition matrix between `b.dualBasis` and `b'.dualBasis` in `Module.Dual R M` is the transpose
   of `b'.toMatrix b`, giving `b.dualBasis.det b'.dualBasis = b'.det b`
   (`PaperLib.Module.Basis.dualBasis_det_dualBasis`), `b.det b' * b.dualBasis.det b'.dualBasis = 1`
   (`PaperLib.Module.Basis.det_mul_dualBasis_det`), and the ordered-ring orientation comparisons
   `PaperLib.Module.Basis.dualBasis_orientation_eq_iff` and
   `PaperLib.Module.Basis.dualBasis_orientation_eq_neg_iff`.
2. **Dual orientations and contravariant functoriality**: for a finite free `R`-module `M` and
   `hι : Fintype.card ι = Module.finrank R M`, `PaperLib.Orientation.dual` assigns to `o` its
   canonical dual orientation on `Module.Dual R M` (retaining both signs in rank zero), bundled as
   `PaperLib.Orientation.dualEquiv`, with contravariant naturality
   `PaperLib.Orientation.dual_map` and `PaperLib.Orientation.map_dualMap_dual`, reindexing
   `PaperLib.Orientation.reindex_dual`, bidual reflexivity `PaperLib.Orientation.map_evalEquiv`,
   and product compatibility `PaperLib.Orientation.dual_prod`.
3. **Koszul sign law for dualized short exact sequences**: for a short exact sequence
   `0 → A → B → C → 0` with finite free outer terms of ranks `m` and `n`, the dual sequence
   `0 → C^* → B^* → A^* → 0` is short exact (`LinearMap.dualMap_injective_of_surjective`,
   `LinearMap.exact_lcomp_of_exact_of_surjective`,
   `PaperLib.LinearMap.dualMap_surjective_of_projective`), and dualizing `Orientation.ofExact`
   introduces the Koszul sign `(-1) ^ (m * n)` (`PaperLib.Orientation.dual_ofExact`), witnessed
   non-vacuously at `m = n = 1` over `ℤ` (`PaperLib.Orientation.dual_ofExact_inl_snd_int_eq_neg`).
4. **Bilinear discriminant criterion**: for an `R`-bilinear form `B : M →ₗ[R] M →ₗ[R] R` whose left
   evaluation is an equivalence `eB : M ≃ₗ[R] Module.Dual R M`, the Gram determinant in any basis
   `b` is a unit (`PaperLib.LinearMap.isUnit_gram_det_of_equiv`), and `eB` maps *every* orientation
   `o` to `o.dual` iff the Gram determinant is positive
   (`PaperLib.Orientation.map_eq_dual_iff_gram_det_pos`) and to `-o.dual` iff it is negative
   (`PaperLib.Orientation.map_eq_neg_dual_iff_gram_det_neg`), witnessed on `ℤ × ℤ` by
   `PaperLib.LinearMap.intEuclideanBilin` and `PaperLib.LinearMap.intLorentzBilin`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Orientation.dual`: canonical dual orientation on `Module.Dual R M`.
* `PaperLib.Orientation.dualEquiv`: equivalence between orientations of `M` and `Module.Dual R M`.
* `PaperLib.LinearMap.intEuclideanBilin`, `PaperLib.LinearMap.intEuclideanEquiv`: standard
  Euclidean `ℤ`-bilinear pairing on `ℤ × ℤ` and its musical equivalence.
* `PaperLib.LinearMap.intLorentzBilin`, `PaperLib.LinearMap.intLorentzEquiv`: Lorentzian
  `ℤ`-bilinear pairing on `ℤ × ℤ` and its musical equivalence.

## Main results

* `PaperLib.Module.Basis.dualBasis_det_dualBasis`, `PaperLib.Module.Basis.det_mul_dualBasis_det`,
  `PaperLib.Module.Basis.dualBasis_orientation_eq_iff`,
  `PaperLib.Module.Basis.dualBasis_orientation_eq_neg_iff`: dual basis transition determinants and
  orientation comparisons.
* `PaperLib.Orientation.dual_eq_smul_dualBasis_orientation`,
  `PaperLib.Orientation.dual_basis_orientation`, `PaperLib.Orientation.dual_neg`,
  `PaperLib.Orientation.dual_units_smul`, `PaperLib.Orientation.signBasis_dual`: algebraic and
  sign properties of dual orientations.
* `PaperLib.Orientation.dual_map`, `PaperLib.Orientation.map_dualMap_dual`,
  `PaperLib.Orientation.reindex_dual`, `PaperLib.Orientation.map_evalEquiv`,
  `PaperLib.Orientation.dual_prod`: functoriality, biduality, and product compatibility.
* `PaperLib.LinearMap.dualMap_surjective_of_projective`, `PaperLib.Orientation.dual_ofExact`,
  `PaperLib.Orientation.dual_ofExact_of_even`: dual short exactness and Koszul sign law.
* `PaperLib.LinearMap.isUnit_gram_det_of_equiv`,
  `PaperLib.Orientation.map_eq_dual_iff_gram_det_pos`,
  `PaperLib.Orientation.map_eq_neg_dual_iff_gram_det_neg`: bilinear discriminant criterion.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* [S. Lang, *Algebra*][lang_2002] (2002), 3rd ed., Graduate Texts in Mathematics, vol. 211,
  Springer, New York, doi:10.1007/978-1-4613-0041-0.
* [J. M. Lee, *Introduction to Smooth Manifolds*][lee_2012] (2012), 2nd ed., Graduate Texts in
  Mathematics, vol. 218, Springer, New York, doi:10.1007/978-1-4419-9982-5.

## Tags

orientation, dual space, dual basis, short exact sequence, Koszul sign, bilinear discriminant
-/

public section

open Matrix Module

namespace PaperLib

/-! ### 1. Dual basis transition determinants and orientation comparisons -/

namespace Module.Basis

section CommRingFinite

variable {R M N ι ι' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Finite ι] [Finite ι']

private lemma dualBasis_toMatrix_dualBasis [DecidableEq ι] (b b' : Basis ι R M) :
    b.dualBasis.toMatrix b'.dualBasis = (b'.toMatrix b)ᵀ := by
  ext i j
  rw [Basis.toMatrix_apply, Basis.dualBasis_repr, Matrix.transpose_apply,
    Basis.toMatrix_apply, Basis.coe_dualBasis, Basis.coord_apply]

private lemma dualBasis_map [DecidableEq ι] (b : Basis ι R M) (e : M ≃ₗ[R] N) :
    (b.map e).dualBasis = b.dualBasis.map e.dualMap.symm := by
  ext i y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [Basis.map_repr]

private lemma dualBasis_reindex [DecidableEq ι] [DecidableEq ι'] (b : Basis ι R M) (σ : ι ≃ ι') :
    (b.reindex σ).dualBasis = b.dualBasis.reindex σ := by
  ext i x; simp

private lemma dualBasis_dualBasis [DecidableEq ι] [Module.IsReflexive R M] (b : Basis ι R M) :
    b.dualBasis.dualBasis = b.map (Module.evalEquiv R M) := by
  apply DFunLike.ext; intro i; refine b.dualBasis.ext fun j ↦ ?_; simp

end CommRingFinite

section CommRing

variable {R M E F ι : Type*} [CommRing R]
  [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [Fintype ι]

/-- For finite `ι`-indexed bases `b` and `b'` of an `R`-module `M`, the transition determinant
expressing `b'.dualBasis` in `b.dualBasis` equals the reverse primal transition determinant
`b'.det b`. -/
theorem dualBasis_det_dualBasis [DecidableEq ι] (b b' : Basis ι R M) :
    b.dualBasis.det b'.dualBasis = b'.det b := by
  rw [Basis.det_apply, dualBasis_toMatrix_dualBasis, Matrix.det_transpose, ← Basis.det_apply]

/-- The primal transition determinant `b.det b'` and the dual transition determinant
`b.dualBasis.det b'.dualBasis` are multiplicative inverses in `R`. -/
theorem det_mul_dualBasis_det [DecidableEq ι] (b b' : Basis ι R M) :
    b.det b' * b.dualBasis.det b'.dualBasis = 1 := by
  rw [dualBasis_det_dualBasis b b', Basis.det_mul_det, Basis.det_self]

private lemma dualProdDualEquivDual_prod_basis {m n : ℕ}
    (bE : Basis (Fin m) R E) (bF : Basis (Fin n) R F) :
    ((bE.dualBasis.prod bF.dualBasis).reindex finSumFinEquiv).map
        (Module.dualProdDualEquivDual R E F) =
      ((bE.prod bF).reindex finSumFinEquiv).dualBasis := by
  have h1 : (bE.dualBasis.prod bF.dualBasis).map (Module.dualProdDualEquivDual R E F) =
      (bE.prod bF).dualBasis := by
    apply DFunLike.ext; intro i; refine (bE.prod bF).ext fun j ↦ ?_
    rcases i with ik | jk <;> rcases j with il | jl <;>
      simp [Basis.prod_apply, Finsupp.single_apply, eq_comm]
  apply DFunLike.ext; intro k
  change ((bE.dualBasis.prod bF.dualBasis).map (Module.dualProdDualEquivDual R E F)).reindex
    finSumFinEquiv k = _
  rw [h1, ← dualBasis_reindex]

private lemma dualBasis_det_map_bilinear [DecidableEq ι] (B : M →ₗ[R] M →ₗ[R] R)
    (eB : M ≃ₗ[R] Dual R M) (heB : ∀ x y, eB x y = B x y) (b : Basis ι R M) :
    b.dualBasis.det (b.map eB) = (Matrix.of fun i j ↦ B (b i) (b j)).det := by
  have hmat : b.dualBasis.toMatrix (b.map eB) = (Matrix.of fun i j ↦ B (b i) (b j))ᵀ := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.dualBasis_repr, Basis.map_apply, heB,
      Matrix.transpose_apply, Matrix.of_apply]
  rw [Basis.det_apply, hmat, Matrix.det_transpose]

end CommRing

section LinearOrderedCommRing

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- Over a strictly linearly ordered commutative ring, two finite bases induce the same dual
orientation if and only if they induce the same primal orientation. -/
theorem dualBasis_orientation_eq_iff (b b' : Basis ι R M) :
    b.dualBasis.orientation = b'.dualBasis.orientation ↔ b.orientation = b'.orientation := by
  rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos]
  have hmul := det_mul_dualBasis_det b b'
  exact ⟨fun h ↦ pos_of_mul_pos_left (hmul.symm ▸ zero_lt_one) h.le,
    fun h ↦ pos_of_mul_pos_right (hmul.symm ▸ zero_lt_one) h.le⟩

/-- Over a strictly linearly ordered commutative ring, two finite bases induce opposite dual
orientations if and only if they induce opposite primal orientations. -/
theorem dualBasis_orientation_eq_neg_iff (b b' : Basis ι R M) :
    b.dualBasis.orientation = -b'.dualBasis.orientation ↔ b.orientation = -b'.orientation := by
  rw [← b'.dualBasis.orientation_ne_iff_eq_neg, ← b'.orientation_ne_iff_eq_neg,
    not_iff_not, dualBasis_orientation_eq_iff b b']

end LinearOrderedCommRing

end Module.Basis

/-! ### 2. Exactness of dualized short exact sequences and Gram invertibility -/

namespace LinearMap

section DualExact

variable {R A B C : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C}

/-- In a short exact sequence `0 → A →f B →g C → 0` whose quotient `C` is projective (in particular,
free), the dual map `f.dualMap : Dual R B →ₗ[R] Dual R A` is surjective. -/
theorem dualMap_surjective_of_projective [Module.Projective R C]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Surjective f.dualMap := by
  let s := (Module.projective_lifting_property g .id hg).choose
  have hs : g ∘ₗ s = LinearMap.id := (Module.projective_lifting_property g .id hg).choose_spec
  let sp := hfg.splitSurjectiveEquiv hf ⟨s, hs⟩
  let e : B ≃ₗ[R] A × C := sp.1
  have hfe : f = e.symm.toLinearMap ∘ₗ LinearMap.inl R A C := sp.2.1
  intro α
  refine ⟨(LinearMap.fst R A C ∘ₗ e.toLinearMap).dualMap α, ?_⟩
  ext a
  have ha : e (f a) = (a, 0) := by rw [hfe]; simp
  simp [ha]

end DualExact

section BilinearGram

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- If the left evaluation of an `R`-bilinear form `B : M →ₗ[R] M →ₗ[R] R` coincides with an
`R`-linear equivalence `eB : M ≃ₗ[R] Dual R M`, then the determinant of its Gram matrix in any
finite `ι`-indexed basis `b` of `M` is a unit in `R`. -/
theorem isUnit_gram_det_of_equiv (B : M →ₗ[R] M →ₗ[R] R)
    (eB : M ≃ₗ[R] Dual R M) (heB : ∀ x y, eB x y = B x y) (b : Basis ι R M) :
    IsUnit (Matrix.of fun i j ↦ B (b i) (b j)).det := by
  rw [← Module.Basis.dualBasis_det_map_bilinear B eB heB b]
  exact b.dualBasis.isUnit_det (b.map eB)

end BilinearGram

section IntBilinearWitnesses

/-- The standard Euclidean `ℤ`-bilinear pairing `(x, y) ↦ x.1 * y.1 + x.2 * y.2` on `ℤ × ℤ`. -/
def intEuclideanBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ x.1 * y.1 + x.2 * y.2)
    (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r a b ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r a b ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional formula for `PaperLib.LinearMap.intEuclideanBilin`. -/
theorem intEuclideanBilin_def :
    intEuclideanBilin =
      LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.1 + x.2 * y.2)
        (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r a b ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r a b ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) := by
  rfl

/-- Evaluating `PaperLib.LinearMap.intEuclideanBilin` computes `x.1 * y.1 + x.2 * y.2`. -/
@[simp, grind =]
theorem intEuclideanBilin_apply (x y : ℤ × ℤ) :
    intEuclideanBilin x y = x.1 * y.1 + x.2 * y.2 := by
  rfl

/-- The musical `ℤ`-linear equivalence `(ℤ × ℤ) ≃ₗ[ℤ] Dual ℤ (ℤ × ℤ)` of `intEuclideanBilin`. -/
def intEuclideanEquiv : (ℤ × ℤ) ≃ₗ[ℤ] Dual ℤ (ℤ × ℤ) where
  toFun := intEuclideanBilin
  map_add' := intEuclideanBilin.map_add
  map_smul' := intEuclideanBilin.map_smul
  invFun φ := (φ (1, 0), φ (0, 1))
  left_inv x := by ext <;> simp
  right_inv φ := by ext <;> simp

/-- Definitional formula for `PaperLib.LinearMap.intEuclideanEquiv` on `x`. -/
theorem intEuclideanEquiv_def (x : ℤ × ℤ) : intEuclideanEquiv x = intEuclideanBilin x := by
  rfl

/-- Evaluating `PaperLib.LinearMap.intEuclideanEquiv x` at `y` computes
`x.1 * y.1 + x.2 * y.2`. -/
@[simp, grind =]
theorem intEuclideanEquiv_apply (x y : ℤ × ℤ) :
    intEuclideanEquiv x y = x.1 * y.1 + x.2 * y.2 := by
  rfl

/-- Evaluating `(PaperLib.LinearMap.intEuclideanEquiv).symm` on `φ` yields
`(φ (1, 0), φ (0, 1))`. -/
@[simp, grind =]
theorem intEuclideanEquiv_symm_apply (φ : Dual ℤ (ℤ × ℤ)) :
    intEuclideanEquiv.symm φ = (φ (1, 0), φ (0, 1)) := by
  rfl

/-- The Lorentzian `ℤ`-bilinear pairing `(x, y) ↦ x.1 * y.1 - x.2 * y.2` on `ℤ × ℤ`. -/
def intLorentzBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y ↦ x.1 * y.1 - x.2 * y.2)
    (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r a b ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r a b ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional formula for `PaperLib.LinearMap.intLorentzBilin`. -/
theorem intLorentzBilin_def :
    intLorentzBilin =
      LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.1 - x.2 * y.2)
        (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r a b ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        (fun a b c ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
        (fun r a b ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) := by
  rfl

/-- Evaluating `PaperLib.LinearMap.intLorentzBilin` computes `x.1 * y.1 - x.2 * y.2`. -/
@[simp, grind =]
theorem intLorentzBilin_apply (x y : ℤ × ℤ) :
    intLorentzBilin x y = x.1 * y.1 - x.2 * y.2 := by
  rfl

/-- The musical `ℤ`-linear equivalence `(ℤ × ℤ) ≃ₗ[ℤ] Dual ℤ (ℤ × ℤ)` of `intLorentzBilin`. -/
def intLorentzEquiv : (ℤ × ℤ) ≃ₗ[ℤ] Dual ℤ (ℤ × ℤ) where
  toFun := intLorentzBilin
  map_add' := intLorentzBilin.map_add
  map_smul' := intLorentzBilin.map_smul
  invFun φ := (φ (1, 0), -φ (0, 1))
  left_inv x := by ext <;> simp
  right_inv φ := by ext <;> simp

/-- Definitional formula for `PaperLib.LinearMap.intLorentzEquiv` on `x`. -/
theorem intLorentzEquiv_def (x : ℤ × ℤ) : intLorentzEquiv x = intLorentzBilin x := by
  rfl

/-- Evaluating `PaperLib.LinearMap.intLorentzEquiv x` at `y` computes
`x.1 * y.1 - x.2 * y.2`. -/
@[simp, grind =]
theorem intLorentzEquiv_apply (x y : ℤ × ℤ) :
    intLorentzEquiv x y = x.1 * y.1 - x.2 * y.2 := by
  rfl

/-- Evaluating `(PaperLib.LinearMap.intLorentzEquiv).symm` on `φ` yields
`(φ (1, 0), -φ (0, 1))`. -/
@[simp, grind =]
theorem intLorentzEquiv_symm_apply (φ : Dual ℤ (ℤ × ℤ)) :
    intLorentzEquiv.symm φ = (φ (1, 0), -φ (0, 1)) := by
  rfl

end IntBilinearWitnesses

end LinearMap

/-! ### 3. Dual orientations, functoriality, biduality, products, and Koszul exactness -/

namespace Orientation

section DualOrientation

variable {R M N ι ι' : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Fintype ι] [Fintype ι']

private noncomputable def dualOfBasis [DecidableEq ι] (o : Orientation R M ι) (b : Basis ι R M) :
    Orientation R (Dual R M) ι :=
  Units.map (Int.castRingHom R).toMonoidHom (o.signBasis b) • b.dualBasis.orientation

private lemma dualOfBasis_eq [DecidableEq ι] (o : Orientation R M ι) (b b' : Basis ι R M) :
    dualOfBasis o b = dualOfBasis o b' := by
  dsimp only [dualOfBasis]
  rw [Orientation.intCast_units_smul_eq_ite (o.signBasis b),
    Orientation.intCast_units_smul_eq_ite (o.signBasis b')]
  have hneq : (-1 : ℤˣ) ≠ 1 := by decide
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases b'.orientation_eq_or_eq_neg b.orientation with hb | hb
  · have hsign : b.orientation.signBasis b' = 1 := by
      rw [hb, Orientation.signBasis_orientation]
    rw [Orientation.signBasis_orientation, hsign,
      (Module.Basis.dualBasis_orientation_eq_iff b b').mpr hb]
  · have hsign : b.orientation.signBasis b' = -1 := by
      rw [hb, Orientation.signBasis_neg, Orientation.signBasis_orientation]
    rw [Orientation.signBasis_orientation, hsign, ite_eq_left rfl, ite_eq_right hneq,
      (Module.Basis.dualBasis_orientation_eq_neg_iff b b').mpr hb]
  · have hsign : b.orientation.signBasis b' = 1 := by
      rw [hb, Orientation.signBasis_orientation]
    rw [Orientation.signBasis_neg, Orientation.signBasis_orientation,
      Orientation.signBasis_neg, hsign,
      (Module.Basis.dualBasis_orientation_eq_iff b b').mpr hb]
  · have hsign : b.orientation.signBasis b' = -1 := by
      rw [hb, Orientation.signBasis_neg, Orientation.signBasis_orientation]
    rw [Orientation.signBasis_neg, Orientation.signBasis_orientation,
      Orientation.signBasis_neg, hsign, neg_neg, ite_eq_right hneq, ite_eq_left rfl,
      (Module.Basis.dualBasis_orientation_eq_neg_iff b b').mpr hb, Module.Ray.neg_neg]

/-- The canonical dual orientation `Orientation.dual o hι` on `Module.Dual R M` induced by an
`ι`-indexed orientation `o` of a finite free `R`-module `M` with
`Fintype.card ι = Module.finrank R M`, retaining both orientation signs even when `ι` is empty. -/
noncomputable def dual [Module.Free R M] [Module.Finite R M]
    (o : Orientation R M ι) (hι : Fintype.card ι = Module.finrank R M) :
    Orientation R (Dual R M) ι :=
  let e : ι ≃ Fin (Module.finrank R M) := Fintype.equivFinOfCardEq hι
  let b : Basis (Fin (Module.finrank R M)) R M := Module.finBasis R M
  Orientation.reindex R (Dual R M) e.symm
    (Units.map (Int.castRingHom R).toMonoidHom
      ((Orientation.reindex R M e o).signBasis b) • b.dualBasis.orientation)

/-- Unfolded definition of `PaperLib.Orientation.dual` via `Module.finBasis` and reindexing. -/
theorem dual_def [Module.Free R M] [Module.Finite R M]
    (o : Orientation R M ι) (hι : Fintype.card ι = Module.finrank R M) :
    dual o hι =
      Orientation.reindex R (Dual R M) (Fintype.equivFinOfCardEq hι).symm
        (Units.map (Int.castRingHom R).toMonoidHom
          ((Orientation.reindex R M (Fintype.equivFinOfCardEq hι) o).signBasis
            (Module.finBasis R M)) •
          (Module.finBasis R M).dualBasis.orientation) := by
  rfl

/-- For *any* `ι`-indexed basis `b` of `M`, the dual orientation `Orientation.dual o hι` equals
`b.dualBasis.orientation` scaled by the relative basis sign `o.signBasis b`. -/
theorem dual_eq_smul_dualBasis_orientation [Module.Free R M] [Module.Finite R M]
    [DecidableEq ι] (o : Orientation R M ι) (hι : Fintype.card ι = Module.finrank R M)
    (b : Basis ι R M) :
    dual o hι =
      Units.map (Int.castRingHom R).toMonoidHom (o.signBasis b) • b.dualBasis.orientation := by
  let e : ι ≃ Fin (Module.finrank R M) := Fintype.equivFinOfCardEq hι
  let b₀ : Basis (Fin (Module.finrank R M)) R M := Module.finBasis R M
  rw [Orientation.dual_def, Orientation.reindex_units_smul,
    ← b₀.dualBasis.orientation_reindex e.symm, ← Module.Basis.dualBasis_reindex b₀ e.symm]
  have hs : (Orientation.reindex R M e o).signBasis b₀ = o.signBasis (b₀.reindex e.symm) := by
    have h1 := (Orientation.signBasis_reindex (Orientation.reindex R M e o) b₀ e.symm).symm
    rwa [← Orientation.reindex_trans, Equiv.self_trans_symm, Orientation.reindex_refl,
      Equiv.refl_apply] at h1
  rw [hs]
  exact dualOfBasis_eq o (b₀.reindex e.symm) b

/-- The dual orientation of a basis orientation `b.orientation` is the orientation of its dual basis
`b.dualBasis`. -/
@[simp, grind =]
theorem dual_basis_orientation [Module.Free R M] [Module.Finite R M] [DecidableEq ι]
    (b : Basis ι R M) (hι : Fintype.card ι = Module.finrank R M) :
    dual b.orientation hι = b.dualBasis.orientation := by
  rw [Orientation.dual_eq_smul_dualBasis_orientation b.orientation hι b,
    Orientation.signBasis_orientation, map_one, one_smul]

/-- Dualization commutes with orientation negation, including in rank zero. -/
@[simp, grind =]
theorem dual_neg [Module.Free R M] [Module.Finite R M]
    (o : Orientation R M ι) (hι : Fintype.card ι = Module.finrank R M) :
    dual (-o) hι = -dual o hι := by
  classical
  let b := (Module.finBasis R M).reindex (Fintype.equivFinOfCardEq hι).symm
  rw [Orientation.dual_eq_smul_dualBasis_orientation (-o) hι b,
    Orientation.dual_eq_smul_dualBasis_orientation o hι b, Orientation.signBasis_neg]
  rcases Int.units_eq_one_or (o.signBasis b) with hs | hs
  · have hneg : Units.map (Int.castRingHom R).toMonoidHom (-1 : ℤˣ) = -1 := by ext; simp
    rw [hs, hneg, map_one, one_smul, Module.Ray.neg_units_smul, one_smul]
  · have hneg : Units.map (Int.castRingHom R).toMonoidHom (-1 : ℤˣ) = -1 := by ext; simp
    rw [hs, neg_neg, map_one, one_smul, hneg, Module.Ray.neg_units_smul, one_smul,
      Module.Ray.neg_neg]

/-- Dualization commutes with scaling an orientation by a unit `u : Rˣ`. -/
@[simp, grind =]
theorem dual_units_smul [Module.Free R M] [Module.Finite R M]
    (u : Rˣ) (o : Orientation R M ι) (hι : Fintype.card ι = Module.finrank R M) :
    dual (u • o) hι = u • dual o hι :=
  Module.Ray.units_smul_of_map_neg (F := fun x : Orientation R M ι ↦ dual x hι)
    (fun x ↦ Orientation.dual_neg x hι) u o

/-- The relative basis sign of `Orientation.dual o hι` with respect to `b.dualBasis` equals
`o.signBasis b`. -/
@[simp, grind =]
theorem signBasis_dual [Module.Free R M] [Module.Finite R M] [DecidableEq ι]
    (o : Orientation R M ι) (hι : Fintype.card ι = Module.finrank R M) (b : Basis ι R M) :
    (dual o hι).signBasis b.dualBasis = o.signBasis b := by
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl <;> simp

/-- **Contravariant naturality of dual orientations**: transporting an orientation `o` along a
linear equivalence `e : M ≃ₗ[R] N` and dualizing coincides with transporting `Orientation.dual o`
along `e.dualMap.symm : Dual R M ≃ₗ[R] Dual R N`. -/
theorem dual_map [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (e : M ≃ₗ[R] N) (o : Orientation R M ι)
    (hM : Fintype.card ι = Module.finrank R M) (hN : Fintype.card ι = Module.finrank R N) :
    dual (Orientation.map ι e o) hN = Orientation.map ι e.dualMap.symm (dual o hM) := by
  classical
  let b := (Module.finBasis R M).reindex (Fintype.equivFinOfCardEq hM).symm
  have hb : dual (Orientation.map ι e b.orientation) hN =
      Orientation.map ι e.dualMap.symm (dual b.orientation hM) := by
    rw [← b.orientation_map e, Orientation.dual_basis_orientation,
      Orientation.dual_basis_orientation, Module.Basis.dualBasis_map, Basis.orientation_map]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · exact hb
  · rw [Orientation.map_neg, Orientation.dual_neg, Orientation.dual_neg, Orientation.map_neg, hb]

/-- Pulling back the dual orientation of `Orientation.map ι e o` along `e.dualMap` recovers
`Orientation.dual o hM`. -/
@[simp]
theorem map_dualMap_dual [Module.Free R M] [Module.Finite R M]
    [Module.Free R N] [Module.Finite R N]
    (e : M ≃ₗ[R] N) (o : Orientation R M ι)
    (hM : Fintype.card ι = Module.finrank R M) (hN : Fintype.card ι = Module.finrank R N) :
    Orientation.map ι e.dualMap (dual (Orientation.map ι e o) hN) = dual o hM := by
  rw [Orientation.dual_map e o hM hN, ← Orientation.map_trans, LinearEquiv.symm_trans_self,
    Orientation.map_refl, Equiv.refl_apply]

/-- Reindexing an orientation along `σ : ι ≃ ι'` commutes with taking the dual orientation. -/
theorem reindex_dual [Module.Free R M] [Module.Finite R M]
    (σ : ι ≃ ι') (o : Orientation R M ι)
    (hι : Fintype.card ι = Module.finrank R M) (hι' : Fintype.card ι' = Module.finrank R M) :
    dual (Orientation.reindex R M σ o) hι' = Orientation.reindex R (Dual R M) σ (dual o hι) := by
  classical
  let b := (Module.finBasis R M).reindex (Fintype.equivFinOfCardEq hι).symm
  have hb : dual (Orientation.reindex R M σ b.orientation) hι' =
      Orientation.reindex R (Dual R M) σ (dual b.orientation hι) := by
    rw [← b.orientation_reindex σ, Orientation.dual_basis_orientation,
      Orientation.dual_basis_orientation, Module.Basis.dualBasis_reindex, Basis.orientation_reindex]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · exact hb
  · rw [Orientation.reindex_neg, Orientation.dual_neg, Orientation.dual_neg,
      Orientation.reindex_neg, hb]

/-- **Bidual reflexivity of orientations**: on a finite free `R`-module `M`, transporting an
orientation `o` along the canonical evaluation isomorphism `Module.evalEquiv R M` into the double
dual `Dual R (Dual R M)` yields the double-dual orientation `dual (dual o hM) hM'`. -/
theorem map_evalEquiv [Module.Free R M] [Module.Finite R M]
    (o : Orientation R M ι) (hM : Fintype.card ι = Module.finrank R M)
    (hM' : Fintype.card ι = Module.finrank R (Dual R M)) :
    Orientation.map ι (Module.evalEquiv R M) o = dual (dual o hM) hM' := by
  classical
  let b := (Module.finBasis R M).reindex (Fintype.equivFinOfCardEq hM).symm
  have hb : Orientation.map ι (Module.evalEquiv R M) b.orientation =
      dual (dual b.orientation hM) hM' := by
    rw [← b.orientation_map, Orientation.dual_basis_orientation,
      Orientation.dual_basis_orientation, Module.Basis.dualBasis_dualBasis]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · exact hb
  · rw [Orientation.map_neg, Orientation.dual_neg, Orientation.dual_neg, hb]

private lemma dualEquiv_left_inv [Module.Free R M] [Module.Finite R M]
    (hι : Fintype.card ι = Module.finrank R M) :
    Function.LeftInverse
      (fun o' : Orientation R (Dual R M) ι ↦ Orientation.map ι (Module.evalEquiv R M).symm
        (dual o' (hι.trans (TauCeti.Module.dual_finrank_eq R M).symm)))
      (fun o : Orientation R M ι ↦ dual o hι) := fun o ↦ by
  dsimp only
  rw [← Orientation.map_evalEquiv o hι, ← Orientation.map_trans, LinearEquiv.self_trans_symm,
    Orientation.map_refl, Equiv.refl_apply]

private lemma dualEquiv_right_inv [Module.Free R M] [Module.Finite R M]
    (hι : Fintype.card ι = Module.finrank R M) :
    Function.RightInverse
      (fun o' : Orientation R (Dual R M) ι ↦ Orientation.map ι (Module.evalEquiv R M).symm
        (dual o' (hι.trans (TauCeti.Module.dual_finrank_eq R M).symm)))
      (fun o : Orientation R M ι ↦ dual o hι) := fun o' ↦ by
  dsimp only
  have hM' : Fintype.card ι = Module.finrank R (Dual R M) :=
    hι.trans (TauCeti.Module.dual_finrank_eq R M).symm
  have hM'' : Fintype.card ι = Module.finrank R (Dual R (Dual R M)) :=
    hM'.trans (TauCeti.Module.dual_finrank_eq R (Dual R M)).symm
  rw [Orientation.dual_map (Module.evalEquiv R M).symm _ hM'' hι,
    ← Orientation.map_evalEquiv o' hM' hM'', ← Orientation.map_trans]
  have hid : (Module.evalEquiv R (Dual R M)).trans (Module.evalEquiv R M).symm.dualMap.symm =
      LinearEquiv.refl R (Dual R M) := by ext φ x; simp
  rw [hid, Orientation.map_refl, Equiv.refl_apply]

/-- The canonical bijection `o ↦ Orientation.dual o hι` between `ι`-indexed orientations of a
finite free `R`-module `M` and `ι`-indexed orientations of its linear dual `Module.Dual R M`. -/
noncomputable def dualEquiv [Module.Free R M] [Module.Finite R M]
    (hι : Fintype.card ι = Module.finrank R M) :
    Orientation R M ι ≃ Orientation R (Dual R M) ι where
  toFun o := dual o hι
  invFun o' := Orientation.map ι (Module.evalEquiv R M).symm
    (dual o' (hι.trans (TauCeti.Module.dual_finrank_eq R M).symm))
  left_inv := dualEquiv_left_inv hι
  right_inv := dualEquiv_right_inv hι

/-- Applying `PaperLib.Orientation.dualEquiv` evaluates `PaperLib.Orientation.dual`. -/
@[simp, grind =]
theorem dualEquiv_apply [Module.Free R M] [Module.Finite R M]
    (hι : Fintype.card ι = Module.finrank R M) (o : Orientation R M ι) :
    dualEquiv hι o = dual o hι := by
  rfl

/-- Applying `(PaperLib.Orientation.dualEquiv hι).symm` dualizes on `Dual R M` and pulls back
along `(Module.evalEquiv R M).symm`. -/
@[simp, grind =]
theorem dualEquiv_symm_apply [Module.Free R M] [Module.Finite R M]
    (hι : Fintype.card ι = Module.finrank R M) (o' : Orientation R (Dual R M) ι) :
    (dualEquiv hι).symm o' =
      Orientation.map ι (Module.evalEquiv R M).symm
        (dual o' (hι.trans (TauCeti.Module.dual_finrank_eq R M).symm)) := by
  rfl

end DualOrientation

section DualProdAndExact

variable {R E F A B C : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- **Product compatibility of dual orientations**: transporting the ordered product orientation
`(dual oE hE).prod (dual oF hF)` along the canonical coprod equivalence
`Module.dualProdDualEquivDual R E F : (Dual R E × Dual R F) ≃ₗ[R] Dual R (E × F)` yields the dual
orientation `dual (oE.prod oF hm hn) hEF`. -/
theorem dual_prod [Module.Free R E] [Module.Finite R E] [Module.Free R F] [Module.Finite R F]
    {m n : ℕ} (oE : Orientation R E (Fin m)) (oF : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n)
    (hE : Fintype.card (Fin m) = Module.finrank R E)
    (hF : Fintype.card (Fin n) = Module.finrank R F)
    (hEF : Fintype.card (Fin (m + n)) = Module.finrank R (E × F))
    (hE' : Module.finrank R (Dual R E) = m) (hF' : Module.finrank R (Dual R F) = n) :
    Orientation.map (Fin (m + n)) (Module.dualProdDualEquivDual R E F)
        ((dual oE hE).prod (dual oF hF) hE' hF') =
      dual (oE.prod oF hm hn) hEF := by
  let bE := Module.finBasisOfFinrankEq R E hm
  let bF := Module.finBasisOfFinrankEq R F hn
  rcases bE.orientation_eq_or_eq_neg oE with rfl | rfl <;>
    rcases bF.orientation_eq_or_eq_neg oF with rfl | rfl <;>
    simp [Orientation.prod_basis_orientation, ← Basis.orientation_map,
      Module.Basis.dualProdDualEquivDual_prod_basis]

/-- **Koszul sign law for dualized short exact sequences**: for a short exact sequence
`0 → A →f B →g C → 0` of finite free `R`-modules with `finrank R A = m` and `finrank R C = n`,
the dual orientation of `Orientation.ofExact hf hfg hg oA oC hm hn` differs from the reindexed
subspace-first orientation of the dual short exact sequence `0 → C^* →g^* B^* →f^* A^* → 0` by the
Koszul block-swap sign `(-1) ^ (m * n)`. -/
theorem dual_ofExact {f : A →ₗ[R] B} {g : B →ₗ[R] C} {m n : ℕ}
    [Module.Free R A] [Module.Finite R A] [Module.Free R B] [Module.Finite R B]
    [Module.Free R C] [Module.Finite R C]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hg_dual : Function.Injective g.dualMap) (hgf_dual : Function.Exact g.dualMap f.dualMap)
    (hf_dual : Function.Surjective f.dualMap)
    (oA : Orientation R A (Fin m)) (oC : Orientation R C (Fin n))
    (hm : Module.finrank R A = m) (hn : Module.finrank R C = n)
    (hA : Fintype.card (Fin m) = Module.finrank R A)
    (hC : Fintype.card (Fin n) = Module.finrank R C)
    (hB : Fintype.card (Fin (m + n)) = Module.finrank R B)
    (hC' : Module.finrank R (Dual R C) = n) (hA' : Module.finrank R (Dual R A) = m) :
    dual (Orientation.ofExact hf hfg hg oA oC hm hn) hB =
      (-1 : Rˣ) ^ (m * n) •
        Orientation.reindex R (Dual R B) (finCongr (add_comm n m))
          (Orientation.ofExact hg_dual hgf_dual hf_dual
            (dual oC hC) (dual oA hA) hC' hA') := by
  -- Step 1: Split `0 → A → B → C → 0` via a projective section `s` and express `ofExact` as a
  -- product orientation transported along `e.symm : A × C ≃ₗ[R] B`.
  let s := (Module.projective_lifting_property g .id hg).choose
  have hs : g ∘ₗ s = LinearMap.id := (Module.projective_lifting_property g .id hg).choose_spec
  let sp := hfg.splitSurjectiveEquiv hf ⟨s, hs⟩
  let e : B ≃ₗ[R] A × C := sp.1
  have hfe : ∀ x, e.symm (x, 0) = f x := fun x ↦ (LinearMap.congr_fun sp.2.1 x).symm
  have hge : ∀ y, g y = (e y).2 := fun y ↦ LinearMap.congr_fun sp.2.2 y
  have h1 : Orientation.ofExact hf hfg hg oA oC hm hn =
      Orientation.map (Fin (m + n)) e.symm (oA.prod oC hm hn) := by
    rw [← Orientation.ofExact_inl_snd oA oC hm hn,
      Orientation.map_ofExact (LinearMap.inl_injective (R := R) (M := A) (M₂ := C))
        Function.Exact.inl_snd LinearMap.snd_surjective hf hfg hg
        (LinearEquiv.refl R A) e.symm (LinearEquiv.refl R C)
        (fun x ↦ hfe x) (fun z ↦ by simp [hge])]
    simp
  -- Step 2: Construct the dual splitting `ψ : (Dual R C × Dual R A) ≃ₗ[R] Dual R B` and express
  -- the dual short-exact orientation in terms of the swapped dual product.
  let ψ : (Dual R C × Dual R A) ≃ₗ[R] Dual R B :=
    (LinearEquiv.prodComm R (Dual R C) (Dual R A)).trans
      ((Module.dualProdDualEquivDual R A C).trans e.dualMap)
  have hψ1 : ∀ γ : Dual R C, ψ (γ, 0) = g.dualMap γ := fun γ ↦ by ext b; simp [ψ, hge]
  have hψ2 : ∀ z : Dual R C × Dual R A, z.2 = f.dualMap (ψ z) := fun z ↦ by
    ext a
    have hef : e (f a) = (a, 0) := e.symm.injective (by rw [e.symm_apply_apply, hfe])
    simp [ψ, hef]
  have h2 : Orientation.ofExact hg_dual hgf_dual hf_dual (dual oC hC) (dual oA hA) hC' hA' =
      Orientation.map (Fin (n + m)) ψ ((dual oC hC).prod (dual oA hA) hC' hA') := by
    rw [← Orientation.ofExact_inl_snd (dual oC hC) (dual oA hA) hC' hA',
      Orientation.map_ofExact
        (LinearMap.inl_injective (R := R) (M := Dual R C) (M₂ := Dual R A))
        Function.Exact.inl_snd LinearMap.snd_surjective hg_dual hgf_dual hf_dual
        (LinearEquiv.refl R (Dual R C)) ψ (LinearEquiv.refl R (Dual R A)) hψ1 hψ2]
    simp
  -- Step 3: Compare both sides using `dual_map`, `dual_prod`, and the `(-1) ^ (m * n)` block-swap
  -- sign from `map_prodComm_prod`.
  have hAC : Fintype.card (Fin (m + n)) = Module.finrank R (A × C) := by
    simp [Module.finrank_prod, hm, hn]
  rw [h1, Orientation.dual_map e.symm (oA.prod oC hm hn) hAC hB,
    LinearEquiv.dualMap_symm, LinearEquiv.symm_symm,
    ← Orientation.dual_prod oA oC hm hn hA hC hAC hA' hC', h2, ← Orientation.map_reindex]
  have hswap := Orientation.map_prodComm_prod (dual oA hA) (dual oC hC) hA' hC'
  have hswap' : Orientation.reindex R (Dual R C × Dual R A) (finCongr (add_comm n m))
      ((dual oC hC).prod (dual oA hA) hC' hA') =
      (-1 : Rˣ) ^ (m * n) •
        Orientation.map (Fin (m + n)) (LinearEquiv.prodComm R (Dual R A) (Dual R C))
          ((dual oA hA).prod (dual oC hC) hA' hC') := by
    rw [hswap, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  rw [hswap', Orientation.map_units_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_smul]
  rw [← Orientation.map_trans, ← Orientation.map_trans]
  have hcomp : (Module.dualProdDualEquivDual R A C).trans e.dualMap =
      (LinearEquiv.prodComm R (Dual R A) (Dual R C)).trans ψ := by ext ⟨α, γ⟩ b; simp [ψ]
  rw [hcomp]

/-- When `m * n` is even, dualizing `Orientation.ofExact` agrees without sign reversal with the
reindexed subspace-first orientation of the dual short exact sequence. -/
theorem dual_ofExact_of_even {f : A →ₗ[R] B} {g : B →ₗ[R] C} {m n : ℕ}
    [Module.Free R A] [Module.Finite R A] [Module.Free R B] [Module.Finite R B]
    [Module.Free R C] [Module.Finite R C]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hg_dual : Function.Injective g.dualMap) (hgf_dual : Function.Exact g.dualMap f.dualMap)
    (hf_dual : Function.Surjective f.dualMap)
    (oA : Orientation R A (Fin m)) (oC : Orientation R C (Fin n))
    (hm : Module.finrank R A = m) (hn : Module.finrank R C = n)
    (hA : Fintype.card (Fin m) = Module.finrank R A)
    (hC : Fintype.card (Fin n) = Module.finrank R C)
    (hB : Fintype.card (Fin (m + n)) = Module.finrank R B)
    (hC' : Module.finrank R (Dual R C) = n) (hA' : Module.finrank R (Dual R A) = m)
    (heven : Even (m * n)) :
    dual (Orientation.ofExact hf hfg hg oA oC hm hn) hB =
      Orientation.reindex R (Dual R B) (finCongr (add_comm n m))
        (Orientation.ofExact hg_dual hgf_dual hf_dual (dual oC hC) (dual oA hA) hC' hA') := by
  rw [Orientation.dual_ofExact hf hfg hg hg_dual hgf_dual hf_dual oA oC hm hn hA hC hB hC' hA',
    heven.neg_one_pow, one_smul]

end DualProdAndExact

/-! ### 4. Bilinear discriminant criterion and concrete `ℤ`-witnesses -/

section BilinearDiscriminant

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma ray_neg_inj {x y : Orientation R M ι} : -x = -y ↔ x = y :=
  ⟨fun h ↦ by simpa [Module.Ray.neg_neg] using congrArg Neg.neg h, congrArg Neg.neg⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma ray_eq_neg_iff {x y : Orientation R M ι} : x = -y ↔ y = -x :=
  ⟨fun h ↦ by simpa [Module.Ray.neg_neg] using congrArg Neg.neg h.symm,
    fun h ↦ by simpa [Module.Ray.neg_neg] using congrArg Neg.neg h.symm⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma ray_neg_eq_iff {x y : Orientation R M ι} : -x = y ↔ x = -y :=
  ⟨fun h ↦ by simpa [Module.Ray.neg_neg] using congrArg Neg.neg h,
    fun h ↦ by simpa [Module.Ray.neg_neg] using congrArg Neg.neg h⟩

/-- **Bilinear discriminant criterion (positive sign)**: if `eB : M ≃ₗ[R] Dual R M` is the left
musical isomorphism of `B : M →ₗ[R] M →ₗ[R] R`, then for any finite `ι`-indexed basis `b` of `M`
and *every* orientation `o : Orientation R M ι`, `eB` transports `o` to `Orientation.dual o hι`
if and only if the Gram determinant `(Matrix.of fun i j ↦ B (b i) (b j)).det` is strictly positive
in `R`. -/
theorem map_eq_dual_iff_gram_det_pos [Module.Free R M] [Module.Finite R M]
    (B : M →ₗ[R] M →ₗ[R] R) (eB : M ≃ₗ[R] Dual R M) (heB : ∀ x y, eB x y = B x y)
    (b : Basis ι R M) (o : Orientation R M ι) (hι : Fintype.card ι = Module.finrank R M) :
    Orientation.map ι eB o = dual o hι ↔ 0 < (Matrix.of fun i j ↦ B (b i) (b j)).det := by
  have hbase : Orientation.map ι eB b.orientation = dual b.orientation hι ↔
      0 < (Matrix.of fun i j ↦ B (b i) (b j)).det := by
    rw [← b.orientation_map eB, Orientation.dual_basis_orientation, eq_comm,
      b.dualBasis.orientation_eq_iff_det_pos, Module.Basis.dualBasis_det_map_bilinear B eB heB b]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · exact hbase
  · rwa [Orientation.map_neg, Orientation.dual_neg, ray_neg_inj]

/-- **Bilinear discriminant criterion (negative sign)**: if `eB : M ≃ₗ[R] Dual R M` is the left
musical isomorphism of `B : M →ₗ[R] M →ₗ[R] R`, then for any finite `ι`-indexed basis `b` of `M`
and *every* orientation `o : Orientation R M ι`, `eB` transports `o` to `-Orientation.dual o hι`
if and only if the Gram determinant `(Matrix.of fun i j ↦ B (b i) (b j)).det` is strictly negative
in `R`. -/
theorem map_eq_neg_dual_iff_gram_det_neg [Module.Free R M] [Module.Finite R M]
    (B : M →ₗ[R] M →ₗ[R] R) (eB : M ≃ₗ[R] Dual R M) (heB : ∀ x y, eB x y = B x y)
    (b : Basis ι R M) (o : Orientation R M ι) (hι : Fintype.card ι = Module.finrank R M) :
    Orientation.map ι eB o = -dual o hι ↔ (Matrix.of fun i j ↦ B (b i) (b j)).det < 0 := by
  have hbase : Orientation.map ι eB b.orientation = -dual b.orientation hι ↔
      (Matrix.of fun i j ↦ B (b i) (b j)).det < 0 := by
    rw [← b.orientation_map eB, Orientation.dual_basis_orientation, ray_eq_neg_iff,
      b.dualBasis.orientation_eq_neg_iff_det_neg,
      Module.Basis.dualBasis_det_map_bilinear B eB heB b]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · exact hbase
  · rwa [Orientation.map_neg, Orientation.dual_neg, Module.Ray.neg_neg, ray_neg_eq_iff]

end BilinearDiscriminant

section Witnesses

/-- Concrete `ℤ`-witness at `m = 1, n = 1` for the Koszul sign law on the split short exact
sequence `0 → ℤ → ℤ × ℤ → ℤ → 0`: dualizing the subspace-first orientation reverses the
dual-sequence orientation (`(-1) ^ (1 * 1) = -1`). -/
theorem dual_ofExact_inl_snd_int_eq_neg (o₁ o₂ : Orientation ℤ ℤ (Fin 1))
    (h1 : Fintype.card (Fin 1) = Module.finrank ℤ ℤ)
    (h2 : Fintype.card (Fin (1 + 1)) = Module.finrank ℤ (ℤ × ℤ))
    (h1' : Module.finrank ℤ (Dual ℤ ℤ) = 1) :
    dual (Orientation.ofExact (LinearMap.inl_injective (R := ℤ) (M := ℤ) (M₂ := ℤ))
      Function.Exact.inl_snd LinearMap.snd_surjective o₁ o₂
      (Module.finrank_self ℤ) (Module.finrank_self ℤ)) h2 =
    -Orientation.ofExact
      (LinearMap.dualMap_injective_of_surjective
        (LinearMap.snd_surjective (R := ℤ) (M := ℤ) (M₂ := ℤ)))
      (LinearMap.exact_lcomp_of_exact_of_surjective ℤ Function.Exact.inl_snd
        LinearMap.snd_surjective)
      (LinearMap.dualMap_surjective_of_projective LinearMap.inl_injective
        Function.Exact.inl_snd LinearMap.snd_surjective)
      (dual o₂ h1) (dual o₁ h1) h1' h1' := by
  rw [Orientation.dual_ofExact
    (LinearMap.inl_injective (R := ℤ) (M := ℤ) (M₂ := ℤ))
    Function.Exact.inl_snd LinearMap.snd_surjective
    (LinearMap.dualMap_injective_of_surjective LinearMap.snd_surjective)
    (LinearMap.exact_lcomp_of_exact_of_surjective ℤ Function.Exact.inl_snd LinearMap.snd_surjective)
    (LinearMap.dualMap_surjective_of_projective LinearMap.inl_injective
      Function.Exact.inl_snd LinearMap.snd_surjective)
    o₁ o₂ (Module.finrank_self ℤ) (Module.finrank_self ℤ) h1 h1 h2 h1' h1']
  simp only [mul_one, pow_one, Module.Ray.neg_units_smul, one_smul, finCongr_refl,
    Orientation.reindex_refl, Equiv.refl_apply]
  rfl

/-- Non-vacuity witness on nontrivial `ℤ`-modules (`ℤ` and `ℤ × ℤ`) showing that the Koszul sign
`(-1) ^ (m * n)` in `PaperLib.Orientation.dual_ofExact` genuinely reverses orientation at
`m = 1, n = 1`. -/
theorem exists_dual_ofExact_eq_neg :
    Nontrivial ℤ ∧
    ∃ (o₁ o₂ : Orientation ℤ ℤ (Fin 1))
      (h1 : Fintype.card (Fin 1) = Module.finrank ℤ ℤ)
      (h2 : Fintype.card (Fin (1 + 1)) = Module.finrank ℤ (ℤ × ℤ))
      (h1' : Module.finrank ℤ (Dual ℤ ℤ) = 1),
      dual (Orientation.ofExact (LinearMap.inl_injective (R := ℤ) (M := ℤ) (M₂ := ℤ))
        Function.Exact.inl_snd LinearMap.snd_surjective o₁ o₂
        (Module.finrank_self ℤ) (Module.finrank_self ℤ)) h2 =
      -Orientation.ofExact
        (LinearMap.dualMap_injective_of_surjective
          (LinearMap.snd_surjective (R := ℤ) (M := ℤ) (M₂ := ℤ)))
        (LinearMap.exact_lcomp_of_exact_of_surjective ℤ Function.Exact.inl_snd
          LinearMap.snd_surjective)
        (LinearMap.dualMap_surjective_of_projective LinearMap.inl_injective
          Function.Exact.inl_snd LinearMap.snd_surjective)
        (dual o₂ h1) (dual o₁ h1) h1' h1' ∧
      dual (Orientation.ofExact (LinearMap.inl_injective (R := ℤ) (M := ℤ) (M₂ := ℤ))
        Function.Exact.inl_snd LinearMap.snd_surjective o₁ o₂
        (Module.finrank_self ℤ) (Module.finrank_self ℤ)) h2 ≠
      Orientation.ofExact
        (LinearMap.dualMap_injective_of_surjective
          (LinearMap.snd_surjective (R := ℤ) (M := ℤ) (M₂ := ℤ)))
        (LinearMap.exact_lcomp_of_exact_of_surjective ℤ Function.Exact.inl_snd
          LinearMap.snd_surjective)
        (LinearMap.dualMap_surjective_of_projective LinearMap.inl_injective
          Function.Exact.inl_snd LinearMap.snd_surjective)
        (dual o₂ h1) (dual o₁ h1) h1' h1' := by
  let o := (Basis.singleton (Fin 1) ℤ).orientation
  have h1 : Fintype.card (Fin 1) = Module.finrank ℤ ℤ := by simp
  have h2 : Fintype.card (Fin (1 + 1)) = Module.finrank ℤ (ℤ × ℤ) := by simp [Module.finrank_prod]
  have h1' : Module.finrank ℤ (Dual ℤ ℤ) = 1 := by simp [TauCeti.Module.dual_finrank_eq]
  have hrev := dual_ofExact_inl_snd_int_eq_neg o o h1 h2 h1'
  exact ⟨inferInstance, o, o, h1, h2, h1', hrev, hrev ▸ (Module.Ray.ne_neg_self _).symm⟩

/-- On `ℤ × ℤ` (which is `[Nontrivial]`), the Euclidean musical isomorphism
`PaperLib.LinearMap.intEuclideanEquiv` (Gram determinant `+1 > 0`) carries every `Fin 2`-orientation
`o` to `Orientation.dual o h2`. -/
theorem map_intEuclideanEquiv_eq_dual (o : Orientation ℤ (ℤ × ℤ) (Fin 2))
    (h2 : Fintype.card (Fin 2) = Module.finrank ℤ (ℤ × ℤ)) :
    Orientation.map (Fin 2) LinearMap.intEuclideanEquiv o = dual o h2 := by
  rw [Orientation.map_eq_dual_iff_gram_det_pos LinearMap.intEuclideanBilin
    LinearMap.intEuclideanEquiv (fun _ _ ↦ LinearMap.intEuclideanEquiv_apply _ _)
    (Basis.finTwoProd ℤ) o h2, Matrix.det_fin_two]
  simp

/-- On `ℤ × ℤ` (which is `[Nontrivial]`), the Lorentzian musical isomorphism
`PaperLib.LinearMap.intLorentzEquiv` (Gram determinant `-1 < 0`) carries every `Fin 2`-orientation
`o` to `-Orientation.dual o h2`. -/
theorem map_intLorentzEquiv_eq_neg_dual (o : Orientation ℤ (ℤ × ℤ) (Fin 2))
    (h2 : Fintype.card (Fin 2) = Module.finrank ℤ (ℤ × ℤ)) :
    Orientation.map (Fin 2) LinearMap.intLorentzEquiv o = -dual o h2 := by
  rw [Orientation.map_eq_neg_dual_iff_gram_det_neg LinearMap.intLorentzBilin
    LinearMap.intLorentzEquiv (fun _ _ ↦ LinearMap.intLorentzEquiv_apply _ _)
    (Basis.finTwoProd ℤ) o h2, Matrix.det_fin_two]
  simp

/-- On `ℤ × ℤ`, the Lorentzian musical isomorphism `PaperLib.LinearMap.intLorentzEquiv` never
carries a `Fin 2`-orientation `o` to `Orientation.dual o h2`. -/
theorem map_intLorentzEquiv_ne_dual (o : Orientation ℤ (ℤ × ℤ) (Fin 2))
    (h2 : Fintype.card (Fin 2) = Module.finrank ℤ (ℤ × ℤ)) :
    Orientation.map (Fin 2) LinearMap.intLorentzEquiv o ≠ dual o h2 := by
  rw [map_intLorentzEquiv_eq_neg_dual o h2]
  exact (Module.Ray.ne_neg_self (dual o h2)).symm

/-- Non-vacuity witness on the nontrivial rank-2 free `ℤ`-module `ℤ × ℤ` exhibiting a unimodular
bilinear pairing whose musical isomorphism preserves `Orientation.dual o h2`. -/
theorem exists_map_eq_dual_int :
    Nontrivial (ℤ × ℤ) ∧
    ∃ (B : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ) (eB : (ℤ × ℤ) ≃ₗ[ℤ] Dual ℤ (ℤ × ℤ))
      (o : Orientation ℤ (ℤ × ℤ) (Fin 2))
      (h2 : Fintype.card (Fin 2) = Module.finrank ℤ (ℤ × ℤ)),
      (∀ x y, eB x y = B x y) ∧
      0 < (Matrix.of fun i j ↦ B (Basis.finTwoProd ℤ i) (Basis.finTwoProd ℤ j)).det ∧
      Orientation.map (Fin 2) eB o = dual o h2 :=
  ⟨inferInstance, LinearMap.intEuclideanBilin, LinearMap.intEuclideanEquiv,
    (Basis.finTwoProd ℤ).orientation, by simp [Module.finrank_prod],
    fun _ _ ↦ LinearMap.intEuclideanEquiv_apply _ _,
    by rw [Matrix.det_fin_two]; simp,
    map_intEuclideanEquiv_eq_dual _ (by simp [Module.finrank_prod])⟩

/-- Non-vacuity witness on the nontrivial rank-2 free `ℤ`-module `ℤ × ℤ` exhibiting a unimodular
bilinear pairing whose musical isomorphism reverses `Orientation.dual o h2`
(`map eB o = -dual o h2 ≠ dual o h2`). -/
theorem exists_map_eq_neg_dual_int :
    Nontrivial (ℤ × ℤ) ∧
    ∃ (B : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ) (eB : (ℤ × ℤ) ≃ₗ[ℤ] Dual ℤ (ℤ × ℤ))
      (o : Orientation ℤ (ℤ × ℤ) (Fin 2))
      (h2 : Fintype.card (Fin 2) = Module.finrank ℤ (ℤ × ℤ)),
      (∀ x y, eB x y = B x y) ∧
      (Matrix.of fun i j ↦ B (Basis.finTwoProd ℤ i) (Basis.finTwoProd ℤ j)).det < 0 ∧
      Orientation.map (Fin 2) eB o = -dual o h2 ∧
      Orientation.map (Fin 2) eB o ≠ dual o h2 :=
  ⟨inferInstance, LinearMap.intLorentzBilin, LinearMap.intLorentzEquiv,
    (Basis.finTwoProd ℤ).orientation, by simp [Module.finrank_prod],
    fun _ _ ↦ LinearMap.intLorentzEquiv_apply _ _,
    by rw [Matrix.det_fin_two]; simp,
    map_intLorentzEquiv_eq_neg_dual _ (by simp [Module.finrank_prod]),
    map_intLorentzEquiv_ne_dual _ (by simp [Module.finrank_prod])⟩

end Witnesses

end Orientation

end PaperLib
