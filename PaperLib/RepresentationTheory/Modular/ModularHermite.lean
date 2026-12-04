module

public import PaperLib.RepresentationTheory.Modular.UpperUnipotent
public import Mathlib.Algebra.MonoidAlgebra.Degree
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Order.PiLex
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Data.Sym.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.Rep.Dual
public import TauCeti.RepresentationTheory.SymmetricPower

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.SymmetricPower.Lift
import TauCeti.RepresentationTheory.Intertwining

/-!
# Bihomogeneous Symmetric Polynomials and Characteristic-Free Modular Hermite Reciprocity

Bihomogeneous symmetric polynomials in `n` pairs of variables `(X_{r, 0}, X_{r, 1})`, their
equivariant identification with duals of symmetric powers of dual symmetric powers
`((S^a(R^2)^*)^{\otimes_s n})^*`, and the characteristic-free modular Hermite reciprocity
isomorphism `S^d(S^i(R^2)^*) ≅ (S^i(S^d(R^2)^*))^*` for any 2-dimensional determinant-one
representation `ρ` over an arbitrary commutative ring `R`.

## Main declarations

- `Representation.PairVar`, `Representation.pairX`, `Representation.mvPolyPairAction`,
  `Representation.pairDet`: `n` pairs of polynomial indeterminates, the diagonal `End(R^2)`
  action, and `2 × 2` determinantal invariants.
- `Representation.HasPairDeg`, `Representation.pairPerm`, `Representation.bihomogSymmSubmodule`,
  `Representation.bihomogSymmRep`: multidegree-homogeneous symmetric polynomial submodules and
  their `G`-representations.
- `Representation.monomOfTuple`, `Representation.prod_monic`, `Representation.prod_leading_of_unit`,
  `Representation.bijective_of_basis_bihomogSymm`: lexicographic leading-term criterion for
  recognizing `R`-bases of `bihomogSymmSubmodule R n a`.
- `Representation.symToPolyPair`, `Representation.dualSymDualToBihomogEquiv`: equivariant
  polynomial realization `((ρ.symmetricPower a).dual.symmetricPower n).dual ≃ bihomogSymmRep ρ n a`.
- `Representation.hermiteReciprocityEquiv`, `Representation.hermiteReciprocityDualEquiv`,
  `Rep.hermiteReciprocityIso`: characteristic-free modular Hermite reciprocity for arbitrary
  2-dimensional special linear representations.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace Representation

/-! ### 1. Bihomogeneous Symmetric Polynomials and Lexicographic Leading Terms -/

section BihomogeneousPolynomials

private theorem invFun_toLex {α : Type*} [Nonempty α] (x : Lex α) :
    Function.invFun (toLex : α → Lex α) x = ofLex x :=
  Function.leftInverse_invFun (_root_.Equiv.injective (toLex : α ≃ Lex α)) (ofLex x)

/-- Product of `MvPolynomial.monomial` factors equals a single monomial with summed exponent and
multiplied coefficients. -/
theorem mvPoly_prod_monomial {R σ ι : Type*} [CommRing R] (s : Finset ι)
    (d : ι → σ →₀ ℕ) (c : ι → R) :
    (∏ i ∈ s, MvPolynomial.monomial (d i) (c i)) =
      MvPolynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.prod_insert has, ih,
      MvPolynomial.monomial_mul_monomial]

/-- Lexicographically ordered variable index set `Fin n × Fin 2` for `n` pairs of binary
indeterminates `(X_{r, 0}, X_{r, 1})`. -/
abbrev PairVar (n : ℕ) : Type := Lex (Fin n × Fin 2)

/-- The polynomial indeterminate `X_{r, j}` in `MvPolynomial (PairVar n) R`. -/
@[expose] noncomputable def pairX {R : Type*} [CommRing R] (n : ℕ) (r : Fin n) (j : Fin 2) :
    MvPolynomial (PairVar n) R :=
  MvPolynomial.X (toLex (r, j))

/-- Definitional expansion of `pairX`. -/
theorem pairX_def {R : Type*} [CommRing R] (n : ℕ) (r : Fin n) (j : Fin 2) :
    pairX (R := R) n r j = MvPolynomial.X (toLex (r, j)) :=
  rfl

/-- Diagonal `R`-algebra endomorphism of `MvPolynomial (PairVar n) R` induced by an
endomorphism `f` of `Fin 2 → R` acting simultaneously on each pair `(X_{r, 0}, X_{r, 1})`. -/
@[expose] noncomputable def mvPolyPairAction (R : Type*) [CommRing R] (n : ℕ)
    (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) :
    MvPolynomial (PairVar n) R →ₐ[R] MvPolynomial (PairVar n) R :=
  MvPolynomial.aeval fun p : PairVar n ↦
    ∑ k : Fin 2, f (Pi.basisFun R (Fin 2) (ofLex p).2) k • pairX n (ofLex p).1 k

/-- Evaluation of `mvPolyPairAction` on a generator `pairX n r j`. -/
@[simp]
theorem mvPolyPairAction_pairX {R : Type*} [CommRing R] (n : ℕ)
    (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (r : Fin n) (j : Fin 2) :
    mvPolyPairAction R n f (pairX n r j) =
      ∑ k : Fin 2, f (Pi.basisFun R (Fin 2) j) k • pairX n r k := by
  simp [mvPolyPairAction, pairX]

/-- The identity linear map induces the identity algebra endomorphism via `mvPolyPairAction`. -/
theorem mvPolyPairAction_id (R : Type*) [CommRing R] (n : ℕ) :
    mvPolyPairAction R n LinearMap.id = AlgHom.id R (MvPolynomial (PairVar n) R) := by
  apply MvPolynomial.algHom_ext; intro p
  obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin n × Fin 2 ≃ PairVar n).surjective p
  change mvPolyPairAction R n LinearMap.id (pairX n r j) = pairX n r j
  fin_cases j <;> simp

/-- Functoriality of `mvPolyPairAction` with respect to composition of linear endomorphisms. -/
theorem mvPolyPairAction_comp (R : Type*) [CommRing R] (n : ℕ)
    (f₁ f₂ : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) :
    (mvPolyPairAction R n f₁).comp (mvPolyPairAction R n f₂) =
      mvPolyPairAction R n (f₁ ∘ₗ f₂) := by
  apply MvPolynomial.algHom_ext; intro p
  obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin n × Fin 2 ≃ PairVar n).surjective p
  change mvPolyPairAction R n f₁ (mvPolyPairAction R n f₂ (pairX n r j)) =
    mvPolyPairAction R n (f₁ ∘ₗ f₂) (pairX n r j)
  simp only [mvPolyPairAction_pairX, Fin.sum_univ_two, map_add, map_smul, LinearMap.comp_apply]
  have hf₂ : f₂ (Pi.basisFun R (Fin 2) j) =
      f₂ (Pi.basisFun R (Fin 2) j) 0 • Pi.basisFun R (Fin 2) 0 +
        f₂ (Pi.basisFun R (Fin 2) j) 1 • Pi.basisFun R (Fin 2) 1 := by
    ext a; fin_cases a <;> simp
  rw [hf₂, map_add, map_smul, map_smul]
  have h01 : Pi.basisFun R (Fin 2) 0 1 = (0 : R) := by simp
  have h10 : Pi.basisFun R (Fin 2) 1 0 = (0 : R) := by simp
  have h00 : Pi.basisFun R (Fin 2) 0 0 = (1 : R) := by simp
  have h11 : Pi.basisFun R (Fin 2) 1 1 = (1 : R) := by simp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h01, h10, h00, h11, mul_zero, mul_one,
    add_zero, zero_add, add_smul, smul_add, mul_smul]; abel

/-- The `2 × 2` determinant `X_{r, 0} X_{s, 1} - X_{r, 1} X_{s, 0}` on pairs `r` and `s`. -/
@[expose] noncomputable def pairDet {R : Type*} [CommRing R] (n : ℕ) (r s : Fin n) :
    MvPolynomial (PairVar n) R :=
  pairX n r 0 * pairX n s 1 - pairX n r 1 * pairX n s 0

/-- Definitional expansion of `pairDet`. -/
theorem pairDet_def {R : Type*} [CommRing R] (n : ℕ) (r s : Fin n) :
    pairDet (R := R) n r s = pairX n r 0 * pairX n s 1 - pairX n r 1 * pairX n s 0 := rfl

/-- Semi-invariance of `pairDet n r s` under `mvPolyPairAction R n f` with weight `det f`. -/
theorem mvPolyPairAction_pairDet {R : Type*} [CommRing R] (n : ℕ)
    (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (r s : Fin n) :
    mvPolyPairAction R n f (pairDet n r s) = LinearMap.det f • pairDet n r s := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun R (Fin 2)), Matrix.det_fin_two]
  simp only [pairDet, map_sub, map_mul, mvPolyPairAction_pairX, Fin.sum_univ_two,
    LinearMap.toMatrix_apply, Pi.basisFun_repr, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

/-- Predicate asserting that every monomial in `F` has total degree `a r` in the `r`-th pair
`(X_{r, 0}, X_{r, 1})` for every `r : Fin n`. -/
@[expose] def HasPairDeg {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → ℕ)
    (F : MvPolynomial (PairVar n) R) : Prop :=
  ∀ m ∈ F.support, ∀ r : Fin n, m (toLex (r, 0)) + m (toLex (r, 1)) = a r

/-- Zero satisfies `HasPairDeg` for any multidegree. -/
theorem hasPairDeg_zero {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → ℕ) :
    HasPairDeg n a (0 : MvPolynomial (PairVar n) R) := fun _ hm ↦ (Finset.notMem_empty _ hm).elim

/-- `HasPairDeg` is closed under addition. -/
theorem hasPairDeg_add {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → ℕ)
    {F G : MvPolynomial (PairVar n) R} (hF : HasPairDeg n a F) (hG : HasPairDeg n a G) :
    HasPairDeg n a (F + G) :=
  fun m hm r ↦ (Finset.mem_union.mp (Finsupp.support_add hm)).elim (hF m · r) (hG m · r)

/-- `HasPairDeg` is closed under scalar multiplication. -/
theorem hasPairDeg_smul {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → ℕ)
    (c : R) {F : MvPolynomial (PairVar n) R} (hF : HasPairDeg n a F) :
    HasPairDeg n a (c • F) := fun m hm r ↦ hF m (Finsupp.support_smul hm) r

/-- `HasPairDeg` is closed under finite sums. -/
theorem hasPairDeg_sum {R ι : Type*} [CommRing R] (n : ℕ) (a : Fin n → ℕ)
    (s : Finset ι) (F : ι → MvPolynomial (PairVar n) R) (hF : ∀ i ∈ s, HasPairDeg n a (F i)) :
    HasPairDeg n a (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasPairDeg_zero n a
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact hasPairDeg_add n a (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- `HasPairDeg` adds multidegrees under multiplication. -/
theorem hasPairDeg_mul {R : Type*} [CommRing R] (n : ℕ) (a b : Fin n → ℕ)
    {F G : MvPolynomial (PairVar n) R} (hF : HasPairDeg n a F) (hG : HasPairDeg n b G) :
    HasPairDeg n (a + b) (F * G) := by
  classical
  intro m hm r
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul F G hm)
  simp only [Finsupp.add_apply, Pi.add_apply]
  have := hF m₁ hm₁ r; have := hG m₂ hm₂ r; omega

/-- The constant polynomial `1` has pair multidegree `0`. -/
theorem hasPairDeg_one {R : Type*} [CommRing R] (n : ℕ) :
    HasPairDeg n 0 (1 : MvPolynomial (PairVar n) R) := by
  intro m hm r; obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hm); simp

/-- `HasPairDeg` sums multidegrees over finite products. -/
theorem hasPairDeg_prod {R ι : Type*} [CommRing R] (n : ℕ) (a : ι → Fin n → ℕ)
    (s : Finset ι) (F : ι → MvPolynomial (PairVar n) R)
    (hF : ∀ i ∈ s, HasPairDeg n (a i) (F i)) :
    HasPairDeg n (∑ i ∈ s, a i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasPairDeg_one n
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his]
    exact hasPairDeg_mul n (a i) (∑ j ∈ s, a j) (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- `HasPairDeg` scales multidegrees under natural powers. -/
theorem hasPairDeg_pow {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → ℕ)
    {F : MvPolynomial (PairVar n) R} (hF : HasPairDeg n a F) (k : ℕ) :
    HasPairDeg n (k • a) (F ^ k) := by
  induction k with
  | zero => simpa using hasPairDeg_one n
  | succ k ih => rw [pow_succ, succ_nsmul]; exact hasPairDeg_mul n (k • a) a ih hF

/-- Each indeterminate `pairX n r j` has multidegree `Pi.single r 1`. -/
theorem hasPairDeg_pairX {R : Type*} [CommRing R] (n : ℕ) (r : Fin n) (j : Fin 2) :
    HasPairDeg n (Pi.single r 1) (pairX n r j : MvPolynomial (PairVar n) R) := by
  classical
  intro m hm s; obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
  by_cases hrs : s = r
  · subst hrs; fin_cases j <;> simp
  · simp [hrs]

/-- `mvPolyPairAction` preserves pair multidegree `HasPairDeg n a`. -/
theorem hasPairDeg_mvPolyPairAction {R : Type*} [CommRing R] (n : ℕ)
    (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (a : Fin n → ℕ)
    {F : MvPolynomial (PairVar n) R} (hF : HasPairDeg n a F) :
    HasPairDeg n a (mvPolyPairAction R n f F) := by
  classical
  rw [F.as_sum, map_sum]
  refine hasPairDeg_sum n a F.support _ fun m hm ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C, ← Algebra.smul_def]
  refine hasPairDeg_smul n a _ ?_
  have hprod : (m.prod fun p e ↦ (MvPolynomial.X p : MvPolynomial (PairVar n) R) ^ e) =
      ∏ r : Fin n, (pairX n r 0 ^ m (toLex (r, 0)) * pairX n r 1 ^ m (toLex (r, 1))) := by
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
      ← (toLex : Fin n × Fin 2 ≃ PairVar n).prod_comp, Fintype.prod_prod_type]
    simp_rw [Fin.prod_univ_two, pairX]
  rw [hprod, map_prod, ← Finset.univ_sum_single a]
  refine hasPairDeg_prod n (fun r ↦ Pi.single r (a r)) Finset.univ _ fun r _ ↦ ?_
  rw [map_mul, map_pow, map_pow]
  have hsingle : (Pi.single r (a r) : Fin n → ℕ) =
      m (toLex (r, 0)) • Pi.single r 1 + m (toLex (r, 1)) • Pi.single r 1 := by
    ext s; by_cases hrs : s = r
    · subst hrs; have hr := hF m hm s; simp; omega
    · simp [hrs]
  rw [hsingle]
  refine hasPairDeg_mul n _ _ (hasPairDeg_pow n _ ?_ _) (hasPairDeg_pow n _ ?_ _) <;>
    (rw [mvPolyPairAction_pairX]; exact hasPairDeg_sum n _ Finset.univ _ fun k _ ↦
      hasPairDeg_smul n _ _ (hasPairDeg_pairX n r k))

/-- Permutation of variable pairs `(r, j) ↦ (σ r, j)` induced by `σ : Equiv.Perm (Fin n)`. -/
@[expose] def pairPerm (n : ℕ) (σ : _root_.Equiv.Perm (Fin n)) : PairVar n ≃ PairVar n where
  toFun p := toLex (σ (ofLex p).1, (ofLex p).2)
  invFun p := toLex (σ.symm (ofLex p).1, (ofLex p).2)
  left_inv p := by simp
  right_inv p := by simp

/-- Action of `pairPerm n σ` on `toLex (r, j)`. -/
@[simp]
theorem pairPerm_toLex (n : ℕ) (σ : _root_.Equiv.Perm (Fin n)) (r : Fin n) (j : Fin 2) :
    pairPerm n σ (toLex (r, j)) = toLex (σ r, j) :=
  rfl

/-- `mvPolyPairAction` commutes with permuting the `n` pairs via `pairPerm`. -/
theorem mvPolyPairAction_rename_pairPerm {R : Type*} [CommRing R] (n : ℕ)
    (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (σ : _root_.Equiv.Perm (Fin n))
    (F : MvPolynomial (PairVar n) R) :
    mvPolyPairAction R n f (MvPolynomial.rename (pairPerm n σ) F) =
      MvPolynomial.rename (pairPerm n σ) (mvPolyPairAction R n f F) := by
  change ((mvPolyPairAction R n f).comp (MvPolynomial.rename (pairPerm n σ))) F =
    ((MvPolynomial.rename (pairPerm n σ)).comp (mvPolyPairAction R n f)) F
  congr 1; apply MvPolynomial.algHom_ext; intro p
  obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin n × Fin 2 ≃ PairVar n).surjective p
  change mvPolyPairAction R n f (MvPolynomial.rename (pairPerm n σ) (pairX n r j)) =
    MvPolynomial.rename (pairPerm n σ) (mvPolyPairAction R n f (pairX n r j))
  have hren : MvPolynomial.rename (pairPerm n σ) (pairX n r j : MvPolynomial (PairVar n) R) =
      pairX n (σ r) j := by rw [pairX_def, MvPolynomial.rename_X, pairPerm_toLex, ← pairX_def]
  rw [hren, mvPolyPairAction_pairX, mvPolyPairAction_pairX, map_sum]
  simp only [map_smul, pairX_def, MvPolynomial.rename_X, pairPerm_toLex]

/-- The `R`-submodule of `MvPolynomial (PairVar n) R` consisting of polynomials homogeneous of
degree `a` in each pair `(X_{r, 0}, X_{r, 1})` and symmetric under permuting the `n` pairs. -/
@[expose] def bihomogSymmSubmodule (R : Type*) [CommRing R] (n a : ℕ) :
    Submodule R (MvPolynomial (PairVar n) R) where
  carrier := { F | HasPairDeg n (fun _ ↦ a) F ∧
    ∀ σ : _root_.Equiv.Perm (Fin n), MvPolynomial.rename (pairPerm n σ) F = F }
  zero_mem' := ⟨hasPairDeg_zero n _, fun _ ↦ map_zero _⟩
  add_mem' h₁ h₂ := ⟨hasPairDeg_add n _ h₁.1 h₂.1, fun σ ↦ by rw [map_add, h₁.2 σ, h₂.2 σ]⟩
  smul_mem' c _ h := ⟨hasPairDeg_smul n _ c h.1, fun σ ↦ by rw [map_smul, h.2 σ]⟩

/-- The `G`-representation on `bihomogSymmSubmodule R n a` induced diagonally from a
2-dimensional representation `ρ`. -/
@[expose] noncomputable def bihomogSymmRep {R G : Type*} [CommRing R] [Monoid G]
    (ρ : Representation R G (Fin 2 → R)) (n a : ℕ) :
    Representation R G (bihomogSymmSubmodule R n a) where
  toFun g :=
    { toFun := fun ⟨F, hF⟩ ↦ ⟨mvPolyPairAction R n (ρ g) F,
        hasPairDeg_mvPolyPairAction n (ρ g) _ hF.1,
        fun σ ↦ by rw [← mvPolyPairAction_rename_pairPerm, hF.2 σ]⟩
      map_add' := fun ⟨F₁, _⟩ ⟨F₂, _⟩ ↦ Subtype.ext (map_add _ F₁ F₂)
      map_smul' := fun c ⟨F, _⟩ ↦ Subtype.ext (map_smul _ c F) }
  map_one' := LinearMap.ext fun ⟨F, _⟩ ↦ Subtype.ext <| by
    change mvPolyPairAction R n (ρ 1) F = F
    rw [map_one, show (1 : Module.End R _) = LinearMap.id from rfl, mvPolyPairAction_id]; rfl
  map_mul' g h := LinearMap.ext fun ⟨F, _⟩ ↦ Subtype.ext <| by
    change mvPolyPairAction R n (ρ (g * h)) F =
      mvPolyPairAction R n (ρ g) (mvPolyPairAction R n (ρ h) F)
    rw [map_mul, show ρ g * ρ h = ρ g ∘ₗ ρ h from rfl, ← mvPolyPairAction_comp]; rfl

/-- Evaluation of `bihomogSymmRep` on a bihomogeneous symmetric polynomial. -/
@[simp]
theorem bihomogSymmRep_apply {R G : Type*} [CommRing R] [Monoid G]
    (ρ : Representation R G (Fin 2 → R)) (n a : ℕ) (g : G) (x : bihomogSymmSubmodule R n a) :
    ((bihomogSymmRep ρ n a g x : bihomogSymmSubmodule R n a) : MvPolynomial (PairVar n) R) =
      mvPolyPairAction R n (ρ g) (x : MvPolynomial (PairVar n) R) :=
  rfl

/-- Monomial exponent vector `∏_r X_{r, 0}^{a - f r} X_{r, 1}^{f r}` attached to
`f : Fin n → Fin (a + 1)`. -/
@[expose] noncomputable def monomOfTuple (n a : ℕ) (f : Fin n → Fin (a + 1)) : PairVar n →₀ ℕ :=
  ∑ r : Fin n,
    (Finsupp.single (toLex (r, (0 : Fin 2))) (a - (f r : ℕ)) +
      Finsupp.single (toLex (r, (1 : Fin 2))) (f r : ℕ))

/-- Definitional expansion of `monomOfTuple`. -/
theorem monomOfTuple_def (n a : ℕ) (f : Fin n → Fin (a + 1)) :
    monomOfTuple n a f =
      ∑ r : Fin n,
        (Finsupp.single (toLex (r, (0 : Fin 2))) (a - (f r : ℕ)) +
          Finsupp.single (toLex (r, (1 : Fin 2))) (f r : ℕ)) :=
  rfl

/-- Exponent of `X_{r, 0}` in `monomOfTuple n a f`. -/
theorem monomOfTuple_apply_zero (n a : ℕ) (f : Fin n → Fin (a + 1)) (r : Fin n) :
    monomOfTuple n a f (toLex (r, (0 : Fin 2))) = a - (f r : ℕ) := by
  classical
  simp only [monomOfTuple, Finsupp.finsetSum_apply, Finsupp.add_apply,
    Finsupp.single_apply, toLex.injective.eq_iff, Prod.mk.injEq]
  rw [Finset.sum_eq_single r] <;> [simp; (intro b _ hbr; simp [hbr]);
    (intro h; exact absurd (Finset.mem_univ r) h)]

/-- Exponent of `X_{r, 1}` in `monomOfTuple n a f`. -/
theorem monomOfTuple_apply_one (n a : ℕ) (f : Fin n → Fin (a + 1)) (r : Fin n) :
    monomOfTuple n a f (toLex (r, (1 : Fin 2))) = (f r : ℕ) := by
  classical
  simp only [monomOfTuple, Finsupp.finsetSum_apply, Finsupp.add_apply,
    Finsupp.single_apply, toLex.injective.eq_iff, Prod.mk.injEq]
  rw [Finset.sum_eq_single r] <;> [simp; (intro b _ hbr; simp [hbr]);
    (intro h; exact absurd (Finset.mem_univ r) h)]

/-- `monomOfTuple n a` is injective on `Fin n → Fin (a + 1)`. -/
theorem monomOfTuple_injective (n a : ℕ) : Function.Injective (monomOfTuple n a) := fun _ _ h ↦ by
  ext r; have := congrArg (fun m : PairVar n →₀ ℕ ↦ m (toLex (r, (1 : Fin 2)))) h
  rwa [monomOfTuple_apply_one, monomOfTuple_apply_one] at this

/-- Every multidegree-`(a, ..., a)` exponent vector equals `monomOfTuple n a f` for a unique `f`. -/
theorem eq_monomOfTuple_of_hasPairDeg (n a : ℕ) (m : PairVar n →₀ ℕ)
    (hm : ∀ r : Fin n, m (toLex (r, 0)) + m (toLex (r, 1)) = a) :
    m = monomOfTuple n a (fun r ↦ ⟨m (toLex (r, 1)), by have := hm r; omega⟩) := by
  refine Finsupp.ext fun p ↦ ?_
  obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin n × Fin 2 ≃ PairVar n).surjective p
  fin_cases j
  · change m (toLex (r, 0)) = monomOfTuple n a _ (toLex (r, 0))
    rw [monomOfTuple_apply_zero]; have := hm r; dsimp; omega
  · change m (toLex (r, 1)) = monomOfTuple n a _ (toLex (r, 1)); rw [monomOfTuple_apply_one]

/-- Pushing `monomOfTuple n a f` forward along `pairPerm n σ` precomposes `f` with `σ.symm`. -/
theorem monomOfTuple_comp_perm (n a : ℕ) (f : Fin n → Fin (a + 1))
    (σ : _root_.Equiv.Perm (Fin n)) :
    (monomOfTuple n a f).mapDomain (pairPerm n σ) = monomOfTuple n a (f ∘ σ.symm) := by
  refine Finsupp.ext fun p ↦ ?_
  obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin n × Fin 2 ≃ PairVar n).surjective p
  rw [show toLex (r, j) = pairPerm n σ (toLex (σ.symm r, j)) from by simp,
    Finsupp.mapDomain_apply_of_injective (pairPerm n σ).injective, pairPerm_toLex,
    σ.apply_symm_apply]
  fin_cases j
  · change monomOfTuple n a f (toLex (σ.symm r, 0)) = monomOfTuple n a (f ∘ σ.symm) (toLex (r, 0))
    simp [monomOfTuple_apply_zero]
  · change monomOfTuple n a f (toLex (σ.symm r, 1)) = monomOfTuple n a (f ∘ σ.symm) (toLex (r, 1))
    simp [monomOfTuple_apply_one]

/-- `monomOfTuple` reverses the lexicographic strict order on tuples. -/
theorem toLex_monomOfTuple_lt_iff (n a : ℕ) (f g : Fin n → Fin (a + 1)) :
    toLex (monomOfTuple n a f) < toLex (monomOfTuple n a g) ↔ toLex g < toLex f := by
  have himp : ∀ u v : Fin n → Fin (a + 1),
      toLex u < toLex v → toLex (monomOfTuple n a v) < toLex (monomOfTuple n a u) := by
    intro u v ⟨r₀, hr₀_eq, hr₀_lt⟩
    refine Finsupp.Lex.lt_iff.mpr ⟨toLex (r₀, (0 : Fin 2)), fun q hq ↦ ?_, ?_⟩
    · obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin n × Fin 2 ≃ PairVar n).surjective q
      have hqr : r < r₀ := by
        rcases Prod.Lex.lt_iff.mp hq with h | ⟨_, hj⟩
        · exact h
        · exact absurd hj (Fin.not_lt_zero j)
      have hr_eq : v r = u r := (hr₀_eq r hqr).symm
      rcases j with ⟨_ | _ | j, hj⟩
      · change monomOfTuple n a v (toLex (r, 0)) = monomOfTuple n a u (toLex (r, 0))
        simp [monomOfTuple_apply_zero, hr_eq]
      · change monomOfTuple n a v (toLex (r, 1)) = monomOfTuple n a u (toLex (r, 1))
        simp [monomOfTuple_apply_one, hr_eq]
      · omega
    · simp only [ofLex_toLex, monomOfTuple_apply_zero]
      have := (u r₀).2; have := (v r₀).2; change (u r₀ : ℕ) < (v r₀ : ℕ) at hr₀_lt; omega
  refine ⟨fun hfg ↦ ?_, himp g f⟩
  rcases lt_trichotomy (toLex f) (toLex g) with h | h | h
  · exact absurd (lt_trans hfg (himp f g h)) (lt_irrefl _)
  · exact absurd (congrArg (monomOfTuple n a) (ofLex.injective h))
      (toLex.injective.ne_iff.mp (ne_of_lt hfg))
  · exact h

/-- `monomOfTuple` reverses the lexicographic weak order on tuples. -/
theorem toLex_monomOfTuple_le_iff (n a : ℕ) (f g : Fin n → Fin (a + 1)) :
    toLex (monomOfTuple n a f) ≤ toLex (monomOfTuple n a g) ↔ toLex g ≤ toLex f := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, toLex_monomOfTuple_lt_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun e ↦ Or.inr (congrArg toLex
      (monomOfTuple_injective n a (ofLex.injective e)).symm),
    fun h ↦ h.elim Or.inl fun e ↦ Or.inr
      (congrArg (fun u ↦ toLex (monomOfTuple n a u)) (ofLex.injective e).symm)⟩

private theorem monotone_of_supDegree_mem_bihomogSymm {R : Type*} [CommRing R]
    (n a : ℕ) {F : MvPolynomial (PairVar n) R} (hF : F ∈ bihomogSymmSubmodule R n a)
    (hF0 : F ≠ 0) :
    ∃ f : { f : Fin n → Fin (a + 1) // Monotone f },
      F.supDegree toLex = toLex (monomOfTuple n a f.1) := by
  have hmem : ofLex (F.supDegree toLex) ∈ F.support := by
    rw [← invFun_toLex]; exact AddMonoidAlgebra.supDegree_mem_support toLex.injective hF0
  let f : Fin n → Fin (a + 1) := fun r ↦
    ⟨(ofLex (F.supDegree toLex)) (toLex (r, 1)), by have := hF.1 _ hmem r; dsimp at this; omega⟩
  have hf_eq : ofLex (F.supDegree toLex) = monomOfTuple n a f :=
    eq_monomOfTuple_of_hasPairDeg n a _ (hF.1 _ hmem)
  have hf_mono : Monotone f := by
    intro r s hrs
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact le_rfl
    · let σ := _root_.Equiv.swap r s
      have hmem' : (ofLex (F.supDegree toLex)).mapDomain (pairPerm n σ) ∈ F.support := by
        have hmem_ren : (ofLex (F.supDegree toLex)).mapDomain (pairPerm n σ) ∈
            (MvPolynomial.rename (pairPerm n σ) F).support := by
          rw [MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_rename_mapDomain _ (pairPerm n σ).injective,
            ← MvPolynomial.mem_support_iff]
          exact hmem
        rwa [hF.2 σ] at hmem_ren
      have hle : toLex ((ofLex (F.supDegree toLex)).mapDomain (pairPerm n σ)) ≤
          F.supDegree toLex := Finset.le_sup (f := toLex) hmem'
      have hle' : toLex ((monomOfTuple n a f).mapDomain (pairPerm n σ)) ≤
          toLex (monomOfTuple n a f) := by
        rwa [← hf_eq, toLex_ofLex]
      rw [monomOfTuple_comp_perm, toLex_monomOfTuple_le_iff] at hle'
      by_contra! hgt
      have hlt_lex : toLex (f ∘ σ.symm) < toLex f :=
        ⟨r, fun t ht ↦ by simp [σ, _root_.Equiv.swap_apply_of_ne_of_ne ht.ne (lt_trans ht hlt).ne],
          by simpa [σ] using hgt⟩
      exact absurd hle' (not_le_of_gt hlt_lex)
  exact ⟨⟨f, hf_mono⟩, congrArg toLex hf_eq⟩

/-- Scaling a polynomial with unit leading coefficient by a nonzero scalar preserves its
lexicographic leading monomial. -/
theorem smul_supDegree_eq {R σ : Type*} [CommRing R] [LinearOrder σ]
    {P : MvPolynomial σ R} {m₀ : σ →₀ ℕ} {u : Rˣ}
    (hdeg : P.supDegree toLex = toLex m₀) (hlc : P.leadingCoeff toLex = (u : R))
    {q : R} (hq : q ≠ 0) :
    (q • P).supDegree toLex = toLex m₀ := by
  apply AddMonoidAlgebra.supDegree_eq_of_max ⟨m₀, rfl⟩
  · have hm₀ : P.coeff m₀ = (u : R) := by
      rw [← hlc, AddMonoidAlgebra.leadingCoeff, hdeg, invFun_toLex]; rfl
    rw [invFun_toLex]; change m₀ ∈ (q • P).support
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul, hm₀]
    intro hzero
    exact hq (by have := congrArg (· * ((u⁻¹ : Rˣ) : R)) hzero; simpa [mul_assoc] using this)
  · intro m hm; rw [← hdeg]; exact Finset.le_sup (f := toLex) (Finsupp.support_smul hm)

/-- Scaling a polynomial with unit leading coefficient by a nonzero scalar scales its
lexicographic leading coefficient. -/
theorem smul_leadingCoeff_eq {R σ : Type*} [CommRing R] [LinearOrder σ]
    {P : MvPolynomial σ R} {m₀ : σ →₀ ℕ} {u : Rˣ}
    (hdeg : P.supDegree toLex = toLex m₀) (hlc : P.leadingCoeff toLex = (u : R))
    {q : R} (hq : q ≠ 0) :
    (q • P).leadingCoeff toLex = q * (u : R) := by
  have hm₀ : P.coeff m₀ = (u : R) := by
    rw [← hlc, AddMonoidAlgebra.leadingCoeff, hdeg, invFun_toLex]; rfl
  rw [AddMonoidAlgebra.leadingCoeff, smul_supDegree_eq hdeg hlc hq, invFun_toLex]
  change (q • P).coeff m₀ = q * (u : R)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, hm₀]

/-- Finite products of lexicographically monic polynomials are monic with additive leading
monomials. -/
theorem prod_monic {R σ ι : Type*} [CommRing R] [LinearOrder σ]
    (s : Finset ι) (P : ι → MvPolynomial σ R) (m₀ : ι → σ →₀ ℕ)
    (hmon : ∀ t ∈ s, (P t).Monic toLex)
    (hdeg : ∀ t ∈ s, ∀ [Nontrivial R], (P t).supDegree toLex = toLex (m₀ t)) :
    (∏ t ∈ s, P t).Monic toLex ∧
      (∀ [Nontrivial R], (∏ t ∈ s, P t).supDegree toLex = toLex (∑ t ∈ s, m₀ t)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h1 : (1 : MvPolynomial σ R) = AddMonoidAlgebra.single 0 1 := rfl
    refine ⟨?_, ?_⟩
    · rw [Finset.prod_empty, AddMonoidAlgebra.Monic, h1,
        AddMonoidAlgebra.leadingCoeff_single toLex.injective]
    · intro _
      rw [Finset.prod_empty, Finset.sum_empty, h1,
        AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero]
  | insert t s hts ih =>
    rw [Finset.prod_insert hts, Finset.sum_insert hts]
    have ht_m := hmon t (Finset.mem_insert_self t s)
    have hs_m := (ih (fun x hx ↦ hmon x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hdeg x (Finset.mem_insert_of_mem hx))).1
    refine ⟨ht_m.mul toLex.injective toLex_add hs_m, ?_⟩
    intro _
    rw [ht_m.supDegree_mul toLex.injective toLex_add (add_zero (0 : Lex (σ →₀ ℕ))) hs_m,
      hdeg t (Finset.mem_insert_self t s),
      (ih (fun x hx ↦ hmon x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hdeg x (Finset.mem_insert_of_mem hx))).2, ← toLex_add]

/-- Finite products of polynomials with unit lexicographic leading coefficients have unit leading
coefficient and additive leading monomials. -/
theorem prod_leading_of_unit {R σ ι : Type*} [CommRing R] [LinearOrder σ]
    (s : Finset ι) (P : ι → MvPolynomial σ R) (m₀ : ι → σ →₀ ℕ)
    (hunit : ∀ t ∈ s, IsUnit ((P t).leadingCoeff toLex))
    (hdeg : ∀ t ∈ s, ∀ [Nontrivial R], (P t).supDegree toLex = toLex (m₀ t)) :
    IsUnit ((∏ t ∈ s, P t).leadingCoeff toLex) ∧
      (∀ [Nontrivial R], (∏ t ∈ s, P t).supDegree toLex = toLex (∑ t ∈ s, m₀ t)) := by
  classical
  let u : ι → Rˣ := fun t ↦ if h : t ∈ s then (hunit t h).unit else 1
  have hu : ∀ t ∈ s, (P t).leadingCoeff toLex = (u t : R) := fun t ht ↦ by
    simp [u, ht, IsUnit.unit_spec]
  let Q : ι → MvPolynomial σ R := fun t ↦ (((u t)⁻¹ : Rˣ) : R) • P t
  have hQ_mon : ∀ t ∈ s, (Q t).Monic toLex := fun t ht ↦ by
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · exact Subsingleton.elim _ _
    · exact smul_leadingCoeff_eq (hdeg t ht) (hu t ht) (u t)⁻¹.ne_zero |>.trans (by simp)
  have hQ_deg : ∀ t ∈ s, ∀ [Nontrivial R], (Q t).supDegree toLex = toLex (m₀ t) :=
    fun t ht _ ↦ smul_supDegree_eq (hdeg t ht) (hu t ht) (u t)⁻¹.ne_zero
  have hQ_prod := prod_monic s Q m₀ hQ_mon hQ_deg
  have hprod_eq : (∏ t ∈ s, P t) = (∏ t ∈ s, (u t : R)) • (∏ t ∈ s, Q t) := by
    simp_rw [Q, Finset.prod_smul, smul_smul, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one fun t _ ↦ Units.mul_inv (u t), one_smul]
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · refine ⟨⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩, ?_⟩
    intro _; exact absurd (Subsingleton.elim (0 : R) 1) zero_ne_one
  · have hu_prod : (∏ t ∈ s, (u t : R)) = ((∏ t ∈ s, u t : Rˣ) : R) := by simp
    refine ⟨?_, ?_⟩
    · rw [hprod_eq, hu_prod,
        smul_leadingCoeff_eq (u := (1 : Rˣ)) hQ_prod.2 hQ_prod.1 (∏ t ∈ s, u t).ne_zero,
        Units.val_one, mul_one]
      exact (∏ t ∈ s, u t).isUnit
    · intro _
      rw [hprod_eq, hu_prod,
        smul_supDegree_eq (u := (1 : Rˣ)) hQ_prod.2 hQ_prod.1 (∏ t ∈ s, u t).ne_zero]

private noncomputable def bihomogSymmBasis (R : Type*) [CommRing R] (n a : ℕ)
    (B : { f : Fin n → Fin (a + 1) // Monotone f } → bihomogSymmSubmodule R n a)
    (hunit : ∀ f, IsUnit ((B f : MvPolynomial (PairVar n) R).leadingCoeff toLex))
    (hdeg : ∀ f [Nontrivial R],
      (B f : MvPolynomial (PairVar n) R).supDegree toLex = toLex (monomOfTuple n a f.1)) :
    Module.Basis { f : Fin n → Fin (a + 1) // Monotone f } R (bihomogSymmSubmodule R n a) := by
  classical
  refine Module.Basis.mk (v := B) ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hc f₀ hf₀; by_contra hc₀
    have : Nontrivial R := nontrivial_of_ne (c f₀) 0 hc₀
    let s' := s.filter fun f ↦ c f ≠ 0
    have hsum0 : (∑ f ∈ s', c f • (B f : MvPolynomial (PairVar n) R)) = 0 := by
      have h1 : (∑ f ∈ s', c f • (B f : MvPolynomial (PairVar n) R)) =
          ∑ f ∈ s, c f • (B f : MvPolynomial (PairVar n) R) :=
        Finset.sum_subset (Finset.filter_subset _ s) fun f hf hfn ↦ by
          simp only [s', Finset.mem_filter, hf, true_and, not_not] at hfn
          rw [hfn, zero_smul]
      have hcoe : (∑ f ∈ s, c f • (B f : MvPolynomial (PairVar n) R)) = 0 := by
        simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hc
      exact h1.trans hcoe
    have hne : ∀ f ∈ s', c f • (B f : MvPolynomial (PairVar n) R) ≠ 0 := fun f hf ↦ by
      obtain ⟨u, hu⟩ := hunit f
      rw [← AddMonoidAlgebra.leadingCoeff_ne_zero toLex.injective,
        smul_leadingCoeff_eq (hdeg f) hu.symm (Finset.mem_filter.mp hf).2]
      intro hzero
      exact (Finset.mem_filter.mp hf).2
        (by have := congrArg (· * ((u⁻¹ : Rˣ) : R)) hzero; simpa [mul_assoc] using this)
    have hinj : (s' : Set { f : Fin n → Fin (a + 1) // Monotone f }).InjOn
        (AddMonoidAlgebra.supDegree toLex ∘
          fun f ↦ c f • (B f : MvPolynomial (PairVar n) R)) := by
      intro f₁ hf₁ f₂ hf₂ heq; obtain ⟨u₁, hu₁⟩ := hunit f₁; obtain ⟨u₂, hu₂⟩ := hunit f₂
      dsimp only [Function.comp_apply] at heq
      rw [smul_supDegree_eq (hdeg f₁) hu₁.symm (Finset.mem_filter.mp hf₁).2,
        smul_supDegree_eq (hdeg f₂) hu₂.symm (Finset.mem_filter.mp hf₂).2] at heq
      exact Subtype.ext (monomOfTuple_injective n a (ofLex.injective heq))
    exact AddMonoidAlgebra.sum_ne_zero_of_injOn_supDegree
      ⟨f₀, Finset.mem_filter.mpr ⟨hf₀, hc₀⟩⟩ hne hinj hsum0
  · intro ⟨F, hF⟩ _
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · rw [Subsingleton.elim (⟨F, hF⟩ : bihomogSymmSubmodule R n a) 0]; exact Submodule.zero_mem _
    · have hmain : ∀ (d_lex : Lex (PairVar n →₀ ℕ)) (F : MvPolynomial (PairVar n) R)
          (hF : F ∈ bihomogSymmSubmodule R n a), F.supDegree toLex = d_lex →
          (⟨F, hF⟩ : bihomogSymmSubmodule R n a) ∈ Submodule.span R (Set.range B) := by
        intro d_lex; induction d_lex using WellFoundedLT.induction with
        | ind d_lex ih =>
          intro F hF hd
          by_cases hF0 : F = 0
          · rw [show (⟨F, hF⟩ : bihomogSymmSubmodule R n a) = 0 from Subtype.ext hF0]
            exact Submodule.zero_mem _
          · obtain ⟨f, hf⟩ := monotone_of_supDegree_mem_bihomogSymm n a hF hF0
            obtain ⟨u, hu⟩ := hunit f
            let q : R := F.leadingCoeff toLex * ((u⁻¹ : Rˣ) : R)
            have hq0 : q ≠ 0 := by
              intro hzero
              exact (AddMonoidAlgebra.leadingCoeff_ne_zero toLex.injective).mpr hF0
                (by have := congrArg (· * (u : R)) hzero; simpa [q, mul_assoc] using this)
            have hqdeg : (q • (B f : MvPolynomial (PairVar n) R)).supDegree toLex =
                F.supDegree toLex := (smul_supDegree_eq (hdeg f) hu.symm hq0).trans hf.symm
            have hqlc : (q • (B f : MvPolynomial (PairVar n) R)).leadingCoeff toLex =
                F.leadingCoeff toLex := by
              rw [smul_leadingCoeff_eq (hdeg f) hu.symm hq0]; simp [q, mul_assoc]
            have hsub_mem : F - q • (B f : MvPolynomial (PairVar n) R) ∈
                bihomogSymmSubmodule R n a :=
              Submodule.sub_mem _ hF (Submodule.smul_mem _ q (B f).2)
            have hsub_span :
                (⟨F - q • (B f : MvPolynomial (PairVar n) R), hsub_mem⟩ :
                  bihomogSymmSubmodule R n a) ∈ Submodule.span R (Set.range B) := by
              rcases AddMonoidAlgebra.supDegree_sub_lt_of_leadingCoeff_eq
                  toLex.injective hqdeg.symm hqlc.symm with hlt | heq
              · exact ih _ (hd ▸ hlt) _ hsub_mem rfl
              · rw [show (⟨F - q • (B f : MvPolynomial (PairVar n) R), hsub_mem⟩ :
                    bihomogSymmSubmodule R n a) = 0 from Subtype.ext (sub_eq_zero.mpr heq)]
                exact Submodule.zero_mem _
            have hadd : (⟨F, hF⟩ : bihomogSymmSubmodule R n a) =
                ⟨F - q • (B f : MvPolynomial (PairVar n) R), hsub_mem⟩ + q • B f := by ext; simp
            rw [hadd]; exact Submodule.add_mem _ hsub_span
              (Submodule.smul_mem _ q (Submodule.subset_span ⟨f, rfl⟩))
      exact hmain (F.supDegree toLex) F hF rfl

/-- **Lexicographic leading-term bijectivity criterion**: a linear map `Φ : M →ₗ[R]
bihomogSymmSubmodule R n a` out of a free module with basis `b` indexed by `eIdx : ι ≃ {f //
Monotone f}` is bijective whenever every basis image has unit leading coefficient and leading
monomial `monomOfTuple n a f`. -/
theorem bijective_of_basis_bihomogSymm {R ι M : Type*} [CommRing R]
    [AddCommMonoid M] [Module R M] (n a : ℕ)
    (b : Module.Basis ι R M) (eIdx : ι ≃ { f : Fin n → Fin (a + 1) // Monotone f })
    (Φ : M →ₗ[R] bihomogSymmSubmodule R n a)
    (hunit : ∀ f, IsUnit ((Φ (b (eIdx.symm f)) : MvPolynomial (PairVar n) R).leadingCoeff toLex))
    (hdeg : ∀ f [Nontrivial R],
      (Φ (b (eIdx.symm f)) : MvPolynomial (PairVar n) R).supDegree toLex =
        toLex (monomOfTuple n a f.1)) :
    Function.Bijective Φ := by
  let B_basis := bihomogSymmBasis R n a (fun f ↦ Φ (b (eIdx.symm f))) hunit hdeg
  have heq : Φ = (b.equiv B_basis eIdx : M →ₗ[R] bihomogSymmSubmodule R n a) := by
    refine b.ext fun s ↦ ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]; simp [B_basis, bihomogSymmBasis]
  rw [heq]; exact (b.equiv B_basis eIdx).bijective

end BihomogeneousPolynomials

/-! ### 2. Equivariant Realization of `(S^n(S^a(R^2)^*))^*` as Bihomogeneous Polynomials -/

section BihomogSymmIsomorphism

private theorem card_filter_lt_eq (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun t : Fin m ↦ t.1 < k).card = k := by
  have himg : (Finset.univ.filter fun t : Fin m ↦ t.1 < k) =
      Finset.univ.image (Fin.castLE hk) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.2⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

/-- Polynomial realization `Sym[R]^a (Fin 2 → R) →ₗ[R] MvPolynomial (PairVar n) R` into the
`r`-th pair `(X_{r, 0}, X_{r, 1})`. -/
noncomputable def symToPolyPair (R : Type) [CommRing R] (a n : ℕ) (r : Fin n) :
    Sym[R]^a(Fin 2 → R) →ₗ[R] MvPolynomial (PairVar n) R :=
  let ℓ : (Fin 2 → R) →ₗ[R] MvPolynomial (PairVar n) R :=
    (Pi.basisFun R (Fin 2)).constr R fun j ↦ pairX n r j
  SymmetricPower.lift
    ((MultilinearMap.mkPiAlgebra R (Fin a) (MvPolynomial (PairVar n) R)).compLinearMap
      fun _ ↦ ℓ)
    fun σ ↦ MultilinearMap.ext fun v ↦ by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
      exact _root_.Equiv.prod_comp σ fun t ↦ ℓ (v t)

/-- Evaluation of `symToPolyPair` on a pure symmetric tensor. -/
theorem symToPolyPair_tprod {R : Type} [CommRing R] (a n : ℕ) (r : Fin n)
    (v : Fin a → Fin 2 → R) :
    symToPolyPair R a n r (⨂ₛ[R] t, v t) =
      ∏ t : Fin a, (v t 0 • pairX n r 0 + v t 1 • pairX n r 1) := by
  rw [symToPolyPair, SymmetricPower.lift_tprod]
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, Fin.sum_univ_two]
  rfl

/-- Evaluation of `symToPolyPair` on the canonical basis vector `symFinTwoBasis R a k`. -/
theorem symToPolyPair_symFinTwoBasis {R : Type} [CommRing R] (a n : ℕ) (r : Fin n)
    (k : Fin (a + 1)) :
    symToPolyPair R a n r (symFinTwoBasis R a k) =
      pairX n r 0 ^ (a - k.1) * pairX n r 1 ^ k.1 := by
  rw [symFinTwoBasis_apply, symToPolyPair_tprod]
  have hterm : ∀ t : Fin a,
      Pi.basisFun R (Fin 2) (if t.1 < a - k.1 then (0 : Fin 2) else 1) 0 •
          (pairX n r 0 : MvPolynomial (PairVar n) R) +
        Pi.basisFun R (Fin 2) (if t.1 < a - k.1 then (0 : Fin 2) else 1) 1 •
          (pairX n r 1 : MvPolynomial (PairVar n) R) =
      if t.1 < a - k.1 then pairX n r 0 else pairX n r 1 := fun t ↦ by
    split_ifs
    · rw [show Pi.basisFun R (Fin 2) 0 0 = (1 : R) by simp,
        show Pi.basisFun R (Fin 2) 0 1 = (0 : R) by simp, one_smul, zero_smul, add_zero]
    · rw [show Pi.basisFun R (Fin 2) 1 0 = (0 : R) by simp,
        show Pi.basisFun R (Fin 2) 1 1 = (1 : R) by simp, zero_smul, one_smul, zero_add]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
  have h1 : (Finset.univ.filter fun t : Fin a ↦ t.1 < a - k.1).card = a - k.1 :=
    card_filter_lt_eq a (a - k.1) (Nat.sub_le a k.1)
  have h2 : (Finset.univ.filter fun t : Fin a ↦ ¬ t.1 < a - k.1).card = k.1 := by
    have hcomp : (Finset.univ.filter fun t : Fin a ↦ ¬ t.1 < a - k.1) =
        Finset.univ \ (Finset.univ.filter fun t : Fin a ↦ t.1 < a - k.1) := by ext t; simp
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_fin, h1]; omega
  rw [h1, h2]

/-- `symToPolyPair` intertwines `ρ.symmetricPower a` with `mvPolyPairAction`. -/
theorem symToPolyPair_equivariant {R : Type} {G : Type*} [CommRing R] [Monoid G]
    (ρ : Representation R G (Fin 2 → R)) (a n : ℕ) (r : Fin n) (g : G)
    (u : Sym[R]^a(Fin 2 → R)) :
    symToPolyPair R a n r ((ρ.symmetricPower a g) u) =
      mvPolyPairAction R n (ρ g) (symToPolyPair R a n r u) := by
  change (symToPolyPair R a n r ∘ₗ (ρ.symmetricPower a g)) u =
    ((mvPolyPairAction R n (ρ g)).toLinearMap ∘ₗ symToPolyPair R a n r) u
  congr 1; refine LinearMap.ext_on (SymmetricPower.span_tprod_eq_top R (Fin a) (Fin 2 → R)) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    symmetricPower_apply_tprod, symToPolyPair_tprod, map_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  simp only [map_add, map_smul, mvPolyPairAction_pairX, Fin.sum_univ_two]
  have hv : v t = v t 0 • Pi.basisFun R (Fin 2) 0 + v t 1 • Pi.basisFun R (Fin 2) 1 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_add,
    mul_smul]
  abel

private noncomputable def dualSymDualToBihomogLinear (R : Type) [CommRing R] (n a : ℕ) :
    Module.Dual R (Sym[R]^n(Module.Dual R (Sym[R]^a(Fin 2 → R)))) →ₗ[R]
      bihomogSymmSubmodule R n a where
  toFun Ψ :=
    ⟨∑ f : Fin n → Fin (a + 1),
      Ψ (⨂ₛ[R] r : Fin n, dualSymFinTwoBasis R a (f r)) •
        ∏ r : Fin n, symToPolyPair R a n r (symFinTwoBasis R a (f r)),
      by
        refine hasPairDeg_sum n _ Finset.univ _ fun f _ ↦ hasPairDeg_smul n _ _ ?_
        have h1 : (fun _ : Fin n ↦ a) = ∑ r : Fin n, Pi.single r a := by ext r; simp
        rw [h1]
        refine hasPairDeg_prod n (fun r ↦ Pi.single r a) Finset.univ _ fun r _ ↦ ?_
        rw [symToPolyPair_symFinTwoBasis]
        have hsing : (Pi.single r a : Fin n → ℕ) =
            (a - (f r).1) • Pi.single r 1 + (f r).1 • Pi.single r 1 := by
          ext s; by_cases hrs : s = r <;> simp [hrs]; omega
        rw [hsing]
        exact hasPairDeg_mul n _ _ (hasPairDeg_pow n _ (hasPairDeg_pairX n r 0) _)
          (hasPairDeg_pow n _ (hasPairDeg_pairX n r 1) _),
      by
        intro σ; rw [map_sum]
        refine Finset.sum_equiv (_root_.Equiv.arrowCongr σ (_root_.Equiv.refl (Fin (a + 1))))
          (fun _ ↦ by simp) fun f _ ↦ ?_
        rw [map_smul, map_prod]; congr 1
        · congr 1
          exact (SymmetricPower.tprod_equiv σ.symm fun r ↦ dualSymFinTwoBasis R a (f r)).symm
        · refine Finset.prod_equiv σ (fun _ ↦ by simp) fun r _ ↦ ?_
          simp [symToPolyPair_symFinTwoBasis, pairX]⟩
  map_add' _ _ := by ext : 1; simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext : 1; simp [smul_smul, Finset.smul_sum]

private theorem dualSymDualToBihomogLinear_coeff (R : Type) [CommRing R] (n a : ℕ)
    (Ψ : Module.Dual R (Sym[R]^n(Module.Dual R (Sym[R]^a(Fin 2 → R)))))
    (f : Fin n → Fin (a + 1)) :
    (dualSymDualToBihomogLinear R n a Ψ : MvPolynomial (PairVar n) R).coeff
        (monomOfTuple n a f) =
      Ψ (⨂ₛ[R] r : Fin n, dualSymFinTwoBasis R a (f r)) := by
  classical
  have hmon : ∀ g : Fin n → Fin (a + 1),
      (∏ r : Fin n, symToPolyPair R a n r (symFinTwoBasis R a (g r))) =
        MvPolynomial.monomial (monomOfTuple n a g) (1 : R) := fun g ↦ by
    simp_rw [symToPolyPair_symFinTwoBasis, pairX, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, mvPoly_prod_monomial, Finset.prod_const_one,
      monomOfTuple]
  simp only [dualSymDualToBihomogLinear, LinearMap.coe_mk, AddHom.coe_mk, hmon,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hgf; exact ite_eq_right fun h ↦ (hgf (monomOfTuple_injective n a h)).elim
  · intro hf; exact absurd (Finset.mem_univ f) hf

private theorem sym_ofFn_eq_iff_perm {α : Type*} {n : ℕ} (g f : Fin n → α) :
    Sym.ofFn g = Sym.ofFn f → ∃ σ : _root_.Equiv.Perm (Fin n), g = f ∘ σ.symm := fun hg ↦ by
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hg.symm
  exact ⟨σ.symm, hσ.symm⟩

private theorem dualSymDualToBihomogLinear_bijective (R : Type) [CommRing R] (n a : ℕ) :
    Function.Bijective (dualSymDualToBihomogLinear R n a) := by
  classical
  let b := (dualSymFinTwoBasis R a).symmetricPower n
  constructor
  · intro Ψ₁ Ψ₂ h; refine LinearMap.ext fun x ↦ ?_; rw [← b.sum_repr x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
    rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn, map_smul, map_smul,
      ← dualSymDualToBihomogLinear_coeff R n a Ψ₁ f,
      ← dualSymDualToBihomogLinear_coeff R n a Ψ₂ f, h]
  · rintro ⟨F, hF⟩
    let val : Sym (Fin (a + 1)) n → R := fun s ↦
      F.coeff (monomOfTuple n a (Classical.choose (Sym.ofFn_surjective s)))
    have hval : ∀ f : Fin n → Fin (a + 1),
        val (Sym.ofFn f) = F.coeff (monomOfTuple n a f) := by
      intro f; let g := Classical.choose (Sym.ofFn_surjective (Sym.ofFn f))
      have hg : Sym.ofFn g = Sym.ofFn f :=
        Classical.choose_spec (Sym.ofFn_surjective (Sym.ofFn f))
      obtain ⟨σ, hg_eq⟩ := sym_ofFn_eq_iff_perm g f hg
      have hren := MvPolynomial.coeff_rename_mapDomain (pairPerm n σ) (pairPerm n σ).injective F
        (monomOfTuple n a f)
      rw [hF.2 σ, monomOfTuple_comp_perm] at hren
      dsimp only [val]
      rw [show Classical.choose (Sym.ofFn_surjective (Sym.ofFn f)) = g from rfl, hg_eq, hren]
    refine ⟨b.constr R val, Subtype.ext ?_⟩
    have hcoeff_eq : ∀ f : Fin n → Fin (a + 1),
        (dualSymDualToBihomogLinear R n a (b.constr R val) :
          MvPolynomial (PairVar n) R).coeff (monomOfTuple n a f) =
        F.coeff (monomOfTuple n a f) := fun f ↦ by
      rw [dualSymDualToBihomogLinear_coeff, ← SymmetricPower.tprodOfSym_ofFn,
        ← Module.Basis.symmetricPower_apply, b.constr_basis, hval f]
    ext m; by_cases hm : m ∈ F.support
    · obtain ⟨f, rfl⟩ : ∃ f, m = monomOfTuple n a f :=
        ⟨_, eq_monomOfTuple_of_hasPairDeg n a m (hF.1 m hm)⟩
      exact hcoeff_eq f
    · have hmF : F.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      rw [hmF]; by_cases hex : ∃ f, m = monomOfTuple n a f
      · obtain ⟨f, rfl⟩ := hex; rw [hcoeff_eq f, hmF]
      · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hex
          ⟨_, eq_monomOfTuple_of_hasPairDeg n a m
            ((dualSymDualToBihomogLinear R n a (b.constr R val)).2.1 m hmem)⟩

private theorem dualSymDualToBihomogLinear_coe (R : Type) [CommRing R] (n a : ℕ)
    (Ψ : Module.Dual R (Sym[R]^n(Module.Dual R (Sym[R]^a(Fin 2 → R))))) :
    (dualSymDualToBihomogLinear R n a Ψ : MvPolynomial (PairVar n) R) =
      ∑ f : Fin n → Fin (a + 1),
        Ψ (⨂ₛ[R] r : Fin n, dualSymFinTwoBasis R a (f r)) •
          ∏ r : Fin n, symToPolyPair R a n r (symFinTwoBasis R a (f r)) :=
  rfl

/-- Equivariant identification of `((ρ.symmetricPower a).dual.symmetricPower n).dual` with the
bihomogeneous symmetric polynomial representation `bihomogSymmRep ρ n a`. -/
noncomputable def dualSymDualToBihomogEquiv {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (n a : ℕ) :
    ((ρ.symmetricPower a).dual.symmetricPower n).dual.Equiv (bihomogSymmRep ρ n a) := by
  refine .mk (LinearEquiv.ofBijective (dualSymDualToBihomogLinear R n a)
    (dualSymDualToBihomogLinear_bijective R n a)) fun g ↦ ?_
  refine LinearMap.ext fun Ψ ↦ Subtype.ext ?_
  change (dualSymDualToBihomogLinear R n a (((ρ.symmetricPower a).dual.symmetricPower n).dual g Ψ) :
      MvPolynomial (PairVar n) R) =
    mvPolyPairAction R n (ρ g) (dualSymDualToBihomogLinear R n a Ψ : MvPolynomial (PairVar n) R)
  rw [dualSymDualToBihomogLinear_coe, dualSymDualToBihomogLinear_coe, map_sum]
  let e := symFinTwoBasis R a; let eDual := dualSymFinTwoBasis R a
  have hdual_exp : ∀ (k : Fin (a + 1)),
      ((ρ.symmetricPower a).dual g⁻¹) (eDual k) =
        ∑ j : Fin (a + 1), (eDual k ((ρ.symmetricPower a g) (e j))) • eDual j := fun k ↦ by
    refine e.ext fun j ↦ ?_
    simp [dual_apply, Module.Dual.transpose_apply, eDual, e, Finset.sum_ite_eq']
  have hleft : (∑ f : Fin n → Fin (a + 1),
      (((ρ.symmetricPower a).dual.symmetricPower n).dual g Ψ) (⨂ₛ[R] r : Fin n, eDual (f r)) •
        ∏ r : Fin n, symToPolyPair R a n r (e (f r))) =
      ∑ f : Fin n → Fin (a + 1),
        (∑ h : Fin n → Fin (a + 1),
          ((∏ r : Fin n, eDual (f r) ((ρ.symmetricPower a g) (e (h r)))) *
            Ψ (⨂ₛ[R] r : Fin n, eDual (h r))) •
          ∏ r : Fin n, symToPolyPair R a n r (e (f r))) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, symmetricPower_apply_tprod]
    simp_rw [hdual_exp]
    rw [(SymmetricPower.tprod R).map_sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [(SymmetricPower.tprod R).map_smul_univ, map_smul, smul_eq_mul]
    simp only [RingHom.id_apply]
  rw [hleft, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hrhs : Ψ (⨂ₛ[R] r : Fin n, eDual (h r)) •
      mvPolyPairAction R n (ρ g) (∏ r : Fin n, symToPolyPair R a n r (e (h r))) =
      ∑ f : Fin n → Fin (a + 1),
        ((∏ r : Fin n, eDual (f r) ((ρ.symmetricPower a g) (e (h r)))) *
          Ψ (⨂ₛ[R] r : Fin n, eDual (h r))) •
        ∏ r : Fin n, symToPolyPair R a n r (e (f r)) := by
    rw [map_prod]
    have hprod_id :
        (∏ r : Fin n, mvPolyPairAction R n (ρ g) (symToPolyPair R a n r (e (h r)))) =
        ∏ r : Fin n, ∑ k : Fin (a + 1),
          eDual k ((ρ.symmetricPower a g) (e (h r))) • symToPolyPair R a n r (e k) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← symToPolyPair_equivariant]
      conv_lhs => rw [← e.sum_repr ((ρ.symmetricPower a g) (e (h r)))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]; congr 1
      exact (Module.Basis.dualBasis_apply e k _).symm
    rw [hprod_id, Fintype.prod_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; simp_rw [Finset.prod_smul, smul_smul, mul_comm]
  rw [map_smul]; exact hrhs.symm

end BihomogSymmIsomorphism

/-! ### 3. Characteristic-Free Modular Hermite Reciprocity -/

section HermiteReciprocity

private noncomputable def cauchyCoeff (R : Type) [CommRing R] (i : ℕ) (k : Fin (i + 1)) :
    MvPolynomial (PairVar i) R :=
  (-1 : R) ^ k.1 • ∑ T ∈ Finset.univ.powersetCard k.1,
    (∏ r ∈ T, pairX i r 0) * (∏ r ∈ Finset.univ \ T, pairX i r 1)

private theorem hasPairDeg_cauchyCoeff (R : Type) [CommRing R] (i : ℕ) (k : Fin (i + 1)) :
    HasPairDeg i (fun _ ↦ 1) (cauchyCoeff R i k) := by
  refine hasPairDeg_smul i _ _ (hasPairDeg_sum i _ _ _ fun T _ ↦ ?_)
  have h1 : (fun _ : Fin i ↦ 1) =
      (∑ r ∈ T, Pi.single r 1) + (∑ r ∈ Finset.univ \ T, Pi.single r 1) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ T)]
    ext r; simp
  rw [h1]; exact hasPairDeg_mul i _ _
    (hasPairDeg_prod i (fun r ↦ Pi.single r 1) T _ fun r _ ↦ hasPairDeg_pairX i r 0)
    (hasPairDeg_prod i (fun r ↦ Pi.single r 1) (Finset.univ \ T) _ fun r _ ↦
      hasPairDeg_pairX i r 1)

private theorem cauchyCoeff_rename_perm (R : Type) [CommRing R] (i : ℕ) (k : Fin (i + 1))
    (σ : _root_.Equiv.Perm (Fin i)) :
    MvPolynomial.rename (pairPerm i σ) (cauchyCoeff R i k) = cauchyCoeff R i k := by
  rw [cauchyCoeff, map_smul, map_sum]; congr 1
  refine Finset.sum_bij (fun T _ ↦ T.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT; exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hT).2]⟩
  · intro T₁ _ T₂ _ h; exact Finset.map_injective σ.toEmbedding h
  · intro U hU
    refine ⟨U.map σ.symm.toEmbedding, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hU).2]⟩, ?_⟩
    ext r; simp
  · intro T _
    have hmap_sdiff : (Finset.univ \ T).map σ.toEmbedding =
        Finset.univ \ T.map σ.toEmbedding := by
      ext r; simp
    rw [map_mul, map_prod, map_prod]
    have hp0 : (∏ x ∈ T, MvPolynomial.rename (pairPerm i σ) (pairX i x 0 : MvPolynomial _ R)) =
        ∏ r ∈ T.map σ.toEmbedding, pairX i r 0 := by
      rw [Finset.prod_map]; refine Finset.prod_congr rfl fun r _ ↦ ?_; simp [pairX]
    have hp1 : (∏ x ∈ Finset.univ \ T,
          MvPolynomial.rename (pairPerm i σ) (pairX i x 1 : MvPolynomial _ R)) =
        ∏ r ∈ Finset.univ \ T.map σ.toEmbedding, pairX i r 1 := by
      rw [← hmap_sdiff, Finset.prod_map]; refine Finset.prod_congr rfl fun r _ ↦ ?_; simp [pairX]
    rw [hp0, hp1]

private noncomputable def hermiteLinear (R : Type) [CommRing R] (i : ℕ) :
    Module.Dual R (Sym[R]^i(Fin 2 → R)) →ₗ[R] MvPolynomial (PairVar i) R where
  toFun φ := ∑ k : Fin (i + 1), φ (symFinTwoBasis R i k) • cauchyCoeff R i k
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [smul_smul, Finset.smul_sum]

private noncomputable def jointPairAction (R : Type) [CommRing R] (i : ℕ)
    (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) :
    MvPolynomial (Fin 2 ⊕ PairVar i) R →ₐ[R] MvPolynomial (Fin 2 ⊕ PairVar i) R :=
  MvPolynomial.aeval fun s : Fin 2 ⊕ PairVar i ↦ match s with
    | Sum.inl j => ∑ k : Fin 2, f (Pi.basisFun R (Fin 2) j) k • MvPolynomial.X (Sum.inl k)
    | Sum.inr p => ∑ k : Fin 2, f (Pi.basisFun R (Fin 2) (ofLex p).2) k •
        MvPolynomial.X (Sum.inr (toLex ((ofLex p).1, k)))

private theorem jointPairAction_det_factor (R : Type) [CommRing R] (i : ℕ)
    (f : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) (r : Fin i) :
    jointPairAction R i f
        (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr (toLex (r, 1))) -
          MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr (toLex (r, 0)))) =
      LinearMap.det f •
        (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr (toLex (r, 1))) -
          MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr (toLex (r, 0)))) := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun R (Fin 2)), Matrix.det_fin_two]
  simp only [jointPairAction, map_sub, map_mul, MvPolynomial.aeval_X, ofLex_toLex,
    Fin.sum_univ_two, LinearMap.toMatrix_apply, Pi.basisFun_repr, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  ring

private noncomputable def contractInl (R : Type) [CommRing R] (i : ℕ)
    (φ : Module.Dual R (Sym[R]^i(Fin 2 → R))) :
    MvPolynomial (Fin 2 ⊕ PairVar i) R →ₗ[R] MvPolynomial (PairVar i) R :=
  (MvPolynomial.basisMonomials (Fin 2 ⊕ PairVar i) R).constr R fun m ↦
    if h : m (Sum.inl 0) + m (Sum.inl 1) = i then
      φ (symFinTwoBasis R i ⟨m (Sum.inl 1), by omega⟩) •
        MvPolynomial.monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) 1
    else 0

private theorem contractInl_inl_mul_inr (R : Type) [CommRing R] (i : ℕ)
    (φ : Module.Dual R (Sym[R]^i(Fin 2 → R)))
    (u : Sym[R]^i(Fin 2 → R)) (Q : MvPolynomial (PairVar i) R) :
    contractInl R i φ (MvPolynomial.rename (fun p : PairVar 1 ↦ Sum.inl (ofLex p).2)
        (symToPolyPair R i 1 0 u) * MvPolynomial.rename Sum.inr Q) = φ u • Q := by
  classical
  have hbasis : ∀ (k : Fin (i + 1)) (m₂ : PairVar i →₀ ℕ),
      contractInl R i φ
          (MvPolynomial.rename (fun p : PairVar 1 ↦ Sum.inl (ofLex p).2)
              (symToPolyPair R i 1 0 (symFinTwoBasis R i k)) *
            MvPolynomial.rename Sum.inr (MvPolynomial.monomial m₂ (1 : R))) =
        φ (symFinTwoBasis R i k) • MvPolynomial.monomial m₂ (1 : R) := by
    intro k m₂
    rw [symToPolyPair_symFinTwoBasis]; simp_rw [pairX, MvPolynomial.X_pow_eq_monomial]
    rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.rename_monomial,
      MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    let emb : PairVar 1 → Fin 2 ⊕ PairVar i := fun p ↦ Sum.inl (ofLex p).2
    have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦ by
      obtain ⟨⟨r₁, j₁⟩, rfl⟩ := (toLex : Fin 1 × Fin 2 ≃ PairVar 1).surjective p₁
      obtain ⟨⟨r₂, j₂⟩, rfl⟩ := (toLex : Fin 1 × Fin 2 ≃ PairVar 1).surjective p₂
      obtain rfl := Subsingleton.elim r₁ r₂; obtain rfl := Sum.inl.inj h; rfl
    let m : (Fin 2 ⊕ PairVar i) →₀ ℕ :=
      (Finsupp.single (toLex ((0 : Fin 1), (0 : Fin 2))) (i - k.1) +
        Finsupp.single (toLex ((0 : Fin 1), (1 : Fin 2))) k.1).mapDomain emb +
      m₂.mapDomain Sum.inr
    have hbasis_m : MvPolynomial.monomial m (1 : R) =
        MvPolynomial.basisMonomials (Fin 2 ⊕ PairVar i) R m := by
      rw [MvPolynomial.coe_basisMonomials]
    change contractInl R i φ (MvPolynomial.monomial m (1 : R)) = _
    rw [hbasis_m, contractInl, Module.Basis.constr_basis]
    have hnot : ∀ j : Fin 2, (Sum.inl j : Fin 2 ⊕ PairVar i) ∉ Set.range Sum.inr := by
      rintro j ⟨_, h⟩; exact Sum.inr_ne_inl h
    have hm0 : m (Sum.inl 0) = i - k.1 := by
      dsimp only [m]; rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (hnot 0),
        add_zero,
        show (Sum.inl 0 : Fin 2 ⊕ PairVar i) = emb (toLex ((0 : Fin 1), (0 : Fin 2))) from rfl,
        Finsupp.mapDomain_apply_of_injective hemb_inj, Finsupp.add_apply]; simp
    have hm1 : m (Sum.inl 1) = k.1 := by
      dsimp only [m]; rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (hnot 1),
        add_zero,
        show (Sum.inl 1 : Fin 2 ⊕ PairVar i) = emb (toLex ((0 : Fin 1), (1 : Fin 2))) from rfl,
        Finsupp.mapDomain_apply_of_injective hemb_inj, Finsupp.add_apply]; simp
    have hsum : m (Sum.inl 0) + m (Sum.inl 1) = i := by rw [hm0, hm1]; omega
    rw [dite_eq_left hsum]
    have hcomap : m.comapDomain Sum.inr Sum.inr_injective.injOn = m₂ := by
      ext p; have hnotin : (Sum.inr p : Fin 2 ⊕ PairVar i) ∉ Set.range emb := by
        rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      rw [Finsupp.comapDomain_apply]; dsimp only [m]
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnotin, zero_add,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
    rw [hcomap, show (⟨m (Sum.inl 1), by omega⟩ : Fin (i + 1)) = k from Fin.ext hm1]
  rw [← (symFinTwoBasis R i).sum_repr u]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, Finset.mul_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  have hmon_smul : MvPolynomial.monomial m₂ (Q.coeff m₂) =
      Q.coeff m₂ • MvPolynomial.monomial m₂ (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon_smul, map_smul, mul_smul_comm, map_smul, hbasis k m₂, smul_smul, smul_smul, smul_smul]
  congr 1; ring

private theorem cauchyProd_eq_sum (R : Type) [CommRing R] (i : ℕ) :
    (∏ r : Fin i, (MvPolynomial.X (Sum.inl 0 : Fin 2 ⊕ PairVar i) *
        MvPolynomial.X (Sum.inr (toLex (r, 1))) -
      MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr (toLex (r, 0))))) =
      ∑ k : Fin (i + 1),
        MvPolynomial.rename (fun p : PairVar 1 ↦ Sum.inl (ofLex p).2)
            (symToPolyPair R i 1 0 (symFinTwoBasis R i k)) *
          MvPolynomial.rename Sum.inr (cauchyCoeff R i k) := by
  classical
  have hsub : ∀ r : Fin i,
      (MvPolynomial.X (Sum.inl 0 : Fin 2 ⊕ PairVar i) *
          MvPolynomial.X (Sum.inr (toLex (r, 1))) -
        MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr (toLex (r, 0))) :
          MvPolynomial (Fin 2 ⊕ PairVar i) R) =
      (-MvPolynomial.X (Sum.inl 1)) * MvPolynomial.X (Sum.inr (toLex (r, 0))) +
        MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr (toLex (r, 1))) := fun r ↦ by
    rw [sub_eq_add_neg, add_comm, neg_mul]
  simp_rw [hsub, Finset.prod_add, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.range (i + 1)) ↦
      (⟨k, Finset.mem_range.mp hk⟩ : Fin (i + 1))) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2, Fin.ext rfl⟩)
    fun k hk ↦ ?_
  rw [symToPolyPair_symFinTwoBasis, cauchyCoeff, map_smul, map_sum, mul_smul_comm, Finset.mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  obtain ⟨_, hTcard⟩ := Finset.mem_powersetCard.mp hT
  have hTc : (Finset.univ \ T).card = i - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_fin, hTcard]
  have h1 : (∏ r ∈ T, ((-MvPolynomial.X (Sum.inl 1 : Fin 2 ⊕ PairVar i)) *
      MvPolynomial.X (Sum.inr (toLex (r, 0))))) =
      (-1 : R) ^ k • ((MvPolynomial.X (Sum.inl 1 : Fin 2 ⊕ PairVar i) :
          MvPolynomial (Fin 2 ⊕ PairVar i) R) ^ k *
        ∏ r ∈ T, MvPolynomial.X (Sum.inr (toLex (r, 0)))) := by
    have hmul : ∀ r : Fin i, ((-MvPolynomial.X (Sum.inl 1 : Fin 2 ⊕ PairVar i)) *
        MvPolynomial.X (Sum.inr (toLex (r, 0)))) =
        (-1 : R) • ((MvPolynomial.X (Sum.inl 1 : Fin 2 ⊕ PairVar i) :
          MvPolynomial (Fin 2 ⊕ PairVar i) R) * MvPolynomial.X (Sum.inr (toLex (r, 0)))) :=
      fun r ↦ by simp [neg_mul]
    simp_rw [hmul, Finset.prod_smul, Finset.prod_mul_distrib, Finset.prod_const, hTcard]
  have h2 : (∏ r ∈ Finset.univ \ T, (MvPolynomial.X (Sum.inl 0 : Fin 2 ⊕ PairVar i) *
      MvPolynomial.X (Sum.inr (toLex (r, 1))))) =
      (MvPolynomial.X (Sum.inl 0 : Fin 2 ⊕ PairVar i) :
          MvPolynomial (Fin 2 ⊕ PairVar i) R) ^ (i - k) *
        ∏ r ∈ Finset.univ \ T, MvPolynomial.X (Sum.inr (toLex (r, 1))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hTc]
  rw [h1, h2]
  simp only [pairX, map_mul, map_pow, map_prod, MvPolynomial.rename_X,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, ofLex_toLex]
  ac_rfl

private theorem hermiteLinear_equivariant {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo)
    (i : ℕ) (g : G) (φ : Module.Dual R (Sym[R]^i(Fin 2 → R))) :
    mvPolyPairAction R i (ρ g) (hermiteLinear R i φ) =
      hermiteLinear R i (((ρ.symmetricPower i).dual g) φ) := by
  let emb : PairVar 1 → Fin 2 ⊕ PairVar i := fun p ↦ Sum.inl (ofLex p).2
  have hinl : ∀ (h : G) (P : MvPolynomial (PairVar 1) R),
      jointPairAction R i (ρ h) (MvPolynomial.rename emb P) =
        MvPolynomial.rename emb (mvPolyPairAction R 1 (ρ h) P) := fun h P ↦ by
    change ((jointPairAction R i (ρ h)).comp (MvPolynomial.rename emb)) P =
      ((MvPolynomial.rename emb).comp (mvPolyPairAction R 1 (ρ h))) P
    congr 1; apply MvPolynomial.algHom_ext; intro p
    obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin 1 × Fin 2 ≃ PairVar 1).surjective p; fin_cases r
    change jointPairAction R i (ρ h) (MvPolynomial.rename emb (pairX 1 0 j)) =
      MvPolynomial.rename emb (mvPolyPairAction R 1 (ρ h) (pairX 1 0 j))
    rw [pairX_def, MvPolynomial.rename_X, jointPairAction, MvPolynomial.aeval_X,
      ← pairX_def, mvPolyPairAction_pairX, map_sum]
    simp only [emb, ofLex_toLex, pairX_def, map_smul, MvPolynomial.rename_X]
  have hinr : ∀ (h : G) (P : MvPolynomial (PairVar i) R),
      jointPairAction R i (ρ h) (MvPolynomial.rename Sum.inr P) =
        MvPolynomial.rename Sum.inr (mvPolyPairAction R i (ρ h) P) := fun h P ↦ by
    change ((jointPairAction R i (ρ h)).comp (MvPolynomial.rename Sum.inr)) P =
      ((MvPolynomial.rename Sum.inr).comp (mvPolyPairAction R i (ρ h))) P
    congr 1; apply MvPolynomial.algHom_ext; intro p
    obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin i × Fin 2 ≃ PairVar i).surjective p
    change jointPairAction R i (ρ h) (MvPolynomial.rename Sum.inr (pairX i r j)) =
      MvPolynomial.rename Sum.inr (mvPolyPairAction R i (ρ h) (pairX i r j))
    rw [pairX_def, MvPolynomial.rename_X, jointPairAction, MvPolynomial.aeval_X,
      ← pairX_def, mvPolyPairAction_pairX, map_sum]
    simp only [ofLex_toLex, pairX_def, map_smul, MvPolynomial.rename_X]
  have hinv : jointPairAction R i (ρ g⁻¹)
      (∏ r : Fin i, (MvPolynomial.X (Sum.inl 0 : Fin 2 ⊕ PairVar i) *
          MvPolynomial.X (Sum.inr (toLex (r, 1))) -
        MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr (toLex (r, 0))))) =
      ∏ r : Fin i, (MvPolynomial.X (Sum.inl 0 : Fin 2 ⊕ PairVar i) *
          MvPolynomial.X (Sum.inr (toLex (r, 1))) -
        MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr (toLex (r, 0)))) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [jointPairAction_det_factor, hρ g⁻¹, one_smul]
  have happ := congrArg (contractInl R i φ) hinv; rw [cauchyProd_eq_sum] at happ
  have hL : contractInl R i φ (jointPairAction R i (ρ g⁻¹)
      (∑ k : Fin (i + 1), MvPolynomial.rename emb (symToPolyPair R i 1 0 (symFinTwoBasis R i k)) *
        MvPolynomial.rename Sum.inr (cauchyCoeff R i k))) =
      mvPolyPairAction R i (ρ g⁻¹) (hermiteLinear R i (((ρ.symmetricPower i).dual g) φ)) := by
    rw [map_sum, map_sum]; dsimp [hermiteLinear]; rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hinl, hinr, ← symToPolyPair_equivariant, contractInl_inl_mul_inr, map_smul]; rfl
  have hR : contractInl R i φ (∑ k : Fin (i + 1),
      MvPolynomial.rename emb (symToPolyPair R i 1 0 (symFinTwoBasis R i k)) *
        MvPolynomial.rename Sum.inr (cauchyCoeff R i k)) = hermiteLinear R i φ := by
    rw [map_sum]; dsimp [hermiteLinear]
    exact Finset.sum_congr rfl fun k _ ↦ contractInl_inl_mul_inr R i φ _ _
  have heq : mvPolyPairAction R i (ρ g⁻¹) (hermiteLinear R i (((ρ.symmetricPower i).dual g) φ)) =
      hermiteLinear R i φ := hL.symm.trans (happ.trans hR)
  have hact_inv : mvPolyPairAction R i (ρ g)
      (mvPolyPairAction R i (ρ g⁻¹) (hermiteLinear R i (((ρ.symmetricPower i).dual g) φ))) =
      hermiteLinear R i (((ρ.symmetricPower i).dual g) φ) := by
    change ((mvPolyPairAction R i (ρ g)).comp (mvPolyPairAction R i (ρ g⁻¹))) _ = _
    rw [mvPolyPairAction_comp, show ρ g ∘ₗ ρ g⁻¹ = ρ g * ρ g⁻¹ from rfl, ← map_mul,
      mul_inv_cancel, map_one, show (1 : Module.End R _) = LinearMap.id from rfl,
      mvPolyPairAction_id]; rfl
  rw [← heq, hact_inv]

private theorem card_filter_le_lt_iff {i : ℕ} (f : Fin i → ℕ) (hf : Monotone f)
    (r : Fin i) (t : ℕ) :
    (Finset.univ.filter fun r' : Fin i ↦ f r' ≤ t).card ≤ r.1 ↔ t < f r := by
  constructor
  · intro hle; by_contra! hge
    have hsub : (Finset.univ.filter fun r' : Fin i ↦ r'.1 < r.1 + 1) ⊆
        (Finset.univ.filter fun r' : Fin i ↦ f r' ≤ t) := fun r' hr' ↦ by
      rw [Finset.mem_filter] at hr' ⊢; exact ⟨Finset.mem_univ _, le_trans (hf (by omega)) hge⟩
    have := (card_filter_lt_eq i (r.1 + 1) r.2).symm.trans_le (Finset.card_le_card hsub); omega
  · intro hlt
    have hsub : (Finset.univ.filter fun r' : Fin i ↦ f r' ≤ t) ⊆
        (Finset.univ.filter fun r' : Fin i ↦ r'.1 < r.1) := fun r' hr' ↦ by
      rw [Finset.mem_filter] at hr' ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra! hge; have := hf hge; omega
    exact (Finset.card_le_card hsub).trans_eq (card_filter_lt_eq i r.1 (le_of_lt r.2))

private theorem card_filter_ofFn {α : Type*} {d : ℕ} (p : α → Prop) [DecidablePred p]
    (g : Fin d → α) :
    ((Sym.ofFn g : Multiset α).filter p).card = (Finset.univ.filter fun t ↦ p (g t)).card := by
  rw [Sym.coe_ofFn, Multiset.filter_coe, Multiset.coe_card, Finset.card_filter]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]; by_cases hp : p (g 0)
    · rw [List.filter_cons_of_pos (by simpa using hp), List.length_cons, ite_eq_left hp,
        ih (fun j ↦ g j.succ)]; omega
    · rw [List.filter_cons_of_neg (by simpa using hp), ite_eq_right hp, zero_add,
        ih (fun j ↦ g j.succ)]

private noncomputable def symEquivMonotone (i d : ℕ) :
    Sym (Fin (i + 1)) d ≃ { f : Fin i → Fin (d + 1) // Monotone f } where
  toFun s :=
    ⟨fun r ↦ ⟨(s.1.filter fun x : Fin (i + 1) ↦ x.1 ≤ r.1).card,
        Nat.lt_add_one_of_le ((Multiset.card_le_card (Multiset.filter_le _ s.1)).trans_eq s.2)⟩,
      fun _ _ hrs ↦ Multiset.card_le_card
        (Multiset.monotone_filter_right s.1 fun _ hx ↦ le_trans hx hrs)⟩
  invFun f := Sym.ofFn fun t : Fin d ↦
    ⟨(Finset.univ.filter fun r : Fin i ↦ (f.1 r).1 ≤ t.1).card,
      Nat.lt_add_one_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin i))⟩
  left_inv s := by
    obtain ⟨g, rfl⟩ := Sym.ofFn_surjective s
    let h : Fin d → Fin (i + 1) := fun t ↦
      ⟨(Finset.univ.filter fun r : Fin i ↦
          (Finset.univ.filter fun t' : Fin d ↦ (g t').1 ≤ r.1).card ≤ t.1).card,
        Nat.lt_add_one_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin i))⟩
    have hmono : Monotone fun r : Fin i ↦
        (Finset.univ.filter fun t' : Fin d ↦ (g t').1 ≤ r.1).card := fun _ _ hrs ↦
      Finset.card_le_card (Finset.monotone_filter_right Finset.univ fun _ _ hx ↦ le_trans hx hrs)
    have hle : ∀ k : ℕ, (Finset.univ.filter fun t : Fin d ↦ (h t).1 ≤ k).card =
        (Finset.univ.filter fun t : Fin d ↦ (g t).1 ≤ k).card := fun k ↦ by
      by_cases hk : k < i
      · simp_rw [h, card_filter_le_lt_iff _ hmono ⟨k, hk⟩]
        exact card_filter_lt_eq d _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin d))
      · rw [Finset.filter_true_of_mem fun t _ ↦ by have := (h t).2; omega,
          Finset.filter_true_of_mem fun t _ ↦ by have := (g t).2; omega]
    have hlt : ∀ k : ℕ, (Finset.univ.filter fun t : Fin d ↦ (h t).1 < k).card =
        (Finset.univ.filter fun t : Fin d ↦ (g t).1 < k).card := fun k ↦ by
      cases k with
      | zero => simp
      | succ k => simp_rw [Nat.lt_succ_iff]; exact hle k
    have hround : Sym.ofFn (fun t : Fin d ↦ (⟨(Finset.univ.filter fun r : Fin i ↦
        (((Sym.ofFn g : Multiset (Fin (i + 1))).filter
          fun x : Fin (i + 1) ↦ x.1 ≤ r.1).card) ≤ t.1).card,
      Nat.lt_add_one_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin i))⟩ :
        Fin (i + 1))) = Sym.ofFn h := by congr 1; ext t; dsimp [h]; simp_rw [card_filter_ofFn]
    change Sym.ofFn (fun t : Fin d ↦ (⟨(Finset.univ.filter fun r : Fin i ↦
        (((Sym.ofFn g : Multiset (Fin (i + 1))).filter
          fun x : Fin (i + 1) ↦ x.1 ≤ r.1).card) ≤ t.1).card,
      Nat.lt_add_one_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin i))⟩ :
        Fin (i + 1))) = Sym.ofFn g
    rw [hround]; apply Sym.coe_injective; ext a
    rw [Sym.count_coe_ofFn, Sym.count_coe_ofFn]
    have heq_sdiff : ∀ f' : Fin d → Fin (i + 1), (Finset.univ.filter fun t : Fin d ↦ f' t = a) =
        (Finset.univ.filter fun t : Fin d ↦ (f' t).1 ≤ a.1) \
        (Finset.univ.filter fun t : Fin d ↦ (f' t).1 < a.1) := fun f' ↦ by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Fin.ext_iff]; omega
    have hsub_sdiff : ∀ f' : Fin d → Fin (i + 1),
        (Finset.univ.filter fun t : Fin d ↦ (f' t).1 < a.1) ⊆
          (Finset.univ.filter fun t : Fin d ↦ (f' t).1 ≤ a.1) := fun f' t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
    rw [heq_sdiff h, heq_sdiff g, Finset.card_sdiff_of_subset (hsub_sdiff h),
      Finset.card_sdiff_of_subset (hsub_sdiff g), hle a.1, hlt a.1]
  right_inv f := by
    ext r; dsimp; rw [card_filter_ofFn]; simp_rw [card_filter_le_lt_iff _ f.2 r]
    exact card_filter_lt_eq d (f.1 r).1 (Nat.lt_succ_iff.mp (f.1 r).2)

private theorem symEquivMonotone_apply_ofFn (i d : ℕ) (g : Fin d → Fin (i + 1)) (r : Fin i) :
    ((symEquivMonotone i d (Sym.ofFn g)).1 r : ℕ) =
      (Finset.univ.filter fun t : Fin d ↦ (g t).1 ≤ r.1).card :=
  card_filter_ofFn (fun x : Fin (i + 1) ↦ x.1 ≤ r.1) g

private theorem cauchyCoeff_leading (R : Type) [CommRing R] (i : ℕ) (k : Fin (i + 1)) :
    (cauchyCoeff R i k).leadingCoeff toLex = (-1 : R) ^ k.1 ∧
      (∀ [Nontrivial R], (cauchyCoeff R i k).supDegree toLex =
        toLex (monomOfTuple i 1 (fun r : Fin i ↦ if r.1 < k.1 then 0 else 1))) := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact ⟨Subsingleton.elim _ _, fun [_] ↦ absurd (Subsingleton.elim (0 : R) 1) zero_ne_one⟩
  · let T₀ : Finset (Fin i) := Finset.univ.filter fun r : Fin i ↦ r.1 < k.1
    have hT₀_card : T₀.card = k.1 := card_filter_lt_eq i k.1 (Nat.lt_succ_iff.mp k.2)
    have hT₀_mem : T₀ ∈ Finset.univ.powersetCard k.1 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT₀_card⟩
    let term : Finset (Fin i) → MvPolynomial (PairVar i) R := fun T ↦
      (∏ r ∈ T, pairX i r 0) * (∏ r ∈ Finset.univ \ T, pairX i r 1)
    have hterm_mon : ∀ T ∈ Finset.univ.powersetCard k.1, term T = AddMonoidAlgebra.single
        (monomOfTuple i 1 (fun r : Fin i ↦ if r ∈ T then 0 else 1)) (1 : R) := fun T _ ↦ by
      have hsplit : term T = ∏ r : Fin i,
          (if r ∈ T then (pairX i r 0 : MvPolynomial (PairVar i) R) else pairX i r 1) := by
        dsimp [term]; rw [← Finset.prod_sdiff (Finset.subset_univ T)]; conv_lhs => rw [mul_comm]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun r hr ↦ by
            simp [(Finset.mem_sdiff.mp hr).2])
          (Finset.prod_congr rfl fun r hr ↦ by simp [hr])
      have hprod : (∏ r : Fin i, (if r ∈ T then (pairX i r 0 : MvPolynomial (PairVar i) R)
          else pairX i r 1)) = ∏ r : Fin i, ((pairX i r 0 : MvPolynomial (PairVar i) R) ^
            (1 - ((if r ∈ T then (0 : Fin 2) else 1) : ℕ)) *
          pairX i r 1 ^ ((if r ∈ T then (0 : Fin 2) else 1) : ℕ)) :=
        Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> simp
      rw [hsplit, hprod]; simp_rw [pairX, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, mvPoly_prod_monomial, Finset.prod_const_one]
      change AddMonoidAlgebra.single _ (1 : R) = AddMonoidAlgebra.single _ (1 : R)
      congr 1; rw [monomOfTuple_def]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> rfl
    have hmax : ∀ T ∈ Finset.univ.powersetCard k.1, T ≠ T₀ →
        (term T).supDegree toLex < (term T₀).supDegree toLex := fun T hT hne ↦ by
      rw [hterm_mon T hT, hterm_mon T₀ hT₀_mem,
        AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero,
        AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero, toLex_monomOfTuple_lt_iff]
      have hdiff : (T₀ \ T).Nonempty := by
        by_contra! hempty; rw [Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hne (Finset.eq_of_subset_of_card_le hempty
          (by rw [hT₀_card, (Finset.mem_powersetCard.mp hT).2])).symm
      let r₀ := (T₀ \ T).min' hdiff
      have hr₀_T₀ : r₀ ∈ T₀ := (Finset.mem_sdiff.mp (Finset.min'_mem _ hdiff)).1
      have hr₀_T : r₀ ∉ T := (Finset.mem_sdiff.mp (Finset.min'_mem _ hdiff)).2
      refine ⟨r₀, fun r hr ↦ ?_, by simp [hr₀_T₀, hr₀_T]⟩
      have hr_T₀ : r ∈ T₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_trans hr (Finset.mem_filter.mp hr₀_T₀).2⟩
      have hr_T : r ∈ T := by
        by_contra hrnT
        exact not_le_of_gt hr (Finset.min'_le (T₀ \ T) r (Finset.mem_sdiff.mpr ⟨hr_T₀, hrnT⟩))
      simp [hr_T₀, hr_T]
    have hsum := AddMonoidAlgebra.supDegree_leadingCoeff_sum_eq hT₀_mem hmax
    have hdeg0 : (term T₀).supDegree toLex =
        toLex (monomOfTuple i 1 (fun r : Fin i ↦ if r.1 < k.1 then 0 else 1)) := by
      rw [hterm_mon T₀ hT₀_mem, AddMonoidAlgebra.supDegree_single_ne_zero _ one_ne_zero]
      congr 1; ext r; simp [T₀]
    have hlc0 : (term T₀).leadingCoeff toLex = 1 := by
      rw [hterm_mon T₀ hT₀_mem, AddMonoidAlgebra.leadingCoeff_single toLex.injective]
    have hu : ((-1 : R) ^ k.1) ≠ 0 := (isUnit_neg_one.pow k.1).ne_zero
    refine ⟨?_, fun [_] ↦ (smul_supDegree_eq (u := (1 : Rˣ)) hsum.1 (hsum.2.trans hlc0) hu).trans
      hdeg0⟩
    rw [cauchyCoeff, smul_leadingCoeff_eq (u := (1 : Rˣ)) hsum.1 (hsum.2.trans hlc0) hu]; simp

private noncomputable def hermiteMapSub (R : Type) [CommRing R] (d i : ℕ) :
    Sym[R]^d(Module.Dual R (Sym[R]^i(Fin 2 → R))) →ₗ[R] bihomogSymmSubmodule R i d :=
  SymmetricPower.lift
    (((MultilinearMap.mkPiAlgebra R (Fin d) (MvPolynomial (PairVar i) R)).compLinearMap
      fun _ ↦ hermiteLinear R i).codRestrict (bihomogSymmSubmodule R i d) fun φ ↦ by
        simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
        refine ⟨?_, fun σ ↦ ?_⟩
        · have hconst : (fun _ : Fin i ↦ d) = ∑ _t : Fin d, (fun _ : Fin i ↦ 1) := by ext r; simp
          rw [hconst]; exact hasPairDeg_prod i (fun _ _ ↦ 1) Finset.univ _ fun t _ ↦
            hasPairDeg_sum i _ Finset.univ _ fun k _ ↦
              hasPairDeg_smul i _ _ (hasPairDeg_cauchyCoeff R i k)
        · rw [map_prod]; refine Finset.prod_congr rfl fun t _ ↦ ?_
          simp only [hermiteLinear, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
            cauchyCoeff_rename_perm])
    fun σ ↦ MultilinearMap.ext fun φ ↦ Subtype.ext <| by
      simpa using _root_.Equiv.prod_comp σ (fun t ↦ hermiteLinear R i (φ t))

private theorem hermiteMapSub_tprod (R : Type) [CommRing R] (d i : ℕ)
    (φ : Fin d → Module.Dual R (Sym[R]^i(Fin 2 → R))) :
    (hermiteMapSub R d i (⨂ₛ[R] t, φ t) : MvPolynomial (PairVar i) R) =
      ∏ t : Fin d, hermiteLinear R i (φ t) := by
  simp [hermiteMapSub, SymmetricPower.lift_tprod]

private theorem hermiteMapSub_bijective (R : Type) [CommRing R] (d i : ℕ) :
    Function.Bijective (hermiteMapSub R d i) := by
  let b := (dualSymFinTwoBasis R i).symmetricPower d
  let eIdx := symEquivMonotone i d
  have hprod_eq : ∀ g : Fin d → Fin (i + 1),
      (hermiteMapSub R d i (b (Sym.ofFn g)) : MvPolynomial (PairVar i) R) =
        ∏ t : Fin d, cauchyCoeff R i (g t) := fun g ↦ by
    rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn, hermiteMapSub_tprod]
    exact Finset.prod_congr rfl fun t _ ↦ by
      simp [hermiteLinear, dualSymFinTwoBasis_apply_symFinTwoBasis]
  refine bijective_of_basis_bihomogSymm i d b eIdx (hermiteMapSub R d i) ?_ ?_
  · intro f; obtain ⟨g, hg⟩ := Sym.ofFn_surjective (eIdx.symm f); rw [← hg, hprod_eq g]
    exact (prod_leading_of_unit Finset.univ (fun t ↦ cauchyCoeff R i (g t))
      (fun t ↦ monomOfTuple i 1 (fun r : Fin i ↦ if r.1 < (g t).1 then 0 else 1))
      (fun t _ ↦ (cauchyCoeff_leading R i (g t)).1 ▸ isUnit_neg_one.pow _)
      (fun t _ [Nontrivial R] ↦ (cauchyCoeff_leading R i (g t)).2)).1
  · intro f _; obtain ⟨g, hg⟩ := Sym.ofFn_surjective (eIdx.symm f)
    rw [← hg, hprod_eq g, (prod_leading_of_unit Finset.univ (fun t ↦ cauchyCoeff R i (g t))
      (fun t ↦ monomOfTuple i 1 (fun r : Fin i ↦ if r.1 < (g t).1 then 0 else 1))
      (fun t _ ↦ (cauchyCoeff_leading R i (g t)).1 ▸ isUnit_neg_one.pow _)
      (fun t _ [Nontrivial R] ↦ (cauchyCoeff_leading R i (g t)).2)).2]
    congr 1; have hf_eq : f = eIdx (Sym.ofFn g) := by rw [hg, eIdx.apply_symm_apply]
    refine Finsupp.ext fun p ↦ ?_
    obtain ⟨⟨r, j⟩, rfl⟩ := (toLex : Fin i × Fin 2 ≃ PairVar i).surjective p
    rw [Finsupp.finsetSum_apply]
    have hcount : (∑ t : Fin d, (if r.1 < (g t).1 then (0 : ℕ) else 1)) = (f.1 r : ℕ) := by
      rw [hf_eq, show (eIdx (Sym.ofFn g)).1 r = (symEquivMonotone i d (Sym.ofFn g)).1 r from rfl,
        symEquivMonotone_apply_ofFn, Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : (g t).1 ≤ r.1
      · simp [ht, show ¬ r.1 < (g t).1 by omega]
      · simp [ht, show r.1 < (g t).1 by omega]
    fin_cases j
    · change (∑ t : Fin d, monomOfTuple i 1 (fun r' : Fin i ↦ if r'.1 < (g t).1 then 0 else 1)
          (toLex (r, (0 : Fin 2)))) = monomOfTuple i d f.1 (toLex (r, (0 : Fin 2)))
      rw [monomOfTuple_apply_zero]
      have h0 : (∑ t : Fin d, monomOfTuple i 1 (fun r' : Fin i ↦ if r'.1 < (g t).1 then 0 else 1)
          (toLex (r, (0 : Fin 2)))) = ∑ t : Fin d, (1 - (if r.1 < (g t).1 then (0 : ℕ) else 1)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [monomOfTuple_apply_zero]; split_ifs <;> rfl
      rw [h0]
      have hsum_add : (∑ t : Fin d, (1 - (if r.1 < (g t).1 then (0 : ℕ) else 1))) +
          (∑ t : Fin d, (if r.1 < (g t).1 then (0 : ℕ) else 1)) = d := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ t : Fin d, (1 - (if r.1 < (g t).1 then (0 : ℕ) else 1)) +
            (if r.1 < (g t).1 then (0 : ℕ) else 1) = 1 := fun t ↦ by split_ifs <;> rfl
        simp [h1]
      rw [hcount] at hsum_add; omega
    · change (∑ t : Fin d, monomOfTuple i 1 (fun r' : Fin i ↦ if r'.1 < (g t).1 then 0 else 1)
          (toLex (r, (1 : Fin 2)))) = monomOfTuple i d f.1 (toLex (r, (1 : Fin 2)))
      rw [monomOfTuple_apply_one, ← hcount]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [monomOfTuple_apply_one]; split_ifs <;> rfl

private noncomputable def hermiteEquivBihomogSymm {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo) (d i : ℕ) :
    ((ρ.symmetricPower i).dual.symmetricPower d).Equiv (bihomogSymmRep ρ i d) := by
  refine .mk (LinearEquiv.ofBijective (hermiteMapSub R d i)
    (hermiteMapSub_bijective R d i)) fun g ↦ ?_
  refine LinearMap.ext_on (SymmetricPower.span_tprod_eq_top R (Fin d)
    (Module.Dual R (Sym[R]^i(Fin 2 → R)))) ?_
  rintro _ ⟨φ, rfl⟩; apply Subtype.ext
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.ofBijective_apply, symmetricPower_apply_tprod]
  change (hermiteMapSub R d i (⨂ₛ[R] t, ((ρ.symmetricPower i).dual g) (φ t)) :
      MvPolynomial (PairVar i) R) =
    mvPolyPairAction R i (ρ g) (hermiteMapSub R d i (⨂ₛ[R] t, φ t) : MvPolynomial (PairVar i) R)
  rw [hermiteMapSub_tprod, hermiteMapSub_tprod, map_prod]
  exact Finset.prod_congr rfl fun t _ ↦ (hermiteLinear_equivariant ρ hρ i g (φ t)).symm

/-- **Characteristic-free modular Hermite reciprocity**: for any 2-dimensional special linear
representation `ρ` over a commutative ring `R`, `S^d(S^i(R^2)^*)` is equivariantly equivalent
to `(S^i(S^d(R^2)^*))^*`. -/
noncomputable def hermiteReciprocityEquiv {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo) (d i : ℕ) :
    ((ρ.symmetricPower i).dual.symmetricPower d).Equiv
      ((ρ.symmetricPower d).dual.symmetricPower i).dual :=
  (hermiteEquivBihomogSymm ρ hρ d i).trans (dualSymDualToBihomogEquiv ρ i d).symm

/-- **Dual characteristic-free modular Hermite reciprocity**: `(S^d(S^i(R^2)^*))^*` is
equivariantly equivalent to `S^i(S^d(R^2)^*)`. -/
noncomputable def hermiteReciprocityDualEquiv {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo) (d i : ℕ) :
    ((ρ.symmetricPower i).dual.symmetricPower d).dual.Equiv
      ((ρ.symmetricPower d).dual.symmetricPower i) :=
  (hermiteReciprocityEquiv ρ hρ i d).symm

end HermiteReciprocity

end Representation

namespace Rep

open CategoryTheory Representation

/-- Categorical `Rep` isomorphism realizing characteristic-free modular Hermite reciprocity for
any 2-dimensional special linear representation `ρ`:
`S^d(S^i(R^2)^*) ≅ (S^i(S^d(R^2)^*))^*`. -/
noncomputable def hermiteReciprocityIso {R : Type} {G : Type*} [CommRing R] [Group G]
    (ρ : Representation R G (Fin 2 → R)) (hρ : ρ.IsSpecialLinearFinTwo) (d i : ℕ) :
    Rep.of (X := Sym[R]^d (Module.Dual R (Sym[R]^i (Fin 2 → R))))
        ((ρ.symmetricPower i).dual.symmetricPower d) ≅
      Rep.of (((ρ.symmetricPower d).dual.symmetricPower i).dual) :=
  Rep.mkIso (Representation.hermiteReciprocityEquiv ρ hρ d i)

end Rep
