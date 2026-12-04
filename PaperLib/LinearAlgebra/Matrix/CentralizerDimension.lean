module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.Module.PID
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Centralizer Subalgebra Dimension and the Invariant-Factor Formula

This module develops the centralizer subalgebra `Matrix.centralizerSubalgebra` and
`Module.End.centralizerSubalgebra` over commutative semirings and fields, together with similarity
invariance, base-field extension invariance, existence of padded invariant-factor decompositions
for finite-dimensional endomorphisms, and the Frobenius–Adkins–Weintraub centralizer dimension
formula (W. A. Adkins and S. H. Weintraub, *Algebra: An Approach via Module Theory*,
Graduate Texts in Mathematics, vol. 136, Springer, 1992, Chapter 5, Theorem 5.15):
$$\dim_K C_{M_n(K)}(A) = \sum_{i=0}^{n-1} (2n - 2i - 1) \deg q_i$$
for invariant factors $q_0 \mid q_1 \mid \cdots \mid q_{n-1}$ of $A$, yielding the tight bounds
$n \le \dim_K C_{M_n(K)}(A) \le n^2$ and the characterization of maximal centralizer dimension
$n^2$ by scalar matrices.

## Main declarations

- `Matrix.centralizerSubalgebra`, `Matrix.centralizerSubalgebra_def`,
  `Matrix.mem_centralizerSubalgebra_iff`.
- `Module.End.centralizerSubalgebra`, `Module.End.centralizerSubalgebra_def`,
  `Module.End.mem_centralizerSubalgebra_iff`.
- `Matrix.centralizerSubalgebraAlgEquivEnd`, `Matrix.finrank_centralizerSubalgebra_eq_end`,
  `Module.End.finrank_centralizerSubalgebra_conj`, `Matrix.finrank_centralizerSubalgebra_conj`,
  `Matrix.finrank_centralizerSubalgebra_map`.
- `Module.End.centralizerSubalgebraAlgEquivAEval`, `Module.End.exists_invariantFactors`,
  `Module.End.finrank_centralizer_eq_sum_invariantFactor_natDegree`,
  `Matrix.finrank_centralizerSubalgebra_eq_sum_invariantFactor`.
- `Matrix.finrank_centralizerSubalgebra_ge`, `Matrix.finrank_centralizerSubalgebra_le_sq`,
  `Matrix.finrank_centralizerSubalgebra_eq_sq_iff`, `Matrix.finrank_centralizerSubalgebra_one`,
  `Matrix.finrank_centralizerSubalgebra_jordan2_rat`.
-/

public section

open Polynomial
open scoped DirectSum Matrix

/-! ### Centralizer subalgebras and invariances -/

namespace Matrix

section Defs

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]

/-- The centralizer subalgebra of a square matrix `A : Matrix ι ι R`, consisting of all matrices
`X : Matrix ι ι R` commuting with `A`. -/
def centralizerSubalgebra (A : Matrix ι ι R) : Subalgebra R (Matrix ι ι R) :=
  Subalgebra.centralizer R {A}

/-- Definitional expansion of `Matrix.centralizerSubalgebra`. -/
theorem centralizerSubalgebra_def (A : Matrix ι ι R) :
    centralizerSubalgebra A = Subalgebra.centralizer R {A} := by
  rfl

/-- Membership characterization for `Matrix.centralizerSubalgebra`. -/
@[simp]
theorem mem_centralizerSubalgebra_iff (A X : Matrix ι ι R) :
    X ∈ centralizerSubalgebra A ↔ A * X = X * A := by
  rw [centralizerSubalgebra_def, Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]

end Defs

end Matrix

namespace Module.End

section Defs

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The centralizer subalgebra of an endomorphism `f : Module.End R M`, consisting of all
endomorphisms `g : Module.End R M` commuting with `f`. -/
def centralizerSubalgebra (f : Module.End R M) : Subalgebra R (Module.End R M) :=
  Subalgebra.centralizer R {f}

/-- Definitional expansion of `Module.End.centralizerSubalgebra`. -/
theorem centralizerSubalgebra_def (f : Module.End R M) :
    centralizerSubalgebra f = Subalgebra.centralizer R {f} := by
  rfl

/-- Membership characterization for `Module.End.centralizerSubalgebra`. -/
@[simp]
theorem mem_centralizerSubalgebra_iff (f g : Module.End R M) :
    g ∈ centralizerSubalgebra f ↔ f * g = g * f := by
  rw [centralizerSubalgebra_def, Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]

end Defs

section Conjugation

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Conjugation by a `K`-linear equivalence `e : V ≃ₗ[K] W` preserves the dimension of
`Module.End.centralizerSubalgebra`. -/
theorem finrank_centralizerSubalgebra_conj (e : V ≃ₗ[K] W) (f : Module.End K V) :
    Module.finrank K (centralizerSubalgebra (e.conj f)) =
      Module.finrank K (centralizerSubalgebra f) := by
  let cAlg : Module.End K V ≃ₐ[K] Module.End K W := e.conjAlgEquiv K
  let cInv : Module.End K W ≃ₐ[K] Module.End K V := e.symm.conjAlgEquiv K
  let ec : centralizerSubalgebra f ≃ₐ[K] centralizerSubalgebra (e.conj f) :=
    { toFun := fun g ↦ ⟨cAlg g.1, by
        rw [mem_centralizerSubalgebra_iff]
        change cAlg f * cAlg g.1 = cAlg g.1 * cAlg f
        rw [← map_mul, ← map_mul, (mem_centralizerSubalgebra_iff f g.1).mp g.2]⟩
      invFun := fun g ↦ ⟨cInv g.1, by
        rw [mem_centralizerSubalgebra_iff]
        have h : cInv (e.conj f) = f := by
          ext v; simp [cInv, LinearEquiv.conjAlgEquiv]
        calc f * cInv g.1
            = cInv (e.conj f) * cInv g.1 := by rw [h]
          _ = cInv (e.conj f * g.1) := by rw [← map_mul]
          _ = cInv (g.1 * e.conj f) := by rw [(mem_centralizerSubalgebra_iff _ _).mp g.2]
          _ = cInv g.1 * cInv (e.conj f) := by rw [map_mul]
          _ = cInv g.1 * f := by rw [h]⟩
      left_inv := fun g ↦ Subtype.ext <| by ext v; simp [cAlg, cInv]
      right_inv := fun g ↦ Subtype.ext <| by ext v; simp [cAlg, cInv]
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| map_mul cAlg g₁.1 g₂.1
      map_add' := fun g₁ g₂ ↦ Subtype.ext <| map_add cAlg g₁.1 g₂.1
      commutes' := fun r ↦ Subtype.ext <| AlgEquiv.commutes cAlg r }
  exact ec.toLinearEquiv.finrank_eq.symm

end Conjugation

end Module.End

namespace Matrix

section EndEquivAndInvariance

/-- `R`-algebra equivalence between `Matrix.centralizerSubalgebra A` and
`Module.End.centralizerSubalgebra A.mulVecLin`, induced by `Matrix.toLinAlgEquiv'`. -/
noncomputable def centralizerSubalgebraAlgEquivEnd {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) :
    centralizerSubalgebra A ≃ₐ[R] Module.End.centralizerSubalgebra A.mulVecLin where
  toFun X := ⟨Matrix.toLinAlgEquiv' X.1, by
    rw [Module.End.mem_centralizerSubalgebra_iff]
    change Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' X.1 =
      Matrix.toLinAlgEquiv' X.1 * Matrix.toLinAlgEquiv' A
    rw [← map_mul, ← map_mul, (mem_centralizerSubalgebra_iff A X.1).mp X.2]⟩
  invFun g := ⟨(Matrix.toLinAlgEquiv').symm g.1, by
    rw [mem_centralizerSubalgebra_iff]
    apply (Matrix.toLinAlgEquiv' (R := R) (n := ι)).injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact (Module.End.mem_centralizerSubalgebra_iff A.mulVecLin g.1).mp g.2⟩
  left_inv X := Subtype.ext <| (Matrix.toLinAlgEquiv').symm_apply_apply X.1
  right_inv g := Subtype.ext <| (Matrix.toLinAlgEquiv').apply_symm_apply g.1
  map_mul' X Y := Subtype.ext <| map_mul (Matrix.toLinAlgEquiv') X.1 Y.1
  map_add' X Y := Subtype.ext <| map_add (Matrix.toLinAlgEquiv') X.1 Y.1
  commutes' r := Subtype.ext <| AlgEquiv.commutes (Matrix.toLinAlgEquiv') r

@[simp]
theorem centralizerSubalgebraAlgEquivEnd_apply_coe {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (X : centralizerSubalgebra A) :
    (centralizerSubalgebraAlgEquivEnd A X : Module.End R (ι → R)) = X.1.mulVecLin := by
  rfl

/-- Over any field `K`, `Matrix.centralizerSubalgebra A` and
`Module.End.centralizerSubalgebra A.mulVecLin` have equal `K`-dimensions. -/
theorem finrank_centralizerSubalgebra_eq_end {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) :
    Module.finrank K (centralizerSubalgebra A) =
      Module.finrank K (Module.End.centralizerSubalgebra A.mulVecLin) :=
  (centralizerSubalgebraAlgEquivEnd A).toLinearEquiv.finrank_eq

/-- Conjugation by an invertible matrix `P : (Matrix ι ι K)ˣ` preserves the `K`-dimension of
`Matrix.centralizerSubalgebra`. -/
theorem finrank_centralizerSubalgebra_conj {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (P : (Matrix ι ι K)ˣ) (A : Matrix ι ι K) :
    Module.finrank K (centralizerSubalgebra (P.val * A * P.inv)) =
      Module.finrank K (centralizerSubalgebra A) := by
  let ec : centralizerSubalgebra A ≃ₐ[K] centralizerSubalgebra (P.val * A * P.inv) :=
    { toFun := fun X ↦ ⟨P.val * X.1 * P.inv, by
        rw [mem_centralizerSubalgebra_iff]
        calc (P.val * A * P.inv) * (P.val * X.1 * P.inv)
            = P.val * (A * (P.inv * P.val) * X.1) * P.inv := by simp [mul_assoc]
          _ = P.val * (A * X.1) * P.inv := by rw [P.inv_val, mul_one]
          _ = P.val * (X.1 * A) * P.inv := by rw [(mem_centralizerSubalgebra_iff A X.1).mp X.2]
          _ = P.val * (X.1 * (P.inv * P.val) * A) * P.inv := by rw [P.inv_val, mul_one]
          _ = (P.val * X.1 * P.inv) * (P.val * A * P.inv) := by simp [mul_assoc]⟩
      invFun := fun X ↦ ⟨P.inv * X.1 * P.val, by
        rw [mem_centralizerSubalgebra_iff]
        have hc : (P.val * A * P.inv) * X.1 = X.1 * (P.val * A * P.inv) :=
          (mem_centralizerSubalgebra_iff _ _).mp X.2
        calc A * (P.inv * X.1 * P.val)
            = P.inv * ((P.val * A * P.inv) * X.1) * P.val := by simp [mul_assoc]
          _ = P.inv * (X.1 * (P.val * A * P.inv)) * P.val := by rw [hc]
          _ = (P.inv * X.1 * P.val) * A := by simp [mul_assoc]⟩
      left_inv := fun X ↦ Subtype.ext <| by simp [mul_assoc]
      right_inv := fun X ↦ Subtype.ext <| by simp [mul_assoc]
      map_mul' := fun X Y ↦ Subtype.ext <| by simp [mul_assoc]
      map_add' := fun X Y ↦ Subtype.ext <| by simp [mul_add, add_mul]
      commutes' := fun r ↦ Subtype.ext <| by
        simp [Algebra.algebraMap_eq_smul_one] }
  exact ec.toLinearEquiv.finrank_eq.symm

private def commutatorLinearMap {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun X := A * X - X * A
  map_add' X Y := by rw [mul_add, add_mul, add_sub_add_comm]
  map_smul' r X := by simp [smul_sub]

private lemma ker_commutatorLinearMap {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) :
    LinearMap.ker (commutatorLinearMap A) = (centralizerSubalgebra A).toSubmodule := by
  ext X
  simp only [LinearMap.mem_ker, Subalgebra.mem_toSubmodule, mem_centralizerSubalgebra_iff]
  change A * X - X * A = 0 ↔ A * X = X * A
  exact sub_eq_zero

private def commutatorMatrix {R ι : Type*} [CommRing R] [DecidableEq ι]
    (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R :=
  Matrix.of fun p q ↦
    (if p.2 = q.2 then A p.1 q.1 else 0) - (if p.1 = q.1 then A q.2 p.2 else 0)

private lemma commutatorMatrix_map {R S ι : Type*} [CommRing R] [CommRing S] [DecidableEq ι]
    (φ : R →+* S) (A : Matrix ι ι R) :
    (commutatorMatrix A).map φ = commutatorMatrix (A.map φ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.map_apply, commutatorMatrix, Matrix.of_apply, map_sub]
  split_ifs <;> simp

private def matrixProdEquiv {R ι : Type*} [CommRing R] :
    Matrix ι ι R ≃ₗ[R] (ι × ι → R) where
  toFun X p := X p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma matrixProdEquiv_commutatorLinearMap {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (X : Matrix ι ι R) :
    matrixProdEquiv (commutatorLinearMap A X) =
      (commutatorMatrix A).mulVecLin (matrixProdEquiv X) := by
  ext ⟨i, j⟩
  change (A * X - X * A) i j = ∑ q : ι × ι,
    ((if j = q.2 then A i q.1 else 0) - (if i = q.1 then A q.2 j else 0)) * X q.1 q.2
  rw [Fintype.sum_prod_type (fun q : ι × ι ↦
    ((if j = q.2 then A i q.1 else 0) - (if i = q.1 then A q.2 j else 0)) * X q.1 q.2)]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Matrix.sub_apply,
    Matrix.mul_apply]
  have h1 : (∑ k : ι, ∑ l : ι, (if j = l then A i k * X k l else 0)) =
      ∑ k : ι, A i k * X k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Ne.symm hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : (∑ k : ι, ∑ l : ι, (if i = k then A l j * X k l else 0)) =
      ∑ l : ι, X i l * A l j := by
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [mul_comm]
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, h2]

private lemma finrank_centralizerSubalgebra_add_rank_commutatorMatrix {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) :
    Module.finrank K (centralizerSubalgebra A) + (commutatorMatrix A).rank =
      Fintype.card (ι × ι) := by
  let e := (matrixProdEquiv (R := K) (ι := ι))
  have hker : LinearMap.ker (commutatorLinearMap A) ≃ₗ[K]
      LinearMap.ker (commutatorMatrix A).mulVecLin :=
    { toFun := fun ⟨X, hX⟩ ↦ ⟨e X, by
        rw [LinearMap.mem_ker, ← matrixProdEquiv_commutatorLinearMap A X,
          LinearMap.mem_ker.mp hX, map_zero]⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨e.symm v, by
        rw [LinearMap.mem_ker]
        apply e.injective
        rw [matrixProdEquiv_commutatorLinearMap, e.apply_symm_apply, LinearMap.mem_ker.mp hv,
          map_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
  have hdim : Module.finrank K (centralizerSubalgebra A) =
      Module.finrank K (LinearMap.ker (commutatorMatrix A).mulVecLin) := by
    change Module.finrank K (centralizerSubalgebra A).toSubmodule = _
    rw [← ker_commutatorLinearMap A]
    exact hker.finrank_eq
  have hrn := (commutatorMatrix A).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- Field homomorphisms preserve the dimension of the matrix centralizer subalgebra:
`dim_L C(A.map φ) = dim_K C(A)`. -/
theorem finrank_centralizerSubalgebra_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Module.finrank L (centralizerSubalgebra (A.map φ)) =
      Module.finrank K (centralizerSubalgebra A) := by
  have hK := finrank_centralizerSubalgebra_add_rank_commutatorMatrix A
  have hL := finrank_centralizerSubalgebra_add_rank_commutatorMatrix (A.map φ)
  have hrank : (commutatorMatrix (A.map φ)).rank = (commutatorMatrix A).rank := by
    rw [← commutatorMatrix_map φ A, Matrix.rank_map]
  omega

end EndEquivAndInvariance

end Matrix

/-! ### Invariant factor decomposition and centralizer dimension for endomorphisms -/

namespace Module.End

section CentralizerAEval

/-- Over any commutative semiring `R`, `Module.End.centralizerSubalgebra f` is `R`-algebra
isomorphic to `Module.End R[X] (Module.AEval' f)`. -/
noncomputable def centralizerSubalgebraAlgEquivAEval {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (f : Module.End R M) :
    centralizerSubalgebra f ≃ₐ[R] Module.End R[X] (Module.AEval' f) where
  toFun g := LinearMap.ofAEval f ((Module.AEval'.of f).toLinearMap.comp g.1) fun v ↦ by
    have hc : f (g.1 v) = g.1 (f v) :=
      congrArg (fun h : Module.End R M ↦ h v) ((mem_centralizerSubalgebra_iff f g.1).mp g.2)
    change Module.AEval'.of f (g.1 (f v)) = (X : R[X]) • Module.AEval'.of f (g.1 v)
    rw [Module.AEval'.X_smul_of, hc]
  invFun Φ := ⟨(Module.AEval'.of f).symm.toLinearMap.comp
      ((Φ.restrictScalars R).comp (Module.AEval'.of f).toLinearMap), by
    rw [mem_centralizerSubalgebra_iff]
    ext v
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrictScalars_apply]
    have hX := Φ.map_smul (X : R[X]) (Module.AEval'.of f v)
    rw [Module.AEval'.X_smul_of] at hX
    exact (Module.AEval'.of_symm_X_smul f _).symm.trans
      (congrArg (Module.AEval'.of f).symm hX.symm)⟩
  left_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  commutes' _ := LinearMap.ext fun _ ↦ rfl

@[simp]
theorem centralizerSubalgebraAlgEquivAEval_apply_of {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (f : Module.End R M) (g : centralizerSubalgebra f)
    (v : M) :
    centralizerSubalgebraAlgEquivAEval f g (Module.AEval'.of f v) =
      Module.AEval'.of f (g.1 v) := by
  rfl

end CentralizerAEval

section InvariantFactorsExistence

private lemma isCoprime_span_singleton_of_isCoprime {R : Type*} [CommRing R] {a b : R}
    (h : IsCoprime a b) : IsCoprime (Ideal.span ({a} : Set R)) (Ideal.span {b}) := by
  obtain ⟨u, v, huv⟩ := h
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨u * a, Ideal.mem_span_singleton.mpr ⟨u, mul_comm u a⟩,
     v * b, Ideal.mem_span_singleton.mpr ⟨v, mul_comm v b⟩, huv⟩

private lemma prod_dvd_iff_forall_dvd {S ι : Type*} [CommRing S] (s : Finset ι) (P : ι → S)
    (h : Set.Pairwise (s : Set ι) (Function.onFun IsCoprime P)) (x : S) :
    (∏ i ∈ s, P i) ∣ x ↔ ∀ i ∈ s, P i ∣ x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hcop : IsCoprime (P a) (∏ i ∈ t, P i) :=
      IsCoprime.prod_right fun i hi ↦ h (Finset.mem_cons_self a t)
        (Finset.mem_cons_of_mem hi) (fun hai ↦ hat (hai ▸ hi))
    rw [Finset.prod_cons]
    simp only [Finset.mem_cons, forall_eq_or_imp, ← ih (h.mono (Finset.subset_cons hat))]
    exact ⟨fun hab ↦ ⟨(dvd_mul_right _ _).trans hab, (dvd_mul_left _ _).trans hab⟩,
      fun ⟨ha, ht⟩ ↦ hcop.mul_dvd ha ht⟩

private noncomputable def quotientSpanProdEquivPi {R ι : Type*} [CommRing R] [Fintype ι]
    {P : ι → R} (h : Pairwise (Function.onFun IsCoprime P)) :
    (R ⧸ Ideal.span {∏ i, P i}) ≃ₗ[R] ∀ i : ι, R ⧸ Ideal.span {P i} :=
  have hEq : Ideal.span ({∏ i, P i} : Set R) = ⨅ i, Ideal.span {P i} := by
    ext x
    simp only [Ideal.mem_iInf, Ideal.mem_span_singleton]
    simpa using prod_dvd_iff_forall_dvd Finset.univ P (fun _ _ _ _ hij ↦ h hij) x
  have hId : Pairwise (Function.onFun IsCoprime fun i ↦ Ideal.span ({P i} : Set R)) :=
    fun _ _ hij ↦ isCoprime_span_singleton_of_isCoprime (h hij)
  let eRing := (Ideal.quotEquivOfEq hEq).trans (Ideal.quotientInfRingEquivPiQuotient _ hId)
  { eRing with map_smul' := fun _ x ↦ Quotient.inductionOn' x fun _ ↦ rfl }

private noncomputable def piProdCurryEquiv (R : Type*) {α β : Type*} [Semiring R]
    (M : α × β → Type*) [∀ p, AddCommMonoid (M p)] [∀ p, Module R (M p)] :
    (∀ a : α, ∀ b : β, M (a, b)) ≃ₗ[R] ∀ p : α × β, M p where
  toFun f p := f p.1 p.2
  invFun g a b := g (a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def piDropSubsingletonEquiv {R α : Type*} [Semiring R] (p : α → Prop)
    [DecidablePred p] {M : α → Type*} [∀ a, AddCommMonoid (M a)] [∀ a, Module R (M a)]
    (h0 : ∀ a, ¬ p a → Subsingleton (M a)) :
    (∀ a : α, M a) ≃ₗ[R] ∀ a : {a // p a}, M a.1 where
  toFun f a := f a.1
  invFun g a := if ha : p a then g ⟨a, ha⟩ else 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun a ↦ if ha : p a then dite_eq_left ha else
    (dite_eq_right ha).trans ((h0 a ha).elim 0 (f a))
  right_inv _ := funext fun ⟨_, ha⟩ ↦ dite_eq_left ha

private noncomputable def quotSpanPiCongr {R α β : Type*} [CommRing R] (e : α ≃ β)
    {f : α → R} {g : β → R} (hfg : ∀ a, f a = g (e a)) :
    (∀ a : α, R ⧸ Ideal.span {f a}) ≃ₗ[R] ∀ b : β, R ⧸ Ideal.span {g b} :=
  (LinearEquiv.piCongrRight fun a ↦ Submodule.quotEquivOfEq _ _ (by rw [hfg a])).trans
    (LinearEquiv.piCongrLeft R (fun b ↦ R ⧸ Ideal.span {g b}) e)

private lemma isCoprime_pow_of_monic_irreducible_ne {K : Type*} [Field K] {P Q : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hPQ : P ≠ Q)
    (a b : ℕ) : IsCoprime (P ^ a) (Q ^ b) := by
  have hcop : IsCoprime P Q := by
    refine _root_.isCoprime_of_irreducible_dvd
      (fun ⟨hP, _⟩ ↦ hPi.ne_zero hP) fun Z hZi hZP hZQ ↦ ?_
    exact hPQ (eq_of_monic_of_associated hPm hQm
      ((hZi.associated_of_dvd hPi hZP).symm.trans (hZi.associated_of_dvd hQi hZQ)))
  exact (hcop.pow_left).pow_right

private lemma finiteDimensional_quotient_span {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0) :
    FiniteDimensional K (K[X] ⧸ Ideal.span {f}) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis hf).basis

/-- **Invariant factor existence (Adkins–Weintraub Theorem 5.15, structural half).**
Every linear endomorphism `f` on a finite-dimensional `K`-vector space `V` of dimension
`N = Module.finrank K V` admits a padded divisibility chain `q : Fin N → K[X]` of monic
polynomials with `q i ∣ q j` for `i ≤ j`, degree sum `N`, and a `K[X]`-linear isomorphism
`Module.AEval' f ≃ₗ[K[X]] ⨁ i, K[X] ⧸ Ideal.span {q i}`. -/
theorem exists_invariantFactors {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    ∃ q : Fin (Module.finrank K V) → K[X],
      (∀ i, (q i).Monic) ∧
      (∀ i j : Fin (Module.finrank K V), i ≤ j → q i ∣ q j) ∧
      (∑ i, (q i).natDegree = Module.finrank K V) ∧
      Nonempty (Module.AEval' f ≃ₗ[K[X]] ⨁ i, K[X] ⧸ Ideal.span {q i}) := by
  classical
  have hTors : Module.IsTorsion K[X] (Module.AEval' f) := fun m ↦ by
    obtain ⟨v, rfl⟩ := (Module.AEval'.of f).surjective m
    refine ⟨⟨LinearMap.charpoly f,
      mem_nonZeroDivisors_of_ne_zero (LinearMap.charpoly_monic f).ne_zero⟩, ?_⟩
    change LinearMap.charpoly f • Module.AEval'.of f v = 0
    rw [← Module.AEval.of_aeval_smul, LinearMap.aeval_self_charpoly]
    simp
  obtain ⟨ι, hFin, p, hp, exp, ⟨ψ⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := K[X]) hTors
  let _ : Fintype ι := hFin
  let u : ι → K[X] := fun i ↦ p i * C (p i).leadingCoeff⁻¹
  have hu_unit : ∀ i, IsUnit (C (p i).leadingCoeff⁻¹) := fun i ↦
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hp i).ne_zero)).isUnit
  have hu_monic : ∀ i, (u i).Monic := fun i ↦ monic_mul_leadingCoeff_inv (hp i).ne_zero
  have hu_irr : ∀ i, Irreducible (u i) := fun i ↦
    (associated_mul_unit_right (p i) _ (hu_unit i)).irreducible_iff.mp (hp i)
  have hspan : ∀ i, (K[X] ∙ p i ^ exp i) = Ideal.span {u i ^ exp i} := fun i ↦
    Ideal.span_singleton_eq_span_singleton.mpr
      ⟨((hu_unit i).pow (exp i)).unit, by simp only [IsUnit.unit_spec, u, mul_pow]⟩
  let eDS_pi : Module.AEval' f ≃ₗ[K[X]] ∀ i : ι, K[X] ⧸ Ideal.span {u i ^ exp i} :=
    ψ.trans
      ((DFinsupp.mapRange.linearEquiv fun i ↦ Submodule.quotEquivOfEq _ _ (hspan i)).trans
        (DirectSum.linearEquivFunOnFintype K[X] ι fun i ↦ K[X] ⧸ Ideal.span {u i ^ exp i}))
  have hsub_zero : ∀ i : ι, ¬ (0 < exp i) →
      Subsingleton (K[X] ⧸ Ideal.span {u i ^ exp i}) := fun i hi ↦ by
    have htop : Ideal.span ({u i ^ exp i} : Set K[X]) = ⊤ := by
      rw [Nat.eq_zero_of_not_pos hi, pow_zero, Ideal.span_singleton_one]
    exact ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (htop ▸ Submodule.mem_top)⟩
  let ιPos := {i : ι // 0 < exp i}
  let ePos : Module.AEval' f ≃ₗ[K[X]] ∀ i : ιPos, K[X] ⧸ Ideal.span {u i.1 ^ exp i.1} :=
    eDS_pi.trans (piDropSubsingletonEquiv (fun i ↦ 0 < exp i) hsub_zero)
  have hcard_le : Fintype.card ιPos ≤ Module.finrank K V := by
    have : ∀ i : ιPos, FiniteDimensional K (K[X] ⧸ Ideal.span {u i.1 ^ exp i.1}) := fun i ↦
      finiteDimensional_quotient_span ((hu_monic i.1).pow (exp i.1)).ne_zero
    have hfinV : Module.finrank K V = ∑ i : ιPos, exp i.1 * (u i.1).natDegree := by
      have hAE : Module.finrank K V = Module.finrank K (Module.AEval' f) :=
        (Module.AEval'.of f).finrank_eq
      rw [hAE, (ePos.restrictScalars K).finrank_eq, Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [finrank_quotient_span_eq_natDegree, natDegree_pow]
    rw [hfinV, Fintype.card_eq_sum_ones]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact Nat.mul_pos i.2 (hu_irr i.1).natDegree_pos
  let S : Finset K[X] := Finset.univ.image (fun i : ιPos ↦ u i.1)
  let fib (Q : S) : Type _ := {i : ιPos // u i.1 = Q.1}
  let k (Q : S) : ℕ := Fintype.card (fib Q)
  let N := Module.finrank K V
  have hk_le : ∀ Q : S, k Q ≤ N := fun Q ↦
    (Fintype.card_le_of_injective (fun x : fib Q ↦ x.1) Subtype.coe_injective).trans hcard_le
  let e0 (Q : S) : Fin (k Q) ≃ fib Q := (Fintype.equivFin (fib Q)).symm
  let σ (Q : S) : Fin (k Q) ≃ fib Q :=
    (Tuple.sort fun a : Fin (k Q) ↦ exp (e0 Q a).1.1).trans (e0 Q)
  have hmono : ∀ (Q : S) ⦃a b : Fin (k Q)⦄,
      a ≤ b → exp (σ Q a).1.1 ≤ exp (σ Q b).1.1 :=
    fun Q ↦ Tuple.monotone_sort (fun a : Fin (k Q) ↦ exp (e0 Q a).1.1)
  let E (j : Fin N) (Q : S) : ℕ :=
    if hj : N - k Q ≤ j.1 then
      exp (σ Q ⟨j.1 - (N - k Q), by have := j.2; omega⟩).1.1
    else 0
  have hS_monic : ∀ Q : S, Q.1.Monic := fun Q ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp Q.2; exact hi ▸ hu_monic i.1
  have hS_irr : ∀ Q : S, Irreducible Q.1 := fun Q ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp Q.2; exact hi ▸ hu_irr i.1
  let q (j : Fin N) : K[X] := ∏ Q : S, Q.1 ^ E j Q
  have hq_monic : ∀ j : Fin N, (q j).Monic := fun j ↦
    monic_prod_of_monic _ _ fun Q _ ↦ (hS_monic Q).pow (E j Q)
  have hE_le : ∀ {i j : Fin N}, i ≤ j → ∀ Q : S, E i Q ≤ E j Q := fun {i j} hij Q ↦ by
    dsimp only [E]
    by_cases hi : N - k Q ≤ i.1
    · have hj : N - k Q ≤ j.1 := le_trans hi hij
      rw [dite_eq_left hi, dite_eq_left hj]
      exact hmono Q (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij _))
    · rw [dite_eq_right hi]; exact Nat.zero_le _
  have hq_dvd : ∀ i j : Fin N, i ≤ j → q i ∣ q j := fun i j hij ↦
    Finset.prod_dvd_prod_of_dvd _ _ fun Q _ ↦ pow_dvd_pow Q.1 (hE_le hij Q)
  have hcop : ∀ j : Fin N, Pairwise (Function.onFun IsCoprime fun Q : S ↦ Q.1 ^ E j Q) :=
    fun j Q₁ Q₂ hne ↦ isCoprime_pow_of_monic_irreducible_ne
      (hS_monic Q₁) (hS_irr Q₁) (hS_monic Q₂) (hS_irr Q₂) (Subtype.coe_ne_coe.mpr hne) _ _
  let eCRT : (∀ j : Fin N, K[X] ⧸ Ideal.span {q j}) ≃ₗ[K[X]]
      ∀ p : Fin N × S, K[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2} :=
    (LinearEquiv.piCongrRight fun j ↦ quotientSpanProdEquivPi (hcop j)).trans
      (piProdCurryEquiv K[X] fun p : Fin N × S ↦ K[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2})
  let Active := {p : Fin N × S // N - k p.2 ≤ p.1.1}
  have hsub0 : ∀ p : Fin N × S, ¬ (N - k p.2 ≤ p.1.1) →
      Subsingleton (K[X] ⧸ Ideal.span {p.2.1 ^ E p.1 p.2}) := fun p hp ↦ by
    have h0 : E p.1 p.2 = 0 := dite_eq_right hp
    have htop : Ideal.span ({p.2.1 ^ E p.1 p.2} : Set K[X]) = ⊤ := by
      rw [h0, pow_zero, Ideal.span_singleton_one]
    exact ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (htop ▸ Submodule.mem_top)⟩
  let eAct : (∀ j : Fin N, K[X] ⧸ Ideal.span {q j}) ≃ₗ[K[X]]
      ∀ p : Active, K[X] ⧸ Ideal.span {p.1.2.1 ^ E p.1.1 p.1.2} :=
    eCRT.trans (piDropSubsingletonEquiv (fun p : Fin N × S ↦ N - k p.2 ≤ p.1.1) hsub0)
  let toIdx (p : Active) : ιPos :=
    (σ p.1.2 ⟨p.1.1.1 - (N - k p.1.2), by have h1 := p.1.1.2; have h2 := p.2; omega⟩).1
  let ofIdx (i : ιPos) : Active :=
    let Q : S := ⟨u i.1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    let a : Fin (k Q) := (σ Q).symm ⟨i, rfl⟩
    ⟨(⟨N - k Q + a.1, by have h1 := hk_le Q; have h2 := a.2; omega⟩, Q),
      Nat.le_add_right (N - k Q) a.1⟩
  let hEquiv : Active ≃ ιPos :=
    { toFun := toIdx
      invFun := ofIdx
      left_inv := fun ⟨⟨j, Q⟩, hj⟩ ↦ by
        change N - k Q ≤ j.1 at hj
        have hj2 := j.2
        have hkQ := hk_le Q
        let idx : Fin (k Q) := ⟨j.1 - (N - k Q), by omega⟩
        let i : ιPos := (σ Q idx).1
        have hiQ : u i.1 = Q.1 := (σ Q idx).2
        have hQeq : (⟨u i.1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : S) = Q :=
          Subtype.ext hiQ
        have hval : (ofIdx i).1.2 = Q := hQeq
        have hconst : ∀ (Q₁ : S) (hQ₁ : u i.1 = Q₁.1), Q₁ = Q →
            N - k Q₁ + ((σ Q₁).symm ⟨i, hQ₁⟩).1 =
              N - k Q + ((σ Q).symm ⟨i, hiQ⟩).1 := by
          rintro _ _ rfl; rfl
        have hj_eq : (ofIdx i).1.1.1 = j.1 := by
          change N - k ⟨u i.1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ +
            ((σ ⟨u i.1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩).symm
              ⟨i, rfl⟩).1 = j.1
          rw [hconst _ rfl hQeq]
          have ha : ((σ Q).symm ⟨i, hiQ⟩).1 = idx.1 := by
            have he : (⟨i, hiQ⟩ : fib Q) = σ Q idx := Subtype.ext rfl
            rw [he, (σ Q).symm_apply_apply]
          rw [ha]
          dsimp only [idx]
          omega
        exact Subtype.ext (Prod.ext (Fin.ext hj_eq) hval)
      right_inv := fun i ↦ by
        let Q : S := ⟨u i.1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        let a : Fin (k Q) := (σ Q).symm ⟨i, rfl⟩
        have hsub : N - k Q + a.1 - (N - k Q) = a.1 := Nat.add_sub_cancel_left _ _
        have hidx : (⟨N - k Q + a.1 - (N - k Q), by rw [hsub]; exact a.2⟩ : Fin (k Q)) = a :=
          Fin.ext hsub
        change (σ Q ⟨N - k Q + a.1 - (N - k Q), _⟩).1 = i
        rw [hidx, (σ Q).apply_symm_apply ⟨i, rfl⟩] }
  have hpowEq : ∀ p : Active, p.1.2.1 ^ E p.1.1 p.1.2 =
      u (hEquiv p).1 ^ exp (hEquiv p).1 := fun ⟨⟨j, Q⟩, hj⟩ ↦ by
    change N - k Q ≤ j.1 at hj
    have hj2 := j.2
    have hkQ := hk_le Q
    have hE : E j Q = exp (σ Q ⟨j.1 - (N - k Q), by omega⟩).1.1 := dite_eq_left hj
    have hQ : u ((σ Q ⟨j.1 - (N - k Q), by omega⟩).1).1 = Q.1 :=
      (σ Q ⟨j.1 - (N - k Q), by omega⟩).2
    change Q.1 ^ E j Q = u (toIdx ⟨(j, Q), hj⟩).1 ^ exp (toIdx ⟨(j, Q), hj⟩).1
    rw [hE, hQ]
  let eFinal : Module.AEval' f ≃ₗ[K[X]] ⨁ j : Fin N, K[X] ⧸ Ideal.span {q j} :=
    ePos.trans <|
      (quotSpanPiCongr hEquiv hpowEq).symm.trans <|
        eAct.symm.trans (DirectSum.linearEquivFunOnFintype K[X] (Fin N) _).symm
  have hdeg_sum : ∑ j : Fin N, (q j).natDegree = N := by
    have : ∀ j : Fin N, FiniteDimensional K (K[X] ⧸ Ideal.span {q j}) := fun j ↦
      finiteDimensional_quotient_span (hq_monic j).ne_zero
    calc ∑ j : Fin N, (q j).natDegree
        = ∑ j : Fin N, Module.finrank K (K[X] ⧸ Ideal.span {q j}) :=
          Finset.sum_congr rfl fun j _ ↦ finrank_quotient_span_eq_natDegree.symm
      _ = Module.finrank K (⨁ j : Fin N, K[X] ⧸ Ideal.span {q j}) :=
          (Module.finrank_directSum K _).symm
      _ = Module.finrank K (Module.AEval' f) := (eFinal.restrictScalars K).finrank_eq.symm
      _ = N := (Module.AEval'.of f).symm.finrank_eq
  exact ⟨q, hq_monic, hq_dvd, hdeg_sum, ⟨eFinal⟩⟩

end InvariantFactorsExistence

section CentralizerDimension

private noncomputable def endPiLinearEquivMatrix (R : Type*) {s : ℕ} (U : Fin s → Type*)
    [CommSemiring R] [∀ i, AddCommMonoid (U i)] [∀ i, Module R (U i)]
    [∀ i, Module R[X] (U i)] [∀ i, IsScalarTower R R[X] (U i)] :
    Module.End R[X] (∀ i : Fin s, U i) ≃ₗ[R] (∀ i j : Fin s, U j →ₗ[R[X]] U i) where
  toFun Ψ i j := (LinearMap.proj i).comp (Ψ.comp (LinearMap.single R[X] U j))
  invFun π := LinearMap.pi fun i ↦ LinearMap.lsum R[X] U R (π i)
  left_inv Ψ := LinearMap.pi_ext fun j u ↦ funext fun i ↦ by
    rw [LinearMap.pi_apply, LinearMap.lsum_apply, LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
        Pi.single_eq_same]
    · intro k _ hkj; simp only [LinearMap.comp_apply, LinearMap.proj_apply,
        Pi.single_eq_of_ne hkj, map_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  right_inv π := funext fun i ↦ funext fun j ↦ LinearMap.ext fun u ↦ by
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single,
      LinearMap.pi_apply, LinearMap.lsum_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
    · intro k _ hkj; simp only [Pi.single_eq_of_ne hkj, map_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma quotient_mk_ext {R : Type*} [CommRing R] {f g : R}
    {Φ₁ Φ₂ : (R ⧸ Ideal.span {f}) →ₗ[R] (R ⧸ Ideal.span {g})}
    (h : Φ₁ 1 = Φ₂ 1) : Φ₁ = Φ₂ := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx : Ideal.Quotient.mk (Ideal.span {f}) r = r • (1 : R ⧸ Ideal.span {f}) := by
    change Ideal.Quotient.mk (Ideal.span {f}) r = Ideal.Quotient.mk (Ideal.span {f}) (r * 1)
    rw [mul_one]
  rw [hx, map_smul, map_smul, h]

private noncomputable def homQuotientEquivOfDvdRight {K : Type*} [Field K] {f g : K[X]}
    (h : g ∣ f) :
    ((K[X] ⧸ Ideal.span {f}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {g})) ≃ₗ[K]
      (K[X] ⧸ Ideal.span {g}) where
  toFun Φ := Φ 1
  invFun y :=
    Submodule.liftQ (Ideal.span {f}) (LinearMap.toSpanSingleton K[X] _ y) fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hfa : f ∣ a := Ideal.mem_span_singleton.mp ha
      change Ideal.Quotient.mk (Ideal.span {g}) (a * b) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (h.trans hfa) b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv Φ := quotient_mk_ext <| by
    change LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g}) (Φ 1) 1 = Φ 1
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  right_inv y := by
    change LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g}) y 1 = y
    rw [LinearMap.toSpanSingleton_apply, one_smul]

private noncomputable def homQuotientEquivOfDvdLeft {K : Type*} [Field K] {f g : K[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (h : f ∣ g) :
    (K[X] ⧸ Ideal.span {f}) ≃ₗ[K]
      ((K[X] ⧸ Ideal.span {f}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {g})) :=
  let c : K[X] := h.choose
  have hfc : g = f * c := h.choose_spec
  have hc0 : c ≠ 0 := fun hc ↦ hg (by rw [hfc, hc, mul_zero])
  let embed : (K[X] ⧸ Ideal.span {f}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {g}) :=
    Submodule.liftQ (Ideal.span {f})
      (LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g})
        (Ideal.Quotient.mk (Ideal.span {g}) c))
      fun a ha ↦ by
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        have hfa : f ∣ a := Ideal.mem_span_singleton.mp ha
        change Ideal.Quotient.mk (Ideal.span {g}) (a * c) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr <| by
          obtain ⟨d, rfl⟩ := hfa
          exact ⟨d, by rw [hfc]; ring⟩)
  have hembed : ∀ r : K[X], embed (Ideal.Quotient.mk (Ideal.span {f}) r) =
      Ideal.Quotient.mk (Ideal.span {g}) (r * c) :=
    fun r ↦ by
      change r • Ideal.Quotient.mk (Ideal.span {g}) c =
        Ideal.Quotient.mk (Ideal.span {g}) (r * c)
      rfl
  let toHom : (K[X] ⧸ Ideal.span {f}) →ₗ[K]
      ((K[X] ⧸ Ideal.span {f}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {g})) :=
    { toFun := fun u ↦ Submodule.liftQ (Ideal.span {f})
        (LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g}) (embed u)) fun a ha ↦ by
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul]
          have h0 : a • u = 0 := by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
            change Ideal.Quotient.mk (Ideal.span {f}) (a * r) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_span_singleton.mpr
                (dvd_mul_of_dvd_left (Ideal.mem_span_singleton.mp ha) r))
          rw [h0, map_zero]
      map_add' := fun u₁ u₂ ↦ quotient_mk_ext <| by
        change LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g}) (embed (u₁ + u₂)) 1 =
          LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g}) (embed u₁) 1 +
            LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g}) (embed u₂) 1
        simp only [LinearMap.toSpanSingleton_apply, one_smul, map_add]
      map_smul' := fun r u ↦ quotient_mk_ext <| by
        change LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g}) (embed (r • u)) 1 =
          r • LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g}) (embed u) 1
        rw [embed.map_smul_of_tower]
        simp only [LinearMap.toSpanSingleton_apply, one_smul] }
  have hinj : Function.Injective toHom := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    have h1 : toHom (Ideal.Quotient.mk (Ideal.span {f}) r) 1 = 0 := by
      rw [hu, LinearMap.zero_apply]
    have h1' : embed (Ideal.Quotient.mk (Ideal.span {f}) r) = 0 := by
      change LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g})
        (embed (Ideal.Quotient.mk (Ideal.span {f}) r)) 1 = 0 at h1
      simpa [LinearMap.toSpanSingleton_apply, one_smul] using h1
    rw [hembed r] at h1'
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hfc,
      mul_comm r c, mul_comm f c, mul_dvd_mul_iff_left hc0] at h1'
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h1')
  have hsurj : Function.Surjective toHom := fun Φ ↦ by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (Φ 1)
    have hfs : f • Φ 1 = 0 := by
      rw [← map_smul]
      have hf1 : f • (1 : K[X] ⧸ Ideal.span {f}) = 0 := by
        change Ideal.Quotient.mk (Ideal.span {f}) (f * 1) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨1, rfl⟩)
      rw [hf1, map_zero]
    rw [← hs] at hfs
    change Ideal.Quotient.mk (Ideal.span {g}) (f * s) = 0 at hfs
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hfc,
      mul_dvd_mul_iff_left hf] at hfs
    obtain ⟨r, rfl⟩ := hfs
    refine ⟨Ideal.Quotient.mk (Ideal.span {f}) r, quotient_mk_ext ?_⟩
    have h1' : toHom (Ideal.Quotient.mk (Ideal.span {f}) r) 1 =
        embed (Ideal.Quotient.mk (Ideal.span {f}) r) := by
      change LinearMap.toSpanSingleton K[X] (K[X] ⧸ Ideal.span {g})
        (embed (Ideal.Quotient.mk (Ideal.span {f}) r)) 1 = _
      rw [LinearMap.toSpanSingleton_apply, one_smul]
    rw [h1', hembed r, mul_comm r c, ← hs]
  LinearEquiv.ofBijective toHom ⟨hinj, hsurj⟩

private lemma finrank_hom_quotient_min {K : Type*} [Field K] {n : ℕ} (q : Fin n → K[X])
    (hq_ne : ∀ i, q i ≠ 0) (hq_dvd : ∀ i j : Fin n, i ≤ j → q i ∣ q j) (i j : Fin n) :
    FiniteDimensional K ((K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i})) ∧
      Module.finrank K ((K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i})) =
        (q (min i j)).natDegree := by
  rcases le_total i j with hij | hji
  · have hmin : min i j = i := min_eq_left hij
    have heq := homQuotientEquivOfDvdRight (K := K) (hq_dvd i j hij)
    have : FiniteDimensional K (K[X] ⧸ Ideal.span {q i}) :=
      finiteDimensional_quotient_span (hq_ne i)
    refine ⟨heq.symm.finiteDimensional, ?_⟩
    rw [heq.finrank_eq, finrank_quotient_span_eq_natDegree, hmin]
  · have hmin : min i j = j := min_eq_right hji
    have heq := homQuotientEquivOfDvdLeft (K := K) (hq_ne j) (hq_ne i) (hq_dvd j i hji)
    have : FiniteDimensional K (K[X] ⧸ Ideal.span {q j}) :=
      finiteDimensional_quotient_span (hq_ne j)
    refine ⟨heq.finiteDimensional, ?_⟩
    rw [← heq.finrank_eq, finrank_quotient_span_eq_natDegree, hmin]

private lemma card_fin_prod_min_eq (n : ℕ) (k : Fin n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ min p.1 p.2 = k).card =
      2 * n - 2 * k.1 - 1 := by
  let s₁ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = k ∧ k ≤ p.2
  let s₂ : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 = k ∧ k < p.1
  have hunion :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ min p.1 p.2 = k) = s₁ ∪ s₂ := by
    ext ⟨i, j⟩
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [min_eq_left hij.le]
      constructor
      · rintro rfl; exact Or.inl ⟨rfl, hij.le⟩
      · rintro (⟨rfl, _⟩ | ⟨rfl, hki⟩)
        · exact rfl
        · exact absurd hij (lt_asymm hki)
    · rw [min_self]
      constructor
      · rintro rfl; exact Or.inl ⟨rfl, le_rfl⟩
      · rintro (⟨rfl, _⟩ | ⟨rfl, hki⟩)
        · exact rfl
        · exact absurd hki (lt_irrefl _)
    · rw [min_eq_right hji.le]
      constructor
      · rintro rfl; exact Or.inr ⟨rfl, hji⟩
      · rintro (⟨rfl, hkj⟩ | ⟨rfl, _⟩)
        · exact absurd hji (not_lt_of_ge hkj)
        · exact rfl
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun ⟨i, j⟩ h₁ h₂ ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    omega
  have hc₁ : s₁.card = n - k.1 := by
    have heq : s₁ ≃ Fin (n - k.1) :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨j.1 - k.1, by
          simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at h
          have := j.2; omega⟩
        invFun := fun a ↦ ⟨(k, ⟨k.1 + a.1, by have := a.2; omega⟩), by
          simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          omega⟩
        left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ by
          simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at h
          ext <;> simp [h.1]; omega
        right_inv := fun a ↦ by ext; simp }
    rw [← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_fin]
  have hc₂ : s₂.card = n - k.1 - 1 := by
    have heq : s₂ ≃ Fin (n - k.1 - 1) :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i.1 - k.1 - 1, by
          simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at h
          have := i.2; omega⟩
        invFun := fun a ↦ ⟨(⟨k.1 + 1 + a.1, by have := a.2; omega⟩, k), by
          simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          omega⟩
        left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ by
          simp only [s₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at h
          ext <;> simp [h.1]; omega
        right_inv := fun a ↦ by ext; simp; omega }
    rw [← Fintype.card_coe, Fintype.card_congr heq, Fintype.card_fin]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc₁, hc₂]
  have hk : k.1 < n := k.2
  omega

private lemma sum_fin_prod_min {n : ℕ} (d : Fin n → ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, d (min i j) = ∑ k : Fin n, (2 * n - 2 * k.1 - 1) * d k := by
  calc ∑ i : Fin n, ∑ j : Fin n, d (min i j)
      = ∑ p : Fin n × Fin n, d (min p.1 p.2) :=
        (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ d (min p.1 p.2))).symm
    _ = ∑ k : Fin n, ∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ min p.1 p.2 = k),
          d k := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n × Fin n))
          (fun p : Fin n × Fin n ↦ min p.1 p.2) (fun p ↦ d (min p.1 p.2))]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ k : Fin n, (2 * n - 2 * k.1 - 1) * d k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, card_fin_prod_min_eq n k]

/-- **Adkins–Weintraub Theorem 5.15 (Endomorphism Centralizer Dimension Formula).**
If `Module.AEval' f` is `K[X]`-linearly isomorphic to `⨁ i : Fin n, K[X] ⧸ Ideal.span {q i}`
for nonzero polynomials `q i` forming a divisibility chain (`q i ∣ q j` for `i ≤ j`), then
`Module.finrank K (Module.End.centralizerSubalgebra f) =
  ∑ i : Fin n, (2 * n - 2 * i.1 - 1) * (q i).natDegree`. -/
theorem finrank_centralizer_eq_sum_invariantFactor_natDegree {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (f : Module.End K V) {n : ℕ} (q : Fin n → K[X])
    (hq_ne : ∀ i, q i ≠ 0) (hq_dvd : ∀ i j : Fin n, i ≤ j → q i ∣ q j)
    (e : Module.AEval' f ≃ₗ[K[X]] ⨁ i : Fin n, K[X] ⧸ Ideal.span {q i}) :
    Module.finrank K (centralizerSubalgebra f) =
      ∑ i : Fin n, (2 * n - 2 * i.1 - 1) * (q i).natDegree := by
  let ePi : Module.AEval' f ≃ₗ[K[X]] ∀ i : Fin n, K[X] ⧸ Ideal.span {q i} :=
    e.trans (DirectSum.linearEquivFunOnFintype K[X] (Fin n) fun i ↦ K[X] ⧸ Ideal.span {q i})
  let eTotal : centralizerSubalgebra f ≃ₗ[K]
      ∀ i j : Fin n, (K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i}) :=
    (centralizerSubalgebraAlgEquivAEval f).toLinearEquiv.trans <|
      (ePi.conjAlgEquiv K).toLinearEquiv.trans <|
        endPiLinearEquivMatrix K fun i : Fin n ↦ K[X] ⧸ Ideal.span {q i}
  have : ∀ i j : Fin n, FiniteDimensional K
      ((K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i})) :=
    fun i j ↦ (finrank_hom_quotient_min q hq_ne hq_dvd i j).1
  have hFree1 : ∀ i : Fin n, Module.Free K
      (∀ j : Fin n, (K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i})) :=
    fun i ↦ Module.Free.of_divisionRing K
      (∀ j : Fin n, (K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i}))
  have hFree2 : ∀ i j : Fin n,
      Module.Free K ((K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i})) :=
    fun i j ↦ Module.Free.of_divisionRing K
      ((K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i}))
  rw [eTotal.finrank_eq, Module.finrank_pi_fintype]
  calc ∑ i : Fin n,
          Module.finrank K
            (∀ j : Fin n, (K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i}))
      = ∑ i : Fin n, ∑ j : Fin n, Module.finrank K
          ((K[X] ⧸ Ideal.span {q j}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {q i})) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Module.finrank_pi_fintype K
    _ = ∑ i : Fin n, ∑ j : Fin n, (q (min i j)).natDegree := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        exact (finrank_hom_quotient_min q hq_ne hq_dvd i j).2
    _ = ∑ i : Fin n, (2 * n - 2 * i.1 - 1) * (q i).natDegree :=
        sum_fin_prod_min fun k ↦ (q k).natDegree

end CentralizerDimension

end Module.End

/-! ### Matrix centralizer dimension formula, bounds, and scalar characterization -/

namespace Matrix

section Theorem515AndBounds

/-- **Adkins–Weintraub Theorem 5.15 (Matrix Centralizer Dimension Formula).**
If `Module.AEval' A.mulVecLin` is `K[X]`-linearly isomorphic to
`⨁ i : Fin n, K[X] ⧸ Ideal.span {q i}` for nonzero polynomials `q i` with `q i ∣ q j` for
`i ≤ j`, then
`Module.finrank K (Matrix.centralizerSubalgebra A) =
  ∑ i : Fin n, (2 * n - 2 * i.1 - 1) * (q i).natDegree`. -/
theorem finrank_centralizerSubalgebra_eq_sum_invariantFactor {K : Type*} [Field K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (q : Fin n → K[X])
    (hq_ne : ∀ i, q i ≠ 0) (hq_dvd : ∀ i j : Fin n, i ≤ j → q i ∣ q j)
    (e : Module.AEval' A.mulVecLin ≃ₗ[K[X]] ⨁ i : Fin n, K[X] ⧸ Ideal.span {q i}) :
    Module.finrank K (centralizerSubalgebra A) =
      ∑ i : Fin n, (2 * n - 2 * i.1 - 1) * (q i).natDegree := by
  rw [finrank_centralizerSubalgebra_eq_end]
  exact Module.End.finrank_centralizer_eq_sum_invariantFactor_natDegree
    A.mulVecLin q hq_ne hq_dvd e

/-- For any `n × n` matrix `A` over a field `K`, the centralizer `Matrix.centralizerSubalgebra A`
has `K`-dimension at least `n`. -/
theorem finrank_centralizerSubalgebra_ge {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    n ≤ Module.finrank K (centralizerSubalgebra A) := by
  obtain ⟨q, hq_monic, hq_dvd, hdeg, ⟨e⟩⟩ :=
    Module.End.exists_invariantFactors A.mulVecLin
  have hn : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  let q' : Fin n → K[X] := fun i ↦ q (Fin.cast hn.symm i)
  have hq'_ne : ∀ i, q' i ≠ 0 := fun i ↦ (hq_monic (Fin.cast hn.symm i)).ne_zero
  have hq'_dvd : ∀ i j : Fin n, i ≤ j → q' i ∣ q' j := fun i j hij ↦
    hq_dvd (Fin.cast hn.symm i) (Fin.cast hn.symm j) hij
  have e' : Module.AEval' A.mulVecLin ≃ₗ[K[X]] ⨁ i : Fin n, K[X] ⧸ Ideal.span {q' i} :=
    e.trans (DirectSum.lequivCongrLeft K[X] (finCongr hn))
  rw [finrank_centralizerSubalgebra_eq_sum_invariantFactor A q' hq'_ne hq'_dvd e']
  have hdeg' : ∑ i : Fin n, (q' i).natDegree = n := by
    have hsum : ∑ i : Fin (Module.finrank K (Fin n → K)), (q i).natDegree =
        ∑ i : Fin n, (q' i).natDegree :=
      Fintype.sum_equiv (finCongr hn) (fun i ↦ (q i).natDegree)
        (fun i ↦ (q' i).natDegree) fun i ↦ by simp [q']
    rw [← hsum, hdeg, hn]
  calc n = ∑ i : Fin n, (q' i).natDegree := hdeg'.symm
    _ ≤ ∑ i : Fin n, (2 * n - 2 * i.1 - 1) * (q' i).natDegree := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : i.1 < n := i.2
        exact Nat.le_mul_of_pos_left _ (by omega)

/-- For any `n × n` matrix `A` over a field `K`, the centralizer `Matrix.centralizerSubalgebra A`
has `K`-dimension at most `n ^ 2`. -/
theorem finrank_centralizerSubalgebra_le_sq {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (centralizerSubalgebra A) ≤ n ^ 2 := by
  have hle : Module.finrank K (centralizerSubalgebra A).toSubmodule ≤
      Module.finrank K (Matrix (Fin n) (Fin n) K) :=
    Submodule.finrank_le _
  rwa [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at hle

/-- For `0 < n`, an `n × n` matrix `A` over a field `K` has centralizer dimension `n ^ 2` if and
only if `A` is a scalar matrix `c • 1`. -/
theorem finrank_centralizerSubalgebra_eq_sq_iff {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (centralizerSubalgebra A) = n ^ 2 ↔ ∃ c : K, A = c • 1 := by
  have hfull : Module.finrank K (Matrix (Fin n) (Fin n) K) = n ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  constructor
  · intro hdim
    have htop : (centralizerSubalgebra A).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hdim.trans hfull.symm)
    have hcomm : ∀ X : Matrix (Fin n) (Fin n) K, A * X = X * A := fun X ↦
      (mem_centralizerSubalgebra_iff A X).mp <| by
        change X ∈ (centralizerSubalgebra A).toSubmodule
        rw [htop]
        exact Submodule.mem_top
    let i₀ : Fin n := ⟨0, hn⟩
    refine ⟨A i₀ i₀, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsingle := congrFun (congrFun (hcomm (Matrix.single i₀ i (1 : K))) i₀) i
      rw [Matrix.mul_apply, Matrix.mul_apply] at hsingle
      have hl : (∑ k : Fin n, A i₀ k * Matrix.single i₀ i (1 : K) k i) = A i₀ i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hki
          simp [Ne.symm hki]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      have hr : (∑ k : Fin n, Matrix.single i₀ i (1 : K) i₀ k * A k i) = A i i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hl, hr] at hsingle
      simp [Matrix.smul_apply, hsingle]
    · have hsingle := congrFun (congrFun (hcomm (Matrix.single j j (1 : K))) i) j
      rw [Matrix.mul_apply, Matrix.mul_apply] at hsingle
      have hl : (∑ k : Fin n, A i k * Matrix.single j j (1 : K) k j) = A i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [Ne.symm hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hr : (∑ k : Fin n, Matrix.single j j (1 : K) i k * A k j) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          simp only [Matrix.single_apply]
          split_ifs with h
          · exact absurd h.1.symm hij
          · rw [zero_mul]
      rw [hl, hr] at hsingle
      simp [Matrix.smul_apply, hij, hsingle]
  · rintro ⟨c, rfl⟩
    have htop :
        (centralizerSubalgebra (c • 1 : Matrix (Fin n) (Fin n) K)).toSubmodule = ⊤ := by
      rw [eq_top_iff]
      intro X _
      change X ∈ centralizerSubalgebra (c • 1 : Matrix (Fin n) (Fin n) K)
      rw [mem_centralizerSubalgebra_iff, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    change
      Module.finrank K (centralizerSubalgebra (c • 1 : Matrix (Fin n) (Fin n) K)).toSubmodule =
        n ^ 2
    rw [htop, finrank_top, hfull]

/-- The centralizer of the `n × n` identity matrix over a field `K` has dimension `n ^ 2`. -/
theorem finrank_centralizerSubalgebra_one {K : Type*} [Field K] (n : ℕ) :
    Module.finrank K (centralizerSubalgebra (1 : Matrix (Fin n) (Fin n) K)) = n ^ 2 := by
  have hfull : Module.finrank K (Matrix (Fin n) (Fin n) K) = n ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  have htop : (centralizerSubalgebra (1 : Matrix (Fin n) (Fin n) K)).toSubmodule = ⊤ := by
    rw [eq_top_iff]
    intro X _
    change X ∈ centralizerSubalgebra (1 : Matrix (Fin n) (Fin n) K)
    rw [mem_centralizerSubalgebra_iff, one_mul, mul_one]
  change Module.finrank K
    (centralizerSubalgebra (1 : Matrix (Fin n) (Fin n) K)).toSubmodule = n ^ 2
  rw [htop, finrank_top, hfull]

/-- The `2 × 2` nilpotent Jordan block `!![0, 1; 0, 0]` over `ℚ` has centralizer dimension `2`,
attaining the lower bound `n = 2` strictly below `n ^ 2 = 4`. -/
theorem finrank_centralizerSubalgebra_jordan2_rat :
    Module.finrank ℚ (centralizerSubalgebra !![(0 : ℚ), 1; 0, 0]) = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![(0 : ℚ), 1; 0, 0]
  let e : centralizerSubalgebra A ≃ₗ[ℚ] ℚ × ℚ :=
    { toFun := fun X ↦ (X.1 0 0, X.1 0 1)
      invFun := fun p ↦ ⟨!![p.1, p.2; 0, p.1], by
        rw [mem_centralizerSubalgebra_iff]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun X ↦ Subtype.ext <| by
        have hcomm := (mem_centralizerSubalgebra_iff A X.1).mp X.2
        have h10 : X.1 1 0 = 0 := by
          have h := congrFun (congrFun hcomm 0) 0
          simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using h
        have h11 : X.1 1 1 = X.1 0 0 := by
          have h := congrFun (congrFun hcomm 0) 1
          simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using h
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h10, h11]
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

end Theorem515AndBounds

end Matrix
