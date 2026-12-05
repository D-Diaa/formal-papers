module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Universal Hasse--Witt Determinant, Irreducibility, and Scheme-Theoretic Ordinary Reducedness

Commutative-algebraic and scheme-theoretic foundations of the universal Hasse--Witt determinant
divisor and the affine ordinary open locus (Katz 1973, Springer LNM 350, Wedhorn 1999,
*Math. Ann.* 313, Goldring--Koskivirta 2019, *Invent. Math.* 217):

1. **Universal Hasse--Witt matrix and determinant** (`universalMatrix`, `universalHasseDet`,
   `evalMatrixAlgHom`, `evalMatrixHom`, `evalDiagHom`): polynomial representation
   $\det(X_{i,j}) \in k[X_{i,j}]_{1 \le i, j \le r}$, universal specialization to $\det A$ for any
   $A \in M_r(R)$, diagonal specialization to $\prod_i X_i$, nonvanishing over nontrivial rings,
   homogeneity of degree $r$, and exact total degree $r$.
2. **Single-variable Laplace cofactor linearity** (`varSplitEquiv`, `varSplitPolyEquiv`,
   `universalCofactorEmbed`, `varSplitPolyEquiv_universalHasseDet`): isolating any matrix entry
   $X_{(i_0, j_0)}$ expresses $\det(X_{i,j})$ as a degree-$1$ univariate polynomial whose leading
   coefficient is $(-1)^{i_0 + j_0}$ times the $(r - 1) \times (r - 1)$ universal determinant in
   the complementary minor variables.
3. **Irreducibility, squarefreeness, primality, and scheme-theoretic reducedness**
   (`irreducible_universalHasseDet_of_isDomain`, `irreducible_universalHasseDet`,
   `squarefree_universalHasseDet`, `isPrime_span_universalHasseDet`,
   `isReduced_quotient_universalHasseDet`, `isDomain_quotient_universalHasseDet`): induction on $r$
   proves that $\det(X_{i,j})$ is irreducible over any integral domain (and prime in the UFD
   $k[X_{i,j}]$ over any field $k$) for $r \ge 1$, hence squarefree with radical principal ideal
   and reduced coordinate quotient $k[X_{i,j}] / (\det(X_{i,j}))$.
4. **Affine ordinary open locus** (`OrdinaryLocusRing`, `ordinaryUniversalGL`,
   `ordinaryLiftHom`, `subsingleton_localizationAway_det_iff`): universal property of
   $\mathrm{Localization.Away}(\det A)$, canonical $\mathrm{GL}_r$-invertibility of $A$ over the
   ordinary localization, and nilradical criterion for empty ordinary locus.
5. **Concrete witnesses and sharpness counterexamples** (`zmod3RankOneOrdMatrix_properties`,
   `not_irreducible_universalHasseDet_zero`, `not_irreducible_universalHasseDet_prod_zmod2`):
   rank-$1$ and rank-$2$ specializations over $\mathbb{Z}/3\mathbb{Z}$ and $\mathbb{Z}/5\mathbb{Z}$,
   plus sharpness of $r \ge 1$ and of the integral-domain hypothesis on $k$.

## Main declarations

* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.universalMatrix`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.universalHasseDet`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.evalMatrixHom`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.evalDiagHom`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isHomogeneous_universalHasseDet`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.totalDegree_universalHasseDet`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.varSplitPolyEquiv_universalHasseDet`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.degree_varSplitPolyEquiv_universalHasseDet`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.irreducible_universalHasseDet_of_isDomain`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.irreducible_universalHasseDet`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.squarefree_universalHasseDet`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isPrime_span_universalHasseDet`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isReduced_quotient_universalHasseDet`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.OrdinaryLocusRing`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_algebraMap_det_ordinaryLocus`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.ordinaryUniversalGL`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.ordinaryLift_unique`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_algebraMap_ordinary_iff`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.subsingleton_localizationAway_det_iff`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.nontrivial_localizationAway_det_iff`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.VerschiebungRankLocus

open Finset Matrix MvPolynomial

/-! ### Part 1: Universal Hasse--Witt Matrix, Specialization, and Degree -/

section UniversalDeterminant

/-- The universal $r \times r$ matrix $(X_{(i, j)})_{i, j \in \mathrm{Fin}\,r}$ over the polynomial
ring $k[X_{i,j}]$. -/
noncomputable def universalMatrix (r : ℕ) (k : Type*) [CommRing k] :
    Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) k) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

@[scoped simp] theorem universalMatrix_apply (r : ℕ) (k : Type*) [CommRing k] (i j : Fin r) :
    universalMatrix r k i j = MvPolynomial.X (i, j) := rfl

/-- The universal $r \times r$ Hasse--Witt determinant polynomial
$\det(X_{(i, j)}) \in k[X_{(i, j)}]_{i, j \in \mathrm{Fin}\,r}$. -/
noncomputable def universalHasseDet (r : ℕ) (k : Type*) [CommRing k] :
    MvPolynomial (Fin r × Fin r) k :=
  (Matrix.of fun i j ↦ MvPolynomial.X (i, j)).det

theorem universalHasseDet_def (r : ℕ) (k : Type*) [CommRing k] :
    universalHasseDet r k = (Matrix.of fun i j ↦ MvPolynomial.X (i, j)).det := rfl

theorem universalHasseDet_eq_det_universalMatrix (r : ℕ) (k : Type*) [CommRing k] :
    universalHasseDet r k = (universalMatrix r k).det := rfl

@[scoped simp] theorem universalHasseDet_zero (k : Type*) [CommRing k] :
    universalHasseDet 0 k = 1 := by
  simp [universalHasseDet]

theorem universalHasseDet_one (k : Type*) [CommRing k] :
    universalHasseDet 1 k = MvPolynomial.X ((0 : Fin 1), (0 : Fin 1)) := by
  rw [universalHasseDet, Matrix.det_fin_one]
  rfl

theorem universalHasseDet_two (k : Type*) [CommRing k] :
    universalHasseDet 2 k =
      MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) * MvPolynomial.X ((1 : Fin 2), (1 : Fin 2)) -
        MvPolynomial.X ((0 : Fin 2), (1 : Fin 2)) * MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)) := by
  rw [universalHasseDet, Matrix.det_fin_two]
  rfl

/-- Universal $k$-algebra specialization homomorphism $k[X_{i,j}] \toₐ[k] R$ sending each
coordinate variable $X_{(i, j)}$ to the matrix entry $A_{i, j}$. -/
noncomputable def evalMatrixAlgHom {r : ℕ} {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (A : Matrix (Fin r) (Fin r) R) : MvPolynomial (Fin r × Fin r) k →ₐ[k] R :=
  MvPolynomial.aeval (fun ij : Fin r × Fin r ↦ A ij.1 ij.2)

@[scoped simp]
theorem evalMatrixAlgHom_X {r : ℕ} {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    evalMatrixAlgHom (k := k) A (MvPolynomial.X (i, j)) = A i j := by
  simp [evalMatrixAlgHom]

/-- Universal ring homomorphism $k[X_{i,j}] \to+* R$ specializing $X_{(i, j)} \mapsto A_{i, j}$ for
$A \in M_r(R)$ over a $k$-algebra $R$ (including $R = k$). -/
noncomputable def evalMatrixHom {r : ℕ} {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (A : Matrix (Fin r) (Fin r) R) : MvPolynomial (Fin r × Fin r) k →+* R :=
  (evalMatrixAlgHom (k := k) A).toRingHom

@[scoped simp] theorem evalMatrixHom_X {r : ℕ} {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    evalMatrixHom (k := k) A (MvPolynomial.X (i, j)) = A i j := by
  simp [evalMatrixHom]

@[scoped simp] theorem evalMatrixHom_C {r : ℕ} {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (A : Matrix (Fin r) (Fin r) R) (c : k) :
    evalMatrixHom (k := k) A (MvPolynomial.C c) = algebraMap k R c := by
  simp [evalMatrixHom, evalMatrixAlgHom]

theorem mapMatrix_evalMatrixHom_universalMatrix {r : ℕ} {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (A : Matrix (Fin r) (Fin r) R) :
    (evalMatrixHom (k := k) A).mapMatrix (universalMatrix r k) = A := by
  ext i j
  exact evalMatrixHom_X A i j

/-- Specializing `universalHasseDet r k` at any $r \times r$ matrix $A \in M_r(R)$ recovers
`A.det`. -/
@[scoped simp] theorem evalMatrixHom_universalHasseDet {r : ℕ} {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (A : Matrix (Fin r) (Fin r) R) :
    evalMatrixHom (k := k) A (universalHasseDet r k) = A.det := by
  rw [universalHasseDet_eq_det_universalMatrix, RingHom.map_det,
    mapMatrix_evalMatrixHom_universalMatrix]

@[scoped simp] theorem evalMatrixAlgHom_universalHasseDet {r : ℕ} {k R : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (A : Matrix (Fin r) (Fin r) R) :
    evalMatrixAlgHom (k := k) A (universalHasseDet r k) = A.det :=
  evalMatrixHom_universalHasseDet A

/-- Naturality of `universalHasseDet` under coefficient ring homomorphisms $\varphi : k \to+* k'$.
-/
theorem map_universalHasseDet (r : ℕ) {k k' : Type*} [CommRing k] [CommRing k'] (φ : k →+* k') :
    MvPolynomial.map φ (universalHasseDet r k) = universalHasseDet r k' := by
  rw [universalHasseDet_eq_det_universalMatrix, RingHom.map_det (MvPolynomial.map φ)]
  congr 1
  ext i j
  simp [universalMatrix]

/-- Diagonal specialization homomorphism $k[X_{i,j}] \to+* k[X_1, \dots, X_r]$ sending
$X_{(i, i)} \mapsto X_i$ and $X_{(i, j)} \mapsto 0$ for $i \ne j$. -/
noncomputable def evalDiagHom (r : ℕ) (k : Type*) [CommRing k] :
    MvPolynomial (Fin r × Fin r) k →+* MvPolynomial (Fin r) k :=
  evalMatrixHom (k := k) (Matrix.diagonal fun i : Fin r ↦ MvPolynomial.X i)

@[scoped simp] theorem evalDiagHom_X_same (r : ℕ) (k : Type*) [CommRing k] (i : Fin r) :
    evalDiagHom r k (MvPolynomial.X (i, i)) = MvPolynomial.X i := by
  simp [evalDiagHom]

theorem evalDiagHom_X_ne (r : ℕ) (k : Type*) [CommRing k] {i j : Fin r} (hij : i ≠ j) :
    evalDiagHom r k (MvPolynomial.X (i, j)) = 0 := by
  simp [evalDiagHom, Matrix.diagonal_apply_ne _ hij]

/-- Under diagonal specialization, `universalHasseDet r k` maps to the monomial product
$\prod_{i \in \mathrm{Fin}\,r} X_i$. -/
@[scoped simp] theorem evalDiagHom_universalHasseDet (r : ℕ) (k : Type*) [CommRing k] :
    evalDiagHom r k (universalHasseDet r k) = ∏ i : Fin r, MvPolynomial.X i := by
  rw [evalDiagHom, evalMatrixHom_universalHasseDet, Matrix.det_diagonal]

/-- Specializing at the identity matrix $I_r \in M_r(k)$ sends `universalHasseDet r k` to $1$. -/
theorem evalMatrixHom_one_universalHasseDet (r : ℕ) (k : Type*) [CommRing k] :
    evalMatrixHom (k := k) (1 : Matrix (Fin r) (Fin r) k) (universalHasseDet r k) = 1 := by
  rw [evalMatrixHom_universalHasseDet, Matrix.det_one]

/-- Over any nontrivial commutative ring $k$, `universalHasseDet r k` is nonzero. -/
theorem universalHasseDet_ne_zero (r : ℕ) (k : Type*) [CommRing k] [Nontrivial k] :
    universalHasseDet r k ≠ 0 := by
  intro hz
  have h1 : (1 : k) = 0 := by
    calc (1 : k)
        = evalMatrixHom (k := k) (1 : Matrix (Fin r) (Fin r) k) (universalHasseDet r k) :=
            (evalMatrixHom_one_universalHasseDet r k).symm
      _ = evalMatrixHom (k := k) (1 : Matrix (Fin r) (Fin r) k) 0 := by rw [hz]
      _ = 0 := map_zero _
  exact one_ne_zero h1

/-- `universalHasseDet r k` is a homogeneous multivariate polynomial of degree $r$. -/
theorem isHomogeneous_universalHasseDet (r : ℕ) (k : Type*) [CommRing k] :
    MvPolynomial.IsHomogeneous (universalHasseDet r k) r := by
  rw [universalHasseDet, Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ r fun σ _ ↦ ?_
  have hsign : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r × Fin r) k)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : k) := by
    simp
  rw [hsign]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod : MvPolynomial.IsHomogeneous
      (∏ i ∈ (Finset.univ : Finset (Fin r)), MvPolynomial.X (σ i, i))
      (∑ _i ∈ (Finset.univ : Finset (Fin r)), 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin r ↦ MvPolynomial.X (σ i, i)) (fun _ ↦ 1)
      fun i _ ↦ MvPolynomial.isHomogeneous_X k (σ i, i)
  simpa using hprod

/-- Over any nontrivial commutative ring $k$, the total degree of `universalHasseDet r k` is $r$. -/
@[scoped simp] theorem totalDegree_universalHasseDet (r : ℕ) (k : Type*)
    [CommRing k] [Nontrivial k] :
    (universalHasseDet r k).totalDegree = r :=
  (isHomogeneous_universalHasseDet r k).totalDegree (universalHasseDet_ne_zero r k)

/-- For $r \ge 1$ over any nontrivial commutative ring $k$, `universalHasseDet r k` has zero
constant coefficient and hence is not a unit in $k[X_{i,j}]$. -/
theorem coeff_zero_universalHasseDet_of_pos {r : ℕ} (hr : 1 ≤ r) (k : Type*) [CommRing k] :
    (universalHasseDet r k).coeff 0 = 0 := by
  refine (isHomogeneous_universalHasseDet r k).coeff_eq_zero ?_
  simp
  omega

theorem not_isUnit_universalHasseDet {r : ℕ} (hr : 1 ≤ r) (k : Type*)
    [CommRing k] [Nontrivial k] :
    ¬ IsUnit (universalHasseDet r k) := by
  intro hu
  have heval : IsUnit (evalMatrixHom (k := k) (0 : Matrix (Fin r) (Fin r) k)
      (universalHasseDet r k)) :=
    hu.map (evalMatrixHom (k := k) (0 : Matrix (Fin r) (Fin r) k)).toMonoidHom
  have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [evalMatrixHom_universalHasseDet, Matrix.det_zero] at heval
  exact not_isUnit_zero heval

end UniversalDeterminant

/-! ### Part 2: Single-Variable Laplace Cofactor Expansion -/

section CofactorLinearity

/-- Equivalence isolating a chosen index $x_0 \in \alpha$ as `none` and mapping all $x \ne x_0$ to
`some ⟨x, h⟩`. -/
def varSplitEquiv {α : Type*} [DecidableEq α] (x₀ : α) :
    α ≃ Option {x : α // x ≠ x₀} where
  toFun x := if h : x = x₀ then none else some ⟨x, h⟩
  invFun o := match o with
    | none => x₀
    | some y => y.1
  left_inv x := by
    by_cases h : x = x₀
    · simp [h]
    · simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some y => simp [y.2]

@[scoped simp] theorem varSplitEquiv_self {α : Type*} [DecidableEq α] (x₀ : α) :
    varSplitEquiv x₀ x₀ = none := by
  simp [varSplitEquiv]

@[scoped simp] theorem varSplitEquiv_ne {α : Type*} [DecidableEq α] (x₀ : α) {x : α} (h : x ≠ x₀) :
    varSplitEquiv x₀ x = some ⟨x, h⟩ := by
  simp [varSplitEquiv, h]

/-- $k$-algebra isomorphism $k[X_{i,j}] \simeq_k B_{i_0, j_0}[T]$ viewing $k[X_{i,j}]$ as a
univariate polynomial ring in $T = X_{(i_0, j_0)}$ over the polynomial ring in all remaining matrix
variables $\{ (i, j) \ne (i_0, j_0) \}$. -/
noncomputable def varSplitPolyEquiv {r : ℕ} (k : Type*) [CommRing k]
    (ij₀ : Fin (r + 1) × Fin (r + 1)) :
    MvPolynomial (Fin (r + 1) × Fin (r + 1)) k ≃ₐ[k]
      Polynomial (MvPolynomial {ij : Fin (r + 1) × Fin (r + 1) // ij ≠ ij₀} k) :=
  (MvPolynomial.renameEquiv k (varSplitEquiv ij₀)).trans
    (MvPolynomial.optionEquivLeft k {ij : Fin (r + 1) × Fin (r + 1) // ij ≠ ij₀})

@[scoped simp] theorem varSplitPolyEquiv_X_self {r : ℕ} (k : Type*) [CommRing k]
    (ij₀ : Fin (r + 1) × Fin (r + 1)) :
    varSplitPolyEquiv k ij₀ (MvPolynomial.X ij₀) = Polynomial.X := by
  simp [varSplitPolyEquiv]

@[scoped simp] theorem varSplitPolyEquiv_X_ne {r : ℕ} (k : Type*) [CommRing k]
    (ij₀ : Fin (r + 1) × Fin (r + 1)) {ij : Fin (r + 1) × Fin (r + 1)} (h : ij ≠ ij₀) :
    varSplitPolyEquiv k ij₀ (MvPolynomial.X ij) = Polynomial.C (MvPolynomial.X ⟨ij, h⟩) := by
  simp [varSplitPolyEquiv, h]

@[scoped simp] theorem varSplitPolyEquiv_C {r : ℕ} (k : Type*) [CommRing k]
    (ij₀ : Fin (r + 1) × Fin (r + 1)) (c : k) :
    varSplitPolyEquiv k ij₀ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [varSplitPolyEquiv]

/-- Injective embedding of the $r \times r$ minor indices into the complement of $(i_0, j)$ inside
$\mathrm{Fin}(r + 1) \times \mathrm{Fin}(r + 1)$ for any $j$ (using $i_0.\mathrm{succAbove}(a) \ne
i_0$). -/
def minorVarEmbed {r : ℕ} (i₀ j₀ j : Fin (r + 1)) (ab : Fin r × Fin r) :
    {ij : Fin (r + 1) × Fin (r + 1) // ij ≠ (i₀, j₀)} :=
  ⟨(i₀.succAbove ab.1, j.succAbove ab.2), fun h ↦
    Fin.succAbove_ne i₀ ab.1 (congrArg Prod.fst h)⟩

theorem minorVarEmbed_injective {r : ℕ} (i₀ j₀ j : Fin (r + 1)) :
    Function.Injective (minorVarEmbed i₀ j₀ j) := by
  intro ab₁ ab₂ h
  have h1 : i₀.succAbove ab₁.1 = i₀.succAbove ab₂.1 :=
    congrArg (fun x ↦ x.1.1) h
  have h2 : j.succAbove ab₁.2 = j.succAbove ab₂.2 :=
    congrArg (fun x ↦ x.1.2) h
  exact Prod.ext (Fin.succAbove_right_injective h1) (Fin.succAbove_right_injective h2)

/-- Canonical polynomial lift of `universalHasseDet r k` into the coefficient ring of
`varSplitPolyEquiv k (i₀, j₀)` corresponding to the $(i_0, j)$-minor. -/
noncomputable def universalCofactorEmbed {r : ℕ} (k : Type*) [CommRing k]
    (i₀ j₀ j : Fin (r + 1)) :
    MvPolynomial {ij : Fin (r + 1) × Fin (r + 1) // ij ≠ (i₀, j₀)} k :=
  MvPolynomial.rename (minorVarEmbed i₀ j₀ j) (universalHasseDet r k)

private theorem varSplitPolyEquiv_minor_det {r : ℕ} (k : Type*) [CommRing k]
    (i₀ j₀ j : Fin (r + 1)) :
    varSplitPolyEquiv k (i₀, j₀)
      (((universalMatrix (r + 1) k).submatrix i₀.succAbove j.succAbove).det) =
      Polynomial.C (universalCofactorEmbed k i₀ j₀ j) := by
  have hdet_sub :
      ((universalMatrix (r + 1) k).submatrix i₀.succAbove j.succAbove).det =
        MvPolynomial.rename (fun ab : Fin r × Fin r ↦ (i₀.succAbove ab.1, j.succAbove ab.2))
          (universalHasseDet r k) := by
    rw [universalHasseDet_eq_det_universalMatrix,
      AlgHom.map_det (MvPolynomial.rename
        (fun ab : Fin r × Fin r ↦ (i₀.succAbove ab.1, j.succAbove ab.2)))]
    congr 1
    ext a b
    simp [universalMatrix]
  rw [hdet_sub, universalCofactorEmbed]
  have hcomp :
      (varSplitPolyEquiv k (i₀, j₀)).toAlgHom.comp
          (MvPolynomial.rename fun ab : Fin r × Fin r ↦ (i₀.succAbove ab.1, j.succAbove ab.2)) =
        (Polynomial.CAlgHom.comp (MvPolynomial.rename (minorVarEmbed i₀ j₀ j))) := by
    apply MvPolynomial.algHom_ext
    intro ab
    have hne : (i₀.succAbove ab.1, j.succAbove ab.2) ≠ (i₀, j₀) := fun h ↦
      Fin.succAbove_ne i₀ ab.1 (congrArg Prod.fst h)
    simp [minorVarEmbed, hne]
  exact DFunLike.congr_fun hcomp (universalHasseDet r k)

/-- Remainder term in the Laplace row-$i_0$ expansion of `universalHasseDet (r + 1) k` collecting
all columns $j \ne j_0$, lying entirely in the $(i_0, j_0)$-free polynomial subring. -/
noncomputable def universalLaplaceRemainder {r : ℕ} (k : Type*) [CommRing k]
    (i₀ j₀ : Fin (r + 1)) :
    MvPolynomial {ij : Fin (r + 1) × Fin (r + 1) // ij ≠ (i₀, j₀)} k :=
  ∑ x ∈ ((Finset.univ : Finset (Fin (r + 1))).erase j₀).attach,
    (-1) ^ ((i₀ : ℕ) + (x.1 : ℕ)) *
      MvPolynomial.X ⟨(i₀, x.1), fun h ↦
        (Finset.mem_erase.mp x.2).1 (congrArg Prod.snd h)⟩ *
      universalCofactorEmbed k i₀ j₀ x.1

private theorem universalLaplaceRemainder_eq {r : ℕ} (k : Type*) [CommRing k]
    (i₀ j₀ : Fin (r + 1)) :
    Polynomial.C (universalLaplaceRemainder k i₀ j₀) =
      ∑ j ∈ (Finset.univ : Finset (Fin (r + 1))).erase j₀,
        varSplitPolyEquiv k (i₀, j₀)
          ((-1) ^ ((i₀ : ℕ) + (j : ℕ)) * MvPolynomial.X (i₀, j) *
            ((universalMatrix (r + 1) k).submatrix i₀.succAbove j.succAbove).det) := by
  rw [universalLaplaceRemainder, map_sum,
    ← Finset.sum_attach ((Finset.univ : Finset (Fin (r + 1))).erase j₀)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hne : (i₀, x.1) ≠ (i₀, j₀) := fun h ↦
    (Finset.mem_erase.mp x.2).1 (congrArg Prod.snd h)
  simp only [map_mul, map_pow, map_neg, map_one, varSplitPolyEquiv_X_ne k (i₀, j₀) hne,
    varSplitPolyEquiv_minor_det]

/-- **Exact Single-Entry Cofactor Linearity of `universalHasseDet`**:
in any chosen matrix variable $X_{(i_0, j_0)}$, `universalHasseDet (r + 1) k` is linear with
$X$-coefficient $(-1)^{i_0 + j_0} \cdot \mathrm{universalCofactorEmbed}\,k\,i_0\,j_0\,j_0$ and
constant term `universalLaplaceRemainder k i₀ j₀`. -/
theorem varSplitPolyEquiv_universalHasseDet {r : ℕ} (k : Type*) [CommRing k]
    (i₀ j₀ : Fin (r + 1)) :
    varSplitPolyEquiv k (i₀, j₀) (universalHasseDet (r + 1) k) =
      Polynomial.C ((-1) ^ ((i₀ : ℕ) + (j₀ : ℕ)) * universalCofactorEmbed k i₀ j₀ j₀) *
        Polynomial.X +
      Polynomial.C (universalLaplaceRemainder k i₀ j₀) := by
  rw [universalHasseDet_eq_det_universalMatrix, Matrix.det_succ_row _ i₀,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), map_add, map_sum]
  simp only [universalMatrix_apply]
  rw [← universalLaplaceRemainder_eq]
  congr 1
  simp only [map_mul, map_pow, map_neg, map_one,
    varSplitPolyEquiv_X_self, varSplitPolyEquiv_minor_det]
  ring

/-- Over any nontrivial commutative ring $k$, the cofactor coefficient of $X_{(i_0, j_0)}$ in
`universalHasseDet (r + 1) k` is nonzero. -/
theorem cofactorCoeff_ne_zero {r : ℕ} (k : Type*) [CommRing k] [Nontrivial k]
    (i₀ j₀ : Fin (r + 1)) :
    ((-1 : MvPolynomial {ij : Fin (r + 1) × Fin (r + 1) // ij ≠ (i₀, j₀)} k) ^
        ((i₀ : ℕ) + (j₀ : ℕ)) *
      universalCofactorEmbed k i₀ j₀ j₀) ≠ 0 := by
  have hunit : IsUnit ((-1 : MvPolynomial {ij : Fin (r + 1) × Fin (r + 1) // ij ≠ (i₀, j₀)} k) ^
      ((i₀ : ℕ) + (j₀ : ℕ))) := IsUnit.pow _ isUnit_neg_one
  rw [ne_eq, hunit.mul_right_eq_zero]
  have hinj := MvPolynomial.rename_injective (R := k) (minorVarEmbed i₀ j₀ j₀)
    (minorVarEmbed_injective i₀ j₀ j₀)
  intro hz
  apply universalHasseDet_ne_zero r k
  apply hinj
  simpa [universalCofactorEmbed] using hz

/-- Over any nontrivial commutative ring $k$, `universalHasseDet (r + 1) k` has exact univariate
degree $1$ in every matrix coordinate $X_{(i_0, j_0)}$. -/
theorem degree_varSplitPolyEquiv_universalHasseDet {r : ℕ} (k : Type*)
    [CommRing k] [Nontrivial k] (i₀ j₀ : Fin (r + 1)) :
    (varSplitPolyEquiv k (i₀, j₀) (universalHasseDet (r + 1) k)).degree = 1 := by
  rw [varSplitPolyEquiv_universalHasseDet]
  have hc := cofactorCoeff_ne_zero k i₀ j₀
  rw [Polynomial.degree_add_eq_left_of_degree_lt (Polynomial.degree_C_lt_degree_C_mul_X hc),
    Polynomial.degree_C_mul_X hc]

end CofactorLinearity

/-! ### Part 3: Irreducibility, Squarefreeness, and Scheme-Theoretic Reducedness -/

section IrreducibilityAndReducedness

/-- Over an integral domain $R$, a constant polynomial $C(p) \in R[X]$ is irreducible whenever
$p \in R$ is irreducible. -/
theorem irreducible_C_of_isDomain {R : Type*} [CommRing R] [IsDomain R] {p : R}
    (hp : Irreducible p) : Irreducible (Polynomial.C p) := by
  refine ⟨fun hu ↦ hp.not_isUnit (Polynomial.isUnit_C.mp hu), fun f g hfg ↦ ?_⟩
  have hCp : Polynomial.C p ≠ 0 := Polynomial.C_ne_zero.mpr hp.ne_zero
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hCp)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hCp)
  have hdeg : f.natDegree + g.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, Polynomial.natDegree_C]
  have hf_deg : f.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hg_deg : g.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_left hdeg
  rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg,
    Polynomial.eq_C_of_natDegree_eq_zero hg_deg] at hfg ⊢
  rw [← map_mul, Polynomial.C_inj] at hfg
  rcases hp.isUnit_or_isUnit hfg with huf | hug
  · exact Or.inl (huf.map Polynomial.C)
  · exact Or.inr (hug.map Polynomial.C)

private theorem irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (φ : R ≃+* S) {a : R} (ha : Irreducible a) : Irreducible (φ a) := by
  refine ⟨fun hu ↦ ha.not_isUnit ?_, fun b c hbc ↦ ?_⟩
  · simpa using hu.map φ.symm.toRingHom.toMonoidHom
  · have ha_eq : a = φ.symm b * φ.symm c := by
      calc a = φ.symm (φ a) := (φ.symm_apply_apply a).symm
        _ = φ.symm (b * c) := by rw [hbc]
        _ = φ.symm b * φ.symm c := map_mul φ.symm b c
    rcases ha.isUnit_or_isUnit ha_eq with hub | huc
    · have hb : b = φ (φ.symm b) := (φ.apply_symm_apply b).symm
      rw [hb]
      exact Or.inl (hub.map φ.toRingHom.toMonoidHom)
    · have hc : c = φ (φ.symm c) := (φ.apply_symm_apply c).symm
      rw [hc]
      exact Or.inr (huc.map φ.toRingHom.toMonoidHom)

/-- Ring isomorphisms preserve and reflect irreducibility. -/
theorem irreducible_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} :
    Irreducible (e x) ↔ Irreducible x :=
  ⟨fun h ↦ by simpa using irreducible_of_ringEquiv e.symm h, irreducible_of_ringEquiv e⟩

/-- Algebra isomorphisms preserve and reflect irreducibility. -/
theorem irreducible_map_algEquiv {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) {x : R} :
    Irreducible (e x) ↔ Irreducible x :=
  irreducible_map_ringEquiv e.toRingEquiv

private theorem irreducible_mvPolynomial_C_fin (d : ℕ) {R : Type*}
    [CommRing R] [IsDomain R] {p : R} (hp : Irreducible p) :
    Irreducible (MvPolynomial.C p : MvPolynomial (Fin d) R) := by
  induction d with
  | zero =>
    rw [← irreducible_map_algEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0))]
    simpa using hp
  | succ d ih =>
    rw [← irreducible_map_algEquiv (MvPolynomial.finSuccEquiv R d)]
    simpa [MvPolynomial.finSuccEquiv_apply] using irreducible_C_of_isDomain ih

/-- Over an integral domain $R$, `MvPolynomial.C p` remains irreducible in $R[X_\sigma]$ for any
finite index set $\sigma$. -/
theorem irreducible_mvPolynomial_C_of_finite {σ R : Type*} [Finite σ]
    [CommRing R] [IsDomain R] {p : R} (hp : Irreducible p) :
    Irreducible (MvPolynomial.C p : MvPolynomial σ R) := by
  have hfin : Fintype σ := Fintype.ofFinite σ
  rw [← irreducible_map_algEquiv (MvPolynomial.renameEquiv R (Fintype.equivFin σ))]
  simpa using irreducible_mvPolynomial_C_fin (Fintype.card σ) hp

/-- Over an integral domain $k$, injective variable renaming preserves irreducibility between
finitely-indexed multivariate polynomial rings. -/
theorem irreducible_rename_of_injective {α β k : Type*} [Finite α] [Finite β]
    [CommRing k] [IsDomain k] {ι : α → β} (hι : Function.Injective ι)
    {P : MvPolynomial α k} (hP : Irreducible P) :
    Irreducible (MvPolynomial.rename ι P) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  let erange : α ≃ {b : β // b ∈ Set.range ι} := Equiv.ofInjective ι hι
  let esum : β ≃ {b : β // b ∉ Set.range ι} ⊕ α :=
    (Equiv.sumCompl (fun b ↦ b ∈ Set.range ι)).symm.trans
      (Equiv.sumComm _ _) |>.trans (Equiv.sumCongr (Equiv.refl _) erange.symm)
  let Φ : MvPolynomial β k ≃+* MvPolynomial {b : β // b ∉ Set.range ι} (MvPolynomial α k) :=
    (MvPolynomial.renameEquiv k esum).toRingEquiv.trans (MvPolynomial.sumRingEquiv k _ α)
  have hΦ : Φ (MvPolynomial.rename ι P) = MvPolynomial.C P := by
    have hext : Φ.toRingHom.comp (MvPolynomial.rename ι).toRingHom = MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [Φ]
      · intro a
        have hmem : ι a ∈ Set.range ι := ⟨a, rfl⟩
        have hes : esum (ι a) = Sum.inr a := by
          simp [esum, erange, hmem]
        simp [Φ, hes]
    exact DFunLike.congr_fun hext P
  rw [← irreducible_map_ringEquiv Φ, hΦ]
  exact irreducible_mvPolynomial_C_of_finite hP

/-- **Elementary Degree-$1$ Irreducibility Criterion over an Integral Domain**:
if $c_1 \in B$ is irreducible in an integral domain $B$ and $c_1 \nmid c_0$, then the linear
polynomial $c_1 X + c_0 \in B[X]$ is irreducible. -/
theorem irreducible_C_mul_X_add_C_of_isDomain {B : Type*} [CommRing B] [IsDomain B]
    {c₁ c₀ : B} (hc₁ : Irreducible c₁) (hndvd : ¬ c₁ ∣ c₀) :
    Irreducible (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) := by
  set F : Polynomial B := Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hdegF : F.degree = 1 := by
    dsimp only [F]
    rw [Polynomial.degree_add_eq_left_of_degree_lt
      (Polynomial.degree_C_lt_degree_C_mul_X hc₁.ne_zero),
      Polynomial.degree_C_mul_X hc₁.ne_zero]
  have hnatF : F.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdegF
  have hF0 : F ≠ 0 := by
    intro hz
    rw [hz, Polynomial.degree_zero] at hdegF
    exact absurd hdegF (by decide)
  refine ⟨fun hu ↦ ?_, fun f g hfg ↦ ?_⟩
  · have hdeg0 := Polynomial.degree_eq_zero_of_isUnit hu
    rw [hdegF] at hdeg0
    exact absurd hdeg0 (by decide)
  · have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hF0)
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hF0)
    have hsum : f.natDegree + g.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hnatF]
    have hcoeff1 : F.coeff 1 = c₁ := by
      simp [F]
    have hcoeff0 : F.coeff 0 = c₀ := by
      simp [F]
    rcases Nat.eq_zero_or_pos f.natDegree with hfd0 | hfd_pos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hfd0] at hfg ⊢
      have hc1_eq : c₁ = f.coeff 0 * g.coeff 1 := by
        rw [← hcoeff1, hfg, Polynomial.coeff_C_mul]
      have hc0_eq : c₀ = f.coeff 0 * g.coeff 0 := by
        rw [← hcoeff0, hfg, Polynomial.coeff_C_mul]
      rcases hc₁.isUnit_or_isUnit hc1_eq with huf | hug
      · exact Or.inl (huf.map Polynomial.C)
      · obtain ⟨u, hu⟩ := hug
        refine False.elim (hndvd ⟨u.inv * g.coeff 0, ?_⟩)
        calc c₀ = f.coeff 0 * g.coeff 0 := hc0_eq
          _ = (f.coeff 0 * u.val) * u.inv * g.coeff 0 := by
                rw [mul_assoc (f.coeff 0), u.val_inv, mul_one]
          _ = c₁ * (u.inv * g.coeff 0) := by
                rw [hu, ← hc1_eq, mul_assoc]
    · have hgd0 : g.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0] at hfg ⊢
      rw [mul_comm] at hfg
      have hc1_eq : c₁ = g.coeff 0 * f.coeff 1 := by
        rw [← hcoeff1, hfg, Polynomial.coeff_C_mul]
      have hc0_eq : c₀ = g.coeff 0 * f.coeff 0 := by
        rw [← hcoeff0, hfg, Polynomial.coeff_C_mul]
      rcases hc₁.isUnit_or_isUnit hc1_eq with hug | huf
      · exact Or.inr (hug.map Polynomial.C)
      · obtain ⟨u, hu⟩ := huf
        refine False.elim (hndvd ⟨u.inv * f.coeff 0, ?_⟩)
        calc c₀ = g.coeff 0 * f.coeff 0 := hc0_eq
          _ = (g.coeff 0 * u.val) * u.inv * f.coeff 0 := by
                rw [mul_assoc (g.coeff 0), u.val_inv, mul_one]
          _ = c₁ * (u.inv * f.coeff 0) := by
                rw [hu, ← hc1_eq, mul_assoc]

private theorem irreducible_polynomial_X_of_isDomain {k : Type*} [CommRing k] [IsDomain k] :
    Irreducible (Polynomial.X : Polynomial k) := by
  have hdeg : (Polynomial.X : Polynomial k).degree = 1 := Polynomial.degree_X
  have hnat : (Polynomial.X : Polynomial k).natDegree = 1 := Polynomial.natDegree_X
  refine ⟨fun hu ↦ ?_, fun f g hfg ↦ ?_⟩
  · have h0 := Polynomial.degree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    exact absurd h0 (by decide)
  · have hX0 : (Polynomial.X : Polynomial k) ≠ 0 := Polynomial.X_ne_zero
    have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hX0)
    have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hX0)
    have hsum : f.natDegree + g.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hnat]
    rcases Nat.eq_zero_or_pos f.natDegree with hfd0 | hfd_pos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hfd0] at hfg ⊢
      have h1 : (1 : k) = f.coeff 0 * g.coeff 1 := by
        simpa [Polynomial.coeff_C_mul] using congrArg (fun p : Polynomial _ ↦ p.coeff 1) hfg
      have hu : IsUnit (f.coeff 0) := IsUnit.of_mul_eq_one (g.coeff 1) h1.symm
      exact Or.inl (hu.map Polynomial.C)
    · have hgd0 : g.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hgd0] at hfg ⊢
      rw [mul_comm] at hfg
      have h1 : (1 : k) = g.coeff 0 * f.coeff 1 := by
        simpa [Polynomial.coeff_C_mul] using congrArg (fun p : Polynomial _ ↦ p.coeff 1) hfg
      have hu : IsUnit (g.coeff 0) := IsUnit.of_mul_eq_one (f.coeff 1) h1.symm
      exact Or.inr (hu.map Polynomial.C)

/-- Anti-diagonal $2 \times 2$ swap block extended by $I_m$, used to separate the $(0, 0)$-cofactor
from the Laplace remainder in rank $m + 2$. -/
private def antiSwapBlockMatrix (m : ℕ) (k : Type*) [CommRing k] :
    Matrix (Fin (m + 2)) (Fin (m + 2)) k :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
    else if 2 ≤ i.val ∧ i = j then 1
    else 0

private theorem antiSwapBlockMatrix_zero_zero (m : ℕ) (k : Type*) [CommRing k] :
    antiSwapBlockMatrix m k 0 0 = 0 := by
  simp [antiSwapBlockMatrix]

private theorem antiSwapBlockMatrix_cofactor_zero_zero_det (m : ℕ) (k : Type*) [CommRing k] :
    ((antiSwapBlockMatrix m k).submatrix Fin.succ Fin.succ).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (m + 1)) fun j ↦ ?_
  simp [antiSwapBlockMatrix, Matrix.submatrix_apply]

private theorem antiSwapBlockMatrix_det (m : ℕ) (k : Type*) [CommRing k] :
    (antiSwapBlockMatrix m k).det = -1 := by
  rw [Matrix.det_succ_row_zero]
  have hsingle : ∀ j : Fin (m + 2), j ≠ 1 →
      (-1 : k) ^ (j : ℕ) * antiSwapBlockMatrix m k 0 j *
        ((antiSwapBlockMatrix m k).submatrix Fin.succ j.succAbove).det = 0 := by
    intro j hj
    have hval : j.val ≠ 1 := fun hv ↦ hj (Fin.ext hv)
    have hz : antiSwapBlockMatrix m k 0 j = 0 := by
      simp [antiSwapBlockMatrix, hval]
    rw [hz, mul_zero, zero_mul]
  rw [Finset.sum_eq_single (1 : Fin (m + 2)) (fun j _ hj ↦ hsingle j hj)
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
  have h01 : antiSwapBlockMatrix m k 0 1 = 1 := by
    simp [antiSwapBlockMatrix]
  have hsub : (antiSwapBlockMatrix m k).submatrix Fin.succ (1 : Fin (m + 2)).succAbove = 1 := by
    ext a b
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp [antiSwapBlockMatrix]
      · simp [antiSwapBlockMatrix, Matrix.one_apply_ne (Fin.succ_ne_zero b').symm]
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · have hne : a'.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
        simp [antiSwapBlockMatrix, hne, Matrix.one_apply_ne (Fin.succ_ne_zero a')]
      · have hb : (1 : Fin (m + 2)).succAbove b'.succ = b'.succ.succ := by
          ext
          simp [Fin.succAbove, Fin.lt_def]
        rw [Matrix.submatrix_apply, hb]
        by_cases hab : a' = b'
        · subst hab
          simp [antiSwapBlockMatrix]
        · have hab2 : a'.succ.succ ≠ b'.succ.succ := by
            intro heq
            exact hab (Fin.succ_injective _ (Fin.succ_injective _ heq))
          have hab1 : a'.succ ≠ b'.succ := fun heq ↦ hab (Fin.succ_injective _ heq)
          simp [antiSwapBlockMatrix, hab2, Matrix.one_apply_ne hab1]
  have hval1 : ((1 : Fin (m + 2)) : ℕ) = 1 := rfl
  rw [hval1, pow_one, h01, hsub, Matrix.det_one, mul_one, mul_one]

private theorem cofactor_not_dvd_remainder_zero_zero (m : ℕ) (k : Type*)
    [CommRing k] [Nontrivial k] :
    ¬ universalCofactorEmbed k (0 : Fin (m + 2)) (0 : Fin (m + 2)) (0 : Fin (m + 2)) ∣
        universalLaplaceRemainder k (0 : Fin (m + 2)) (0 : Fin (m + 2)) := by
  set M := antiSwapBlockMatrix m k
  let π : MvPolynomial {ij : Fin (m + 2) × Fin (m + 2) // ij ≠ (0, 0)} k →+* k :=
    (MvPolynomial.aeval fun x : {ij : Fin (m + 2) × Fin (m + 2) // ij ≠ (0, 0)} ↦
      M x.1.1 x.1.2).toRingHom
  have hcomp :
      (Polynomial.evalRingHom 0).comp
          ((Polynomial.mapRingHom π).comp (varSplitPolyEquiv k (0, 0)).toRingHom) =
        evalMatrixHom (k := k) M := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [π]
    · rintro ⟨i, j⟩
      by_cases hij : (i, j) = (0, 0)
      · rw [hij]
        simp [M, antiSwapBlockMatrix_zero_zero]
      · simp [hij, π]
  have hrem_eval : π (universalLaplaceRemainder k 0 0) = -1 := by
    have hdetM : evalMatrixHom (k := k) M (universalHasseDet (m + 2) k) = -1 := by
      rw [evalMatrixHom_universalHasseDet, antiSwapBlockMatrix_det]
    rw [← hcomp] at hdetM
    simpa [RingHom.comp_apply, varSplitPolyEquiv_universalHasseDet] using hdetM
  have hcof_eval : π (universalCofactorEmbed k 0 0 0) = 0 := by
    have hπ_cof : π (universalCofactorEmbed k 0 0 0) =
        evalMatrixHom (k := k) (M.submatrix Fin.succ Fin.succ) (universalHasseDet (m + 1) k) := by
      rw [universalCofactorEmbed]
      change (π.comp (MvPolynomial.rename (minorVarEmbed 0 0 0)).toRingHom)
        (universalHasseDet (m + 1) k) = _
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [π]
      · rintro ⟨a, b⟩
        simp [π, minorVarEmbed]
    rw [hπ_cof, evalMatrixHom_universalHasseDet, antiSwapBlockMatrix_cofactor_zero_zero_det]
  rintro ⟨q, hq⟩
  have hneg1 : (-1 : k) = 0 := by
    calc (-1 : k) = π (universalLaplaceRemainder k 0 0) := hrem_eval.symm
      _ = π (universalCofactorEmbed k 0 0 0 * q) := by rw [hq]
      _ = π (universalCofactorEmbed k 0 0 0) * π q := map_mul π _ _
      _ = 0 := by rw [hcof_eval, zero_mul]
  exact neg_ne_zero.mpr one_ne_zero hneg1

/-- **Irreducibility of the Universal Hasse--Witt Determinant over an Integral Domain**:
for every $r \ge 1$ and every commutative integral domain $k$,
`universalHasseDet r k` is irreducible in $k[X_{i,j}]$. -/
theorem irreducible_universalHasseDet_of_isDomain {r : ℕ} (hr : 1 ≤ r) (k : Type*)
    [CommRing k] [IsDomain k] :
    Irreducible (universalHasseDet r k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction d with
  | zero =>
    rw [universalHasseDet_one]
    let _ : Unique (Fin 1 × Fin 1) :=
      ⟨⟨(0, 0)⟩, fun ij ↦ Prod.ext (Subsingleton.elim ij.1 0) (Subsingleton.elim ij.2 0)⟩
    rw [← irreducible_map_algEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1 × Fin 1))]
    have hX : MvPolynomial.uniqueAlgEquiv k (Fin 1 × Fin 1)
        (MvPolynomial.X ((0 : Fin 1), (0 : Fin 1))) = Polynomial.X := by
      simp
    rw [hX]
    exact irreducible_polynomial_X_of_isDomain
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hih : Irreducible (universalHasseDet (m + 1) k) := ih hm1
    rw [← irreducible_map_algEquiv
      (varSplitPolyEquiv k ((0 : Fin (m + 2)), (0 : Fin (m + 2))))]
    rw [varSplitPolyEquiv_universalHasseDet (r := m + 1)]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
    have hc1 : Irreducible (universalCofactorEmbed k (0 : Fin (m + 2)) 0 0) :=
      irreducible_rename_of_injective (minorVarEmbed_injective 0 0 0) hih
    exact irreducible_C_mul_X_add_C_of_isDomain hc1 (cofactor_not_dvd_remainder_zero_zero m k)

/-- **Irreducibility of the Universal Hasse--Witt Determinant over a Field**:
for every $r \ge 1$ and every field $k$, `universalHasseDet r k` is irreducible in $k[X_{i,j}]$. -/
theorem irreducible_universalHasseDet {r : ℕ} (hr : 1 ≤ r) (k : Type*) [Field k] :
    Irreducible (universalHasseDet r k) :=
  irreducible_universalHasseDet_of_isDomain hr k

/-- Over any commutative integral domain $k$ and every $r \in \mathbb{N}$ (including $r = 0$),
`universalHasseDet r k` is squarefree. -/
theorem squarefree_universalHasseDet_of_isDomain (r : ℕ) (k : Type*)
    [CommRing k] [IsDomain k] :
    Squarefree (universalHasseDet r k) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [universalHasseDet_zero]
    exact squarefree_one
  · exact (irreducible_universalHasseDet_of_isDomain hr k).squarefree

/-- Over any field $k$ and every $r \in \mathbb{N}$, `universalHasseDet r k` is squarefree. -/
theorem squarefree_universalHasseDet (r : ℕ) (k : Type*) [Field k] :
    Squarefree (universalHasseDet r k) :=
  squarefree_universalHasseDet_of_isDomain r k

/-- Over any commutative UFD $k$ and $r \ge 1$, `universalHasseDet r k` is a prime element of the
UFD $k[X_{i,j}]$. -/
theorem prime_universalHasseDet_of_ufd {r : ℕ} (hr : 1 ≤ r) (k : Type*)
    [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k] :
    Prime (universalHasseDet r k) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_universalHasseDet_of_isDomain hr k)

/-- Over any field $k$ and $r \ge 1$, `universalHasseDet r k` is a prime element of the UFD
$k[X_{i,j}]$. -/
theorem prime_universalHasseDet {r : ℕ} (hr : 1 ≤ r) (k : Type*) [Field k] :
    Prime (universalHasseDet r k) :=
  prime_universalHasseDet_of_ufd hr k

/-- Over any commutative UFD $k$ and $r \ge 1$, the principal ideal generated by
`universalHasseDet r k` is a prime ideal of $k[X_{i,j}]$. -/
theorem isPrime_span_universalHasseDet_of_ufd {r : ℕ} (hr : 1 ≤ r) (k : Type*)
    [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k] :
    (Ideal.span {universalHasseDet r k}).IsPrime :=
  (Ideal.span_singleton_prime (universalHasseDet_ne_zero r k)).mpr
    (prime_universalHasseDet_of_ufd hr k)

/-- Over any field $k$ and $r \ge 1$, the principal ideal generated by `universalHasseDet r k` is a
prime ideal of $k[X_{i,j}]$. -/
theorem isPrime_span_universalHasseDet {r : ℕ} (hr : 1 ≤ r) (k : Type*) [Field k] :
    (Ideal.span {universalHasseDet r k}).IsPrime :=
  isPrime_span_universalHasseDet_of_ufd hr k

/-- Over any commutative UFD $k$ and every $r \in \mathbb{N}$, the principal ideal generated by
`universalHasseDet r k` is a radical ideal. -/
theorem isRadical_span_universalHasseDet_of_ufd (r : ℕ) (k : Type*)
    [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k] :
    (Ideal.span {universalHasseDet r k}).IsRadical := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [universalHasseDet_zero, Ideal.span_singleton_one]
    exact fun _ _ ↦ Submodule.mem_top
  · exact (isPrime_span_universalHasseDet_of_ufd hr k).isRadical

/-- Over any field $k$ and every $r \in \mathbb{N}$, the principal ideal generated by
`universalHasseDet r k` is a radical ideal. -/
theorem isRadical_span_universalHasseDet (r : ℕ) (k : Type*) [Field k] :
    (Ideal.span {universalHasseDet r k}).IsRadical :=
  isRadical_span_universalHasseDet_of_ufd r k

/-- Over any commutative UFD $k$ and every $r \in \mathbb{N}$, the quotient coordinate ring
$k[X_{i,j}] / (\det(X_{i,j}))$ is reduced (`IsReduced`). -/
theorem isReduced_quotient_universalHasseDet_of_ufd (r : ℕ) (k : Type*)
    [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k] :
    IsReduced (MvPolynomial (Fin r × Fin r) k ⧸ Ideal.span {universalHasseDet r k}) := by
  refine ⟨fun q ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (isRadical_span_universalHasseDet_of_ufd r k ⟨n, hn⟩)

/-- **Scheme-Theoretic Reducedness of the Universal Non-Ordinary Hasse Divisor**:
over any field $k$ and every $r \in \mathbb{N}$, the quotient coordinate ring
$k[X_{i,j}] / (\det(X_{i,j}))$ is reduced (`IsReduced`). -/
theorem isReduced_quotient_universalHasseDet (r : ℕ) (k : Type*) [Field k] :
    IsReduced (MvPolynomial (Fin r × Fin r) k ⧸ Ideal.span {universalHasseDet r k}) :=
  isReduced_quotient_universalHasseDet_of_ufd r k

/-- For $r \ge 1$ over a commutative UFD $k$, the coordinate ring $k[X_{i,j}] / (\det(X_{i,j}))$ of
the universal non-ordinary Hasse divisor is an integral domain. -/
theorem isDomain_quotient_universalHasseDet_of_ufd {r : ℕ} (hr : 1 ≤ r) (k : Type*)
    [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k] :
    IsDomain (MvPolynomial (Fin r × Fin r) k ⧸ Ideal.span {universalHasseDet r k}) := by
  have hprime : (Ideal.span {universalHasseDet r k}).IsPrime :=
    isPrime_span_universalHasseDet_of_ufd hr k
  exact Ideal.Quotient.isDomain (Ideal.span {universalHasseDet r k})

/-- For $r \ge 1$ over a field $k$, the coordinate ring $k[X_{i,j}] / (\det(X_{i,j}))$ of the
universal non-ordinary Hasse divisor is an integral domain. -/
theorem isDomain_quotient_universalHasseDet {r : ℕ} (hr : 1 ≤ r) (k : Type*) [Field k] :
    IsDomain (MvPolynomial (Fin r × Fin r) k ⧸ Ideal.span {universalHasseDet r k}) :=
  isDomain_quotient_universalHasseDet_of_ufd hr k

end IrreducibilityAndReducedness

/-! ### Part 4: Affine Ordinary Open Locus `Localization.Away A.det` -/

section OrdinaryLocalization

/-- Coordinate ring $\mathrm{Localization.Away}(\det A)$ of the affine ordinary open locus where
the Hasse--Witt / Verschiebung matrix $A \in M_r(R)$ becomes invertible. -/
abbrev OrdinaryLocusRing {r : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin r) (Fin r) R) :
    Type _ :=
  Localization.Away A.det

/-- In the ordinary localization `Localization.Away A.det`, the image of `A.det` is a unit. -/
theorem isUnit_algebraMap_det_ordinaryLocus {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) :
    IsUnit (algebraMap R (Localization.Away A.det) A.det) :=
  IsLocalization.Away.algebraMap_isUnit A.det

/-- Base-changing $A \in M_r(R)$ to `Localization.Away A.det` yields an invertible matrix in
$M_r(\mathrm{Localization.Away}(\det A))$. -/
theorem isUnit_map_ordinaryLocus {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) :
    IsUnit (A.map (algebraMap R (Localization.Away A.det))) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (A.map (algebraMap R (Localization.Away A.det))).det =
      algebraMap R (Localization.Away A.det) A.det :=
    (RingHom.map_det (algebraMap R (Localization.Away A.det)) A).symm
  rw [hdet]
  exact isUnit_algebraMap_det_ordinaryLocus A

/-- Canonical tautological $\mathrm{GL}_r$ lift of $A$ over its affine ordinary open locus
`Localization.Away A.det`. -/
noncomputable def ordinaryUniversalGL {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) :
    Matrix.GeneralLinearGroup (Fin r) (Localization.Away A.det) :=
  Matrix.nonsingInvUnit (A.map (algebraMap R (Localization.Away A.det)))
    (by
      have hdet : (A.map (algebraMap R (Localization.Away A.det))).det =
          algebraMap R (Localization.Away A.det) A.det :=
        (RingHom.map_det (algebraMap R (Localization.Away A.det)) A).symm
      rw [hdet]
      exact isUnit_algebraMap_det_ordinaryLocus A)

@[scoped simp] theorem ordinaryUniversalGL_val {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) :
    (ordinaryUniversalGL A).val = A.map (algebraMap R (Localization.Away A.det)) := rfl

/-- Universal ring homomorphism out of `Localization.Away A.det` induced by $\varphi : R \to+* P$
inverting $\det A$. -/
noncomputable def ordinaryLiftHom {r : ℕ} {R P : Type*} [CommRing R] [CommRing P]
    (A : Matrix (Fin r) (Fin r) R) {φ : R →+* P} (hφ : IsUnit (φ A.det)) :
    Localization.Away A.det →+* P :=
  IsLocalization.Away.lift A.det hφ

@[scoped simp] theorem ordinaryLiftHom_algebraMap {r : ℕ} {R P : Type*} [CommRing R] [CommRing P]
    (A : Matrix (Fin r) (Fin r) R) {φ : R →+* P} (hφ : IsUnit (φ A.det)) (x : R) :
    ordinaryLiftHom A hφ (algebraMap R (Localization.Away A.det) x) = φ x :=
  IsLocalization.Away.lift_eq A.det hφ x

/-- **Universal Property of the Affine Ordinary Open Locus**:
a ring homomorphism $\varphi : R \to+* P$ factors through `Localization.Away A.det` if and only if
$\varphi(\det A) \in P^\times$ (equivalently, $A$ becomes invertible in $\mathrm{GL}_r(P)$), and
the factorization is unique. -/
theorem exists_ordinaryLift_iff_isUnit_det {r : ℕ} {R P : Type*} [CommRing R] [CommRing P]
    (A : Matrix (Fin r) (Fin r) R) (φ : R →+* P) :
    (∃ ψ : Localization.Away A.det →+* P,
      ψ.comp (algebraMap R (Localization.Away A.det)) = φ) ↔ IsUnit (φ A.det) := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact (isUnit_algebraMap_det_ordinaryLocus A).map ψ
  · intro hφ
    exact ⟨ordinaryLiftHom A hφ, IsLocalization.Away.lift_comp A.det hφ⟩

theorem ordinaryLift_unique {r : ℕ} {R P : Type*} [CommRing R] [CommRing P]
    (A : Matrix (Fin r) (Fin r) R) {ψ₁ ψ₂ : Localization.Away A.det →+* P}
    (h : ψ₁.comp (algebraMap R (Localization.Away A.det)) =
      ψ₂.comp (algebraMap R (Localization.Away A.det))) :
    ψ₁ = ψ₂ :=
  IsLocalization.ringHom_ext (Submonoid.powers A.det) h

/-- Characterization of elements of $R$ inverted in any localization away from $\det A$. -/
theorem isUnit_algebraMap_ordinary_iff {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (A : Matrix (Fin r) (Fin r) R) [IsLocalization.Away A.det S] (y : R) :
    IsUnit (algebraMap R S y) ↔ ∃ n : ℕ, y ∣ A.det ^ n :=
  IsLocalization.Away.algebraMap_isUnit_iff A.det

/-- **Nilradical Degeneracy Criterion for the Affine Ordinary Open Locus**:
`Localization.Away A.det` is a subsingleton (empty affine scheme) if and only if
`A.det ∈ nilradical R`. -/
theorem subsingleton_localizationAway_det_iff {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) :
    Subsingleton (Localization.Away A.det) ↔ A.det ∈ nilradical R := by
  rw [mem_nilradical]
  constructor
  · intro hsub
    have heq : algebraMap R (Localization.Away A.det) 1 =
        algebraMap R (Localization.Away A.det) 0 := Subsingleton.elim _ _
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq A.det heq
    rw [mul_one, mul_zero] at hn
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    have hu : IsUnit (algebraMap R (Localization.Away A.det) A.det ^ n) :=
      IsLocalization.Away.algebraMap_pow_isUnit A.det n
    rw [← map_pow, hn, map_zero] at hu
    exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)

/-- Complementary non-emptiness criterion: `Nontrivial (Localization.Away A.det)` holds iff
`A.det ∉ nilradical R`. -/
theorem nontrivial_localizationAway_det_iff {r : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin r) (Fin r) R) :
    Nontrivial (Localization.Away A.det) ↔ A.det ∉ nilradical R := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_localizationAway_det_iff]

/-- Over a field $k$, the universal ordinary coordinate ring
`Localization.Away (universalHasseDet r k)` is a nontrivial integral domain for every $r \in
\mathbb{N}$. -/
theorem isDomain_localizationAway_universalHasseDet (r : ℕ) (k : Type*) [Field k] :
    IsDomain (Localization.Away (universalHasseDet r k)) :=
  IsLocalization.Away.isDomain (Localization.Away (universalHasseDet r k))
    (universalHasseDet_ne_zero r k)

end OrdinaryLocalization

/-! ### Part 5: Concrete $\mathbb{Z}/p\mathbb{Z}$ Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

local instance instFactPrimeTwoOrd : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance instFactPrimeThreeOrd : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFiveOrd : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete $1 \times 1$ ordinary specialization witness over $\mathbb{Z}/3\mathbb{Z}$:
$A = (2) \in M_1(\mathbb{Z}/3\mathbb{Z})$ gives unit determinant $2 \ne 0$ and nontrivial ordinary
localization. -/
def zmod3RankOneOrdMatrix : Matrix (Fin 1) (Fin 1) (ZMod 3) :=
  Matrix.of ![![2]]

theorem zmod3RankOneOrdMatrix_det : zmod3RankOneOrdMatrix.det = 2 := by
  rw [zmod3RankOneOrdMatrix, Matrix.det_fin_one]
  decide

theorem zmod3RankOneOrdMatrix_properties :
    evalMatrixHom (k := ZMod 3) zmod3RankOneOrdMatrix (universalHasseDet 1 (ZMod 3)) = 2 ∧
      Nontrivial (Localization.Away zmod3RankOneOrdMatrix.det) ∧
      IsDomain (MvPolynomial (Fin 1 × Fin 1) (ZMod 3) ⧸
        Ideal.span {universalHasseDet 1 (ZMod 3)}) := by
  refine ⟨?_, ?_, isDomain_quotient_universalHasseDet_of_ufd (by decide) (ZMod 3)⟩
  · rw [evalMatrixHom_universalHasseDet, zmod3RankOneOrdMatrix_det]
  · rw [nontrivial_localizationAway_det_iff, mem_nilradical]
    rintro ⟨n, hn⟩
    rw [zmod3RankOneOrdMatrix_det] at hn
    have hu : IsUnit ((2 : ZMod 3) ^ n) := IsUnit.pow n ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
    rw [hn] at hu
    exact not_isUnit_zero hu

/-- Concrete $2 \times 2$ ordinary specialization witness over $\mathbb{Z}/5\mathbb{Z}$:
$A = \begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix}$ has determinant $6 - 1 = 5 = 0$, so its ordinary
localization collapses to a subsingleton, whereas $B = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$
has determinant $3 \in (\mathbb{Z}/5\mathbb{Z})^\times$ and nontrivial ordinary localization. -/
def zmod5SingularWitness : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of ![![2, 1], ![1, 3]]

/-- Companion $2 \times 2$ ordinary matrix over $\mathbb{Z}/5\mathbb{Z}$ of determinant $3$. -/
def zmod5OrdinaryWitness : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of ![![2, 1], ![1, 2]]

theorem zmod5SingularWitness_det : zmod5SingularWitness.det = 0 := by
  rw [zmod5SingularWitness, Matrix.det_fin_two]
  decide

theorem zmod5OrdinaryWitness_det : zmod5OrdinaryWitness.det = 3 := by
  rw [zmod5OrdinaryWitness, Matrix.det_fin_two]
  decide

theorem zmod5RankTwo_ordinary_vs_singular :
    evalMatrixHom (k := ZMod 5) zmod5SingularWitness (universalHasseDet 2 (ZMod 5)) = 0 ∧
      Subsingleton (Localization.Away zmod5SingularWitness.det) ∧
      evalMatrixHom (k := ZMod 5) zmod5OrdinaryWitness (universalHasseDet 2 (ZMod 5)) = 3 ∧
      Nontrivial (Localization.Away zmod5OrdinaryWitness.det) ∧
      IsReduced (MvPolynomial (Fin 2 × Fin 2) (ZMod 5) ⧸
        Ideal.span {universalHasseDet 2 (ZMod 5)}) := by
  refine ⟨?_, ?_, ?_, ?_, isReduced_quotient_universalHasseDet_of_ufd 2 (ZMod 5)⟩
  · rw [evalMatrixHom_universalHasseDet, zmod5SingularWitness_det]
  · rw [subsingleton_localizationAway_det_iff, mem_nilradical]
    refine ⟨1, ?_⟩
    rw [zmod5SingularWitness_det, pow_one]
  · rw [evalMatrixHom_universalHasseDet, zmod5OrdinaryWitness_det]
  · rw [nontrivial_localizationAway_det_iff, mem_nilradical]
    rintro ⟨n, hn⟩
    rw [zmod5OrdinaryWitness_det] at hn
    have hu : IsUnit ((3 : ZMod 5) ^ n) := IsUnit.pow n ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
    rw [hn] at hu
    exact not_isUnit_zero hu

/-- **Sharpness Theorem 1 (Necessity of $r \ge 1$ for Irreducibility and Primality)**:
at $r = 0$, `universalHasseDet 0 k = 1` is a unit, hence neither irreducible nor generating a prime
ideal, and its quotient ring is a subsingleton. -/
theorem not_irreducible_universalHasseDet_zero (k : Type*) [Field k] :
    ¬ Irreducible (universalHasseDet 0 k) ∧
      ¬ (Ideal.span {universalHasseDet 0 k}).IsPrime ∧
      Subsingleton (MvPolynomial (Fin 0 × Fin 0) k ⧸ Ideal.span {universalHasseDet 0 k}) := by
  rw [universalHasseDet_zero]
  refine ⟨not_irreducible_one, ?_, ?_⟩
  · rw [Ideal.span_singleton_one]
    exact fun hp ↦ hp.ne_top rfl
  · rw [Ideal.span_singleton_one]
    exact Ideal.Quotient.subsingleton_iff.mpr rfl

/-- **Sharpness Theorem 2 (Necessity of `[IsDomain k]` for Irreducibility of `universalHasseDet`)**:
over the reduced product ring $k = (\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ (which
has zero-divisors $(1, 0) \cdot (0, 1) = (0, 0)$), `universalHasseDet 1 k = X_{(0, 0)}` factors as
the product of two non-units
$((1, 0) X_{(0, 0)} + (0, 1)) \cdot ((0, 1) X_{(0, 0)} + (1, 0))$, so `¬ Irreducible`. -/
theorem not_irreducible_universalHasseDet_prod_zmod2 :
    IsReduced (ZMod 2 × ZMod 2) ∧
      ¬ Irreducible (universalHasseDet 1 (ZMod 2 × ZMod 2)) := by
  refine ⟨⟨fun xy ⟨n, hn⟩ ↦ ?_⟩, ?_⟩
  · have h1 : xy.1 ^ n = 0 := congrArg Prod.fst hn
    have h2 : xy.2 ^ n = 0 := congrArg Prod.snd hn
    exact Prod.ext (eq_zero_of_pow_eq_zero h1) (eq_zero_of_pow_eq_zero h2)
  intro hirr
  rw [universalHasseDet_one] at hirr
  set t : Fin 1 × Fin 1 := (0, 0)
  let f₁ : MvPolynomial (Fin 1 × Fin 1) (ZMod 2 × ZMod 2) :=
    MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2)) * MvPolynomial.X t +
      MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2))
  let f₂ : MvPolynomial (Fin 1 × Fin 1) (ZMod 2 × ZMod 2) :=
    MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2)) * MvPolynomial.X t +
      MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2))
  have hprod : MvPolynomial.X t = f₁ * f₂ := by
    have hc00 : MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2)) *
        MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2)) =
        (0 : MvPolynomial (Fin 1 × Fin 1) (ZMod 2 × ZMod 2)) := by
      rw [← map_mul]
      have hz : ((1 : ZMod 2), (0 : ZMod 2)) * ((0 : ZMod 2), (1 : ZMod 2)) = 0 := by decide
      rw [hz, map_zero]
    have hc1 : MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2)) *
        MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2)) +
        MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2)) *
          MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2)) =
        (1 : MvPolynomial (Fin 1 × Fin 1) (ZMod 2 × ZMod 2)) := by
      rw [← map_mul, ← map_mul, ← map_add]
      have h1 : ((1 : ZMod 2), (0 : ZMod 2)) * ((1 : ZMod 2), (0 : ZMod 2)) +
          ((0 : ZMod 2), (1 : ZMod 2)) * ((0 : ZMod 2), (1 : ZMod 2)) = 1 := by decide
      rw [h1, map_one]
    calc MvPolynomial.X t
        = 0 * (MvPolynomial.X t * MvPolynomial.X t) + 1 * MvPolynomial.X t + 0 := by ring
      _ = (MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2)) *
              MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2))) *
            (MvPolynomial.X t * MvPolynomial.X t) +
          (MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2)) *
              MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2)) +
            MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2)) *
              MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2))) * MvPolynomial.X t +
          (MvPolynomial.C ((1 : ZMod 2), (0 : ZMod 2)) *
              MvPolynomial.C ((0 : ZMod 2), (1 : ZMod 2))) := by
            rw [hc00, hc1]
      _ = f₁ * f₂ := by
            dsimp only [f₁, f₂]
            ring
  let ε₀ : MvPolynomial (Fin 1 × Fin 1) (ZMod 2 × ZMod 2) →+* ZMod 2 × ZMod 2 :=
    evalMatrixHom (k := ZMod 2 × ZMod 2) (0 : Matrix (Fin 1) (Fin 1) (ZMod 2 × ZMod 2))
  rcases hirr.isUnit_or_isUnit hprod with hu₁ | hu₂
  · have he₁ : IsUnit (ε₀ f₁) := hu₁.map ε₀
    have hv₁ : ε₀ f₁ = ((0 : ZMod 2), (1 : ZMod 2)) := by
      simp [ε₀, f₁, t]
    rw [hv₁] at he₁
    obtain ⟨u, hu⟩ := he₁
    have hfst : u.val.1 * u.inv.1 = 1 := congrArg Prod.fst u.val_inv
    have h0 : u.val.1 = 0 := congrArg Prod.fst hu
    rw [h0, zero_mul] at hfst
    exact zero_ne_one hfst
  · have he₂ : IsUnit (ε₀ f₂) := hu₂.map ε₀
    have hv₂ : ε₀ f₂ = ((1 : ZMod 2), (0 : ZMod 2)) := by
      simp [ε₀, f₂, t]
    rw [hv₂] at he₂
    obtain ⟨u, hu⟩ := he₂
    have hsnd : u.val.2 * u.inv.2 = 1 := congrArg Prod.snd u.val_inv
    have h0 : u.val.2 = 0 := congrArg Prod.snd hu
    rw [h0, zero_mul] at hsnd
    exact zero_ne_one hsnd

end WitnessesAndSharpness

end NumberTheory.UnitaryShimura.VerschiebungRankLocus
