module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Algebra.CyclicQuotient

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Affine Representation Schemes and Universal Matrix Coordinate Algebras

For an associative unital $R$-algebra $A$ over a commutative semiring $R$ and a finite matrix index
type $n$, the functor sending a commutative $R$-algebra $B$ to the set
$\mathrm{Hom}_{R\text{-}\mathrm{Alg}}(A, M_n(B))$ of $n \times n$ matrix representations of $A$ over
$B$ is corepresented by a universal commutative $R$-algebra $\mathcal{O}(\mathrm{Rep}_n(A))$
(`Algebra.RepCoordRing R n A`). Following Cohn, Bergman, Procesi, and Kontsevich–Rosenberg, this
module constructs $\mathcal{O}(\mathrm{Rep}_n(A))$ and establishes its representability adjunction,
covariant functoriality, universal character traces, general linear conjugation automorphisms, and
explicit polynomial presentation for free associative algebras:

1. **Universal Matrix Representation Coordinate Algebra (`Algebra.RepCoordRing`)**:
   Constructed as the semiring quotient `RingQuot (Algebra.RepRel R n A)` of
   $R[X_{(a, i, j)} \mid (a, i, j) \in A \times n \times n]$ by scalar linearity, additivity,
   identity-matrix normalization, and matrix-multiplication relations, equipped with coordinate
   generators `coord R n a i j`, the universal representation
   `universalRep R n A : A →ₐ[R] Matrix n n (RepCoordRing R n A)`, algebra generation
   `adjoin_range_coord_eq_top`, structural induction `induction_on`, and extensionality principles
   `algHom_ext`, `algEquiv_ext`, and `derivation_ext`.
2. **Kontsevich–Rosenberg Representability Adjunction and Functoriality**:
   `homEquiv R n A B : (RepCoordRing R n A →ₐ[R] B) ≃ (A →ₐ[R] Matrix n n B)` sending $\varphi$ to
   $\varphi.\mathrm{mapMatrix} \circ \rho^{\mathrm{univ}}_{A, n}$ with naturality in $B$ and $A$,
   covariant functoriality `mapAlgHom R n f` satisfying `mapAlgHom_id` and `mapAlgHom_comp`, and
   algebra isomorphism functoriality `algEquivOfAlgEquiv R n e`.
3. **Universal Character Traces and $\mathrm{GL}_n(R)$ Conjugation Invariance**:
   The universal trace `universalTrace R n A : A →ₗ[R] RepCoordRing R n A` sending
   $a \mapsto \sum_{i \in n} x_{ii}(a) = \mathrm{tr}(\rho^{\mathrm{univ}}_{A, n}(a))$, its cyclic
   symmetry `universalTrace_mul_comm`, vanishing on `TauCeti.commutatorSubmodule R A`, descent to
   `cyclicTrace R n A : TauCeti.cyclicQuotient R A →ₗ[R] RepCoordRing R n A`, and the conjugation
   action `conjAlgEquiv R g` of $g \in (M_n(R))^\times$ fixing all universal and cyclic traces.
4. **Free Associative Algebra Isomorphism and Nontrivial Witnesses**:
   `freeAlgebraAlgEquiv R n X : RepCoordRing R n (FreeAlgebra R X) ≃ₐ[R] MvPolynomial (X × n × n) R`
   together with concrete $\mathbb{Z}$-witnesses on
   $\mathrm{FreeAlgebra}\,\mathbb{Z}\,(\mathrm{Fin}\,2)$ exhibiting nontriviality, non-vanishing
   universal traces, non-invariance of off-diagonal coordinates under shear conjugation
   `shearUnitFinTwo`, and a nonzero commutator acting nontrivially in `universalRep` while vanishing
   under `universalTrace`.

## Main declarations

- `Algebra.RepRel`, `Algebra.RepCoordRing`, `Algebra.RepCoordRing.coord`,
  `Algebra.RepCoordRing.universalRep`: defining congruence relations, universal commutative
  coordinate algebra $\mathcal{O}(\mathrm{Rep}_n(A))$, coordinate generators $x_{ij}(a)$, and
  universal matrix representation $\rho^{\mathrm{univ}}_{A, n}$.
- `Algebra.RepCoordRing.algHom_ext`, `Algebra.RepCoordRing.algEquiv_ext`,
  `Algebra.RepCoordRing.adjoin_range_coord_eq_top`, `Algebra.RepCoordRing.induction_on`,
  `Algebra.RepCoordRing.derivation_ext`: coordinate generation, induction, and extensionality for
  algebra homomorphisms, equivalences, and derivations.
- `Algebra.RepCoordRing.homEquiv`, `Algebra.RepCoordRing.mapAlgHom`,
  `Algebra.RepCoordRing.algEquivOfAlgEquiv`: Kontsevich–Rosenberg representability bijection and
  covariant functoriality.
- `Algebra.RepCoordRing.universalTrace`, `Algebra.RepCoordRing.cyclicTrace`,
  `Algebra.RepCoordRing.conjAlgEquiv`: universal trace, cyclic-quotient trace on
  `TauCeti.cyclicQuotient R A`, and $(M_n(R))^\times$-conjugation automorphisms.
- `Algebra.RepCoordRing.freeAlgebraAlgEquiv`, `Algebra.RepCoordRing.instNontrivialFreeAlgebra`,
  `Algebra.RepCoordRing.shearUnitFinTwo`,
  `Algebra.RepCoordRing.exists_conjAlgEquiv_fixes_universalTrace_and_moves_coord`,
  `Algebra.RepCoordRing.universalRep_commutator_int_ne_zero_and_universalTrace_eq_zero`: polynomial
  presentation for free algebras and concrete $\mathbb{Z}$-witnesses.
-/

public section

namespace Algebra

/-! ### Universal Matrix Representation Coordinate Algebra -/

/-- Elementary generating relations on $R[X_{(a, i, j)} \mid (a, i, j) \in A \times n \times n]$
cutting out the universal $n \times n$ matrix representation coordinate algebra of an associative
unital $R$-algebra $A$ over a commutative semiring $R$. -/
inductive RepRel (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] :
    MvPolynomial (A × n × n) R → MvPolynomial (A × n × n) R → Prop
  /-- Scalar linearity $X_{(r \cdot a, i, j)} \sim r \cdot X_{(a, i, j)}$. -/
  | smul (r : R) (a : A) (i j : n) :
      RepRel R n A (MvPolynomial.X (r • a, i, j)) (r • MvPolynomial.X (a, i, j))
  /-- Additivity $X_{(a + b, i, j)} \sim X_{(a, i, j)} + X_{(b, i, j)}$. -/
  | add (a b : A) (i j : n) :
      RepRel R n A (MvPolynomial.X (a + b, i, j))
        (MvPolynomial.X (a, i, j) + MvPolynomial.X (b, i, j))
  /-- Multiplicative identity $X_{(1, i, j)} \sim (1_{M_n})_{ij}$. -/
  | one (i j : n) :
      RepRel R n A (MvPolynomial.X (1, i, j))
        ((1 : Matrix n n (MvPolynomial (A × n × n) R)) i j)
  /-- Matrix multiplication $X_{(ab, i, j)} \sim \sum_{k \in n} X_{(a, i, k)} X_{(b, k, j)}$. -/
  | mul (a b : A) (i j : n) :
      RepRel R n A (MvPolynomial.X (a * b, i, j))
        (∑ k : n, MvPolynomial.X (a, i, k) * MvPolynomial.X (b, k, j))

/-- The universal commutative $R$-algebra $\mathcal{O}(\mathrm{Rep}_n(A))$ corepresenting
$n \times n$ matrix representations of an $R$-algebra $A$ over commutative $R$-algebras, constructed
as the semiring quotient `RingQuot (RepRel R n A)`. -/
@[expose]
def RepCoordRing (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] : Type _ :=
  RingQuot (RepRel R n A)

namespace RepCoordRing

section Instances

/-- Commutative semiring structure on `RepCoordRing R n A` over `[CommSemiring R]`, inherited from
`RingQuot`. -/
noncomputable instance instCommSemiring (R n A : Type*) [CommSemiring R] [Fintype n]
    [DecidableEq n] [Semiring A] [Algebra R A] : CommSemiring (RepCoordRing R n A) :=
  inferInstanceAs (CommSemiring (RingQuot (RepRel R n A)))

/-- Commutative ring structure on `RepCoordRing R n A` over `[CommRing R]`, inherited from
`RingQuot`. -/
noncomputable instance instCommRing (R n A : Type*) [CommRing R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] : CommRing (RepCoordRing R n A) :=
  inferInstanceAs (CommRing (RingQuot (RepRel R n A)))

/-- Default `0` inhabitant on `RepCoordRing R n A`. -/
noncomputable instance instInhabited (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] : Inhabited (RepCoordRing R n A) :=
  inferInstanceAs (Inhabited (RingQuot (RepRel R n A)))

/-- Scalar action on `RepCoordRing R n A` for `[CommSemiring S] [CommSemiring R] [Algebra S R]`,
delegated to `RingQuot` so that `ℕ`- and `ℤ`-algebra structures are diamond-free. -/
noncomputable instance instSMul (S R n A : Type*) [CommSemiring S] [CommSemiring R] [Algebra S R]
    [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A] : SMul S (RepCoordRing R n A) :=
  inferInstanceAs (SMul S (RingQuot (RepRel R n A)))

/-- Tower `S`-algebra structure on `RepCoordRing R n A` for `[CommSemiring S] [CommSemiring R]
[Algebra S R]`. -/
noncomputable instance (priority := 900) instAlgebraTower (S R n A : Type*) [CommSemiring S]
    [CommSemiring R] [Algebra S R] [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A] :
    Algebra S (RepCoordRing R n A) :=
  inferInstanceAs (Algebra S (RingQuot (RepRel R n A)))

/-- Canonical commutative `R`-algebra structure on `RepCoordRing R n A`. -/
noncomputable instance instAlgebra (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] : Algebra R (RepCoordRing R n A) :=
  inferInstance

/-- Scalar tower compatibility on `RepCoordRing R n A`. -/
instance instIsScalarTower (S T R n A : Type*) [CommSemiring S] [CommSemiring T] [CommSemiring R]
    [SMul S T] [Algebra S R] [Algebra T R] [IsScalarTower S T R]
    [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A] :
    IsScalarTower S T (RepCoordRing R n A) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (RepRel R n A)))

/-- Commuting scalar actions on `RepCoordRing R n A`. -/
instance instSMulCommClass (S T R n A : Type*) [CommSemiring S] [CommSemiring T] [CommSemiring R]
    [Algebra S R] [Algebra T R] [SMulCommClass S T R]
    [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A] :
    SMulCommClass S T (RepCoordRing R n A) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (RepRel R n A)))

end Instances

/-! ### Coordinate Generators, Universal Representation, and Extensionality -/

private noncomputable def mkPolyAlgHom (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] : MvPolynomial (A × n × n) R →ₐ[R] RepCoordRing R n A :=
  RingQuot.mkAlgHom R (RepRel R n A)

/-- The $(i, j)$-matrix coordinate generator $x_{ij}(a) \in \mathcal{O}(\mathrm{Rep}_n(A))$
associated to $a \in A$ and $i, j \in n$, defined as the quotient class of $X_{(a, i, j)}$. -/
noncomputable def coord (R n : Type*) {A : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] (a : A) (i j : n) : RepCoordRing R n A :=
  RingQuot.mkAlgHom R (RepRel R n A) (MvPolynomial.X (a, i, j))

section CoordLemmasSemiring

variable {R n A : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A]

private theorem mkPolyAlgHom_rel {x y : MvPolynomial (A × n × n) R} (h : RepRel R n A x y) :
    mkPolyAlgHom R n A x = mkPolyAlgHom R n A y :=
  RingQuot.mkAlgHom_rel R h

private theorem mkPolyAlgHom_X (a : A) (i j : n) :
    mkPolyAlgHom R n A (MvPolynomial.X (a, i, j)) = coord R n a i j :=
  rfl

/-- Definitional expansion of `Algebra.RepCoordRing.coord` as the `RingQuot.mkAlgHom` image of
`MvPolynomial.X (a, i, j)`. -/
theorem coord_def (a : A) (i j : n) :
    coord R n a i j = RingQuot.mkAlgHom R (RepRel R n A) (MvPolynomial.X (a, i, j)) := by
  rfl

/-- Scalar linearity of `Algebra.RepCoordRing.coord` in the algebra element. -/
@[simp, grind =]
theorem coord_smul (r : R) (a : A) (i j : n) :
    coord R n (r • a) i j = r • coord R n a i j := by
  simpa only [map_smul, mkPolyAlgHom_X] using mkPolyAlgHom_rel (RepRel.smul r a i j)

/-- Every coordinate generator of `0 : A` vanishes. -/
@[simp, grind =]
theorem coord_zero (i j : n) :
    coord R n (0 : A) i j = 0 := by
  simpa using coord_smul (R := R) (n := n) (0 : R) (0 : A) i j

/-- Additivity of `Algebra.RepCoordRing.coord` in the algebra element. -/
@[simp, grind =]
theorem coord_add (a b : A) (i j : n) :
    coord R n (a + b) i j = coord R n a i j + coord R n b i j := by
  simpa only [map_add, mkPolyAlgHom_X] using mkPolyAlgHom_rel (R := R) (RepRel.add a b i j)

/-- Identity-matrix normalization for coordinates of `1 : A`. -/
@[simp, grind =]
theorem coord_one (i j : n) :
    coord R n (1 : A) i j = if i = j then 1 else 0 := by
  have h := mkPolyAlgHom_rel (R := R) (A := A) (RepRel.one i j)
  rw [mkPolyAlgHom_X, Matrix.one_apply] at h
  rw [h]
  split_ifs <;> simp

/-- Coordinates of scalar elements `algebraMap R A r` form a scalar diagonal matrix. -/
@[simp, grind =]
theorem coord_algebraMap (r : R) (i j : n) :
    coord R n (algebraMap R A r) i j =
      if i = j then algebraMap R (RepCoordRing R n A) r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, coord_smul, coord_one]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Matrix multiplication relation for coordinates of a product `a * b`. -/
@[simp, grind =]
theorem coord_mul (a b : A) (i j : n) :
    coord R n (a * b) i j = ∑ k : n, coord R n a i k * coord R n b k j := by
  simpa only [map_sum, map_mul, mkPolyAlgHom_X] using mkPolyAlgHom_rel (RepRel.mul a b i j)

end CoordLemmasSemiring

/-- The universal $n \times n$ matrix representation
$\rho^{\mathrm{univ}}_{A, n} : A \toₐ[R] M_n(\mathcal{O}(\mathrm{Rep}_n(A)))$ sending $a \in A$ to
the matrix of coordinate generators $(x_{ij}(a))_{i, j \in n}$. -/
noncomputable def universalRep (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] : A →ₐ[R] Matrix n n (RepCoordRing R n A) where
  toFun a := Matrix.of fun i j ↦ coord R n a i j
  map_one' := by ext i j; simp [Matrix.one_apply]
  map_mul' a b := by ext i j; simp [Matrix.mul_apply]
  map_zero' := by ext i j; simp
  map_add' a b := by ext i j; simp
  commutes' r := by ext i j; simp [Matrix.algebraMap_matrix_apply]

/-- The coordinate generators $x_{ij}(a)$ ($a \in A$, $i, j \in n$) generate
`RepCoordRing R n A` as an $R$-algebra. -/
theorem adjoin_range_coord_eq_top (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] :
    Algebra.adjoin R (Set.range fun p : A × n × n ↦ coord R n p.1 p.2.1 p.2.2) = ⊤ := by
  let π : MvPolynomial (A × n × n) R →ₐ[R] RepCoordRing R n A :=
    RingQuot.mkAlgHom R (RepRel R n A)
  have hrange : Set.range (fun p : A × n × n ↦ coord R n p.1 p.2.1 p.2.2) =
      π '' Set.range (MvPolynomial.X : A × n × n → MvPolynomial (A × n × n) R) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
    AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective R (RepRel R n A)

section ExtSemiring

variable {R n A : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A]

/-- Matrix-level expansion of `Algebra.RepCoordRing.universalRep`. -/
theorem universalRep_def (a : A) :
    universalRep R n A a = Matrix.of fun i j ↦ coord R n a i j := by
  rfl

/-- The `(i, j)`-entry of `universalRep R n A a` is `coord R n a i j`. -/
@[simp, grind =]
theorem universalRep_apply (a : A) (i j : n) :
    universalRep R n A a i j = coord R n a i j := by
  rfl

/-- Two $R$-algebra homomorphisms out of `RepCoordRing R n A` are equal if they agree on every
coordinate generator `coord R n a i j`. -/
@[ext 1200]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {φ ψ : RepCoordRing R n A →ₐ[R] B}
    (h : ∀ (a : A) (i j : n), φ (coord R n a i j) = ψ (coord R n a i j)) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext' R φ ψ
  ext ⟨a, i, j⟩
  exact h a i j

/-- Two $R$-algebra equivalences out of `RepCoordRing R n A` are equal if they agree on every
coordinate generator `coord R n a i j`. -/
theorem algEquiv_ext {B : Type*} [Semiring B] [Algebra R B]
    {e₁ e₂ : RepCoordRing R n A ≃ₐ[R] B}
    (h : ∀ (a : A) (i j : n), e₁ (coord R n a i j) = e₂ (coord R n a i j)) :
    e₁ = e₂ :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext h)

/-- Structural algebra induction on `RepCoordRing R n A`: any predicate containing scalars and
coordinate generators and closed under addition and multiplication holds everywhere. -/
@[elab_as_elim]
theorem induction_on {motive : RepCoordRing R n A → Prop} (x : RepCoordRing R n A)
    (hC : ∀ r : R, motive (algebraMap R (RepCoordRing R n A) r))
    (hcoord : ∀ (a : A) (i j : n), motive (coord R n a i j))
    (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (hmul : ∀ x y, motive x → motive y → motive (x * y)) :
    motive x := by
  have hx :
      x ∈ Algebra.adjoin R (Set.range fun p : A × n × n ↦ coord R n p.1 p.2.1 p.2.2) := by
    rw [adjoin_range_coord_eq_top]
    trivial
  exact Algebra.adjoin_induction
    (fun _ hmem ↦ by obtain ⟨⟨a, i, j⟩, rfl⟩ := hmem; exact hcoord a i j)
    hC
    (fun _ _ _ _ ↦ hadd _ _)
    (fun _ _ _ _ ↦ hmul _ _)
    hx

/-- Two $R$-derivations out of `RepCoordRing R n A` into a module $M$ are equal if they agree on
every coordinate generator `coord R n a i j`. -/
@[ext 1100]
theorem derivation_ext {M : Type*} [AddCommMonoid M] [Module (RepCoordRing R n A) M] [Module R M]
    {D₁ D₂ : Derivation R (RepCoordRing R n A) M}
    (h : ∀ (a : A) (i j : n), D₁ (coord R n a i j) = D₂ (coord R n a i j)) :
    D₁ = D₂ := by
  apply Derivation.ext_of_adjoin_eq_top _ (adjoin_range_coord_eq_top R n A)
  rintro _ ⟨⟨a, i, j⟩, rfl⟩
  exact h a i j

end ExtSemiring

section CoordinatesRing

variable {R n A : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Ring A] [Algebra R A]

/-- Negation compatibility of `Algebra.RepCoordRing.coord` over rings. -/
@[simp, grind =]
theorem coord_neg (a : A) (i j : n) :
    coord R n (-a) i j = -coord R n a i j := by
  rw [← neg_one_smul R a, coord_smul, neg_one_smul]

/-- Subtraction compatibility of `Algebra.RepCoordRing.coord` over rings. -/
@[simp, grind =]
theorem coord_sub (a b : A) (i j : n) :
    coord R n (a - b) i j = coord R n a i j - coord R n b i j := by
  rw [sub_eq_add_neg, coord_add, coord_neg, sub_eq_add_neg]

end CoordinatesRing

/-! ### Kontsevich–Rosenberg Representability Adjunction and Functoriality -/

section Adjunction

/-- Kontsevich–Rosenberg representability equivalence identifying commutative $R$-algebra
homomorphisms $\mathcal{O}(\mathrm{Rep}_n(A)) \to B$ with $n \times n$ matrix representations
$A \to M_n(B)$ via pushforward of `universalRep R n A`. -/
noncomputable def homEquiv (R n A B : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] [CommSemiring B] [Algebra R B] :
    (RepCoordRing R n A →ₐ[R] B) ≃ (A →ₐ[R] Matrix n n B) where
  toFun φ := φ.mapMatrix.comp (universalRep R n A)
  invFun ρ :=
    RingQuot.liftAlgHom R
      ⟨MvPolynomial.aeval (fun p : A × n × n ↦ ρ p.1 p.2.1 p.2.2), by
        intro x y hrel
        cases hrel with
        | smul r a i j =>
          simp only [map_smul, MvPolynomial.aeval_X, Matrix.smul_apply]
        | add a b i j =>
          simp only [map_add, MvPolynomial.aeval_X, Matrix.add_apply]
        | one i j =>
          rw [MvPolynomial.aeval_X, map_one, Matrix.one_apply, Matrix.one_apply]
          split_ifs <;> simp
        | mul a b i j =>
          simp only [map_sum, map_mul, MvPolynomial.aeval_X, Matrix.mul_apply]⟩
  left_inv φ := by
    ext a i j
    exact (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ (MvPolynomial.X (a, i, j))).trans
      (MvPolynomial.aeval_X _ (a, i, j))
  right_inv ρ := by
    ext a i j
    exact (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ (MvPolynomial.X (a, i, j))).trans
      (MvPolynomial.aeval_X _ (a, i, j))

section HomEquivLemmas

variable {R n A B B' : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
  [Semiring A] [Algebra R A] [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']

/-- Matrix-level expansion of `Algebra.RepCoordRing.homEquiv`. -/
theorem homEquiv_apply (φ : RepCoordRing R n A →ₐ[R] B) (a : A) :
    homEquiv R n A B φ a = (universalRep R n A a).map φ := by
  rfl

/-- Composition form of `Algebra.RepCoordRing.homEquiv` via `AlgHom.mapMatrix`. -/
theorem homEquiv_eq_mapMatrix_comp (φ : RepCoordRing R n A →ₐ[R] B) :
    homEquiv R n A B φ = φ.mapMatrix.comp (universalRep R n A) := by
  rfl

/-- Entrywise evaluation of `Algebra.RepCoordRing.homEquiv`. -/
@[simp, grind =]
theorem homEquiv_apply_apply (φ : RepCoordRing R n A →ₐ[R] B) (a : A) (i j : n) :
    homEquiv R n A B φ a i j = φ (coord R n a i j) := by
  rfl

/-- Evaluating `(homEquiv R n A B).symm ρ` on `coord R n a i j` recovers `ρ a i j`. -/
@[simp, grind =]
theorem homEquiv_symm_coord (ρ : A →ₐ[R] Matrix n n B) (a : A) (i j : n) :
    (homEquiv R n A B).symm ρ (coord R n a i j) = ρ a i j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ (MvPolynomial.X (a, i, j))).trans
    (MvPolynomial.aeval_X _ (a, i, j))

/-- Entrywise pushforward of `universalRep R n A a` along `(homEquiv R n A B).symm ρ` recovers
`ρ a`. -/
@[simp, grind =]
theorem map_homEquiv_symm_universalRep (ρ : A →ₐ[R] Matrix n n B) (a : A) :
    (universalRep R n A a).map ((homEquiv R n A B).symm ρ) = ρ a := by
  ext i j
  simp

/-- Uniqueness characterization of `(homEquiv R n A B).symm ρ` on matrix representations. -/
theorem eq_homEquiv_symm_iff {φ : RepCoordRing R n A →ₐ[R] B} {ρ : A →ₐ[R] Matrix n n B} :
    φ = (homEquiv R n A B).symm ρ ↔ ∀ a : A, (universalRep R n A a).map φ = ρ a := by
  rw [(homEquiv R n A B).eq_symm_apply, AlgHom.ext_iff]
  rfl

/-- `homEquiv` sends the identity algebra homomorphism to `universalRep R n A`. -/
@[simp, grind =]
theorem homEquiv_id :
    homEquiv R n A (RepCoordRing R n A) (AlgHom.id R (RepCoordRing R n A)) =
      universalRep R n A := by
  ext a i j
  rfl

/-- `(homEquiv R n A _).symm` sends `universalRep R n A` to the identity algebra homomorphism. -/
@[simp, grind =]
theorem homEquiv_symm_universalRep :
    (homEquiv R n A (RepCoordRing R n A)).symm (universalRep R n A) =
      AlgHom.id R (RepCoordRing R n A) :=
  (homEquiv R n A (RepCoordRing R n A)).symm_apply_eq.mpr homEquiv_id.symm

/-- Naturality of `homEquiv` in the target commutative $R$-algebra $B$. -/
theorem homEquiv_comp (ψ : B →ₐ[R] B') (φ : RepCoordRing R n A →ₐ[R] B) :
    homEquiv R n A B' (ψ.comp φ) = ψ.mapMatrix.comp (homEquiv R n A B φ) := by
  ext a i j
  rfl

/-- Naturality of `(homEquiv R n A B).symm` under post-composition with $\psi : B \toₐ[R] B'$. -/
theorem comp_homEquiv_symm (ψ : B →ₐ[R] B') (ρ : A →ₐ[R] Matrix n n B) :
    ψ.comp ((homEquiv R n A B).symm ρ) = (homEquiv R n A B').symm (ψ.mapMatrix.comp ρ) := by
  ext a i j
  simp

end HomEquivLemmas

section Functoriality

/-- Covariant $R$-algebra homomorphism $f_* : \mathcal{O}(\mathrm{Rep}_n(A)) \to
\mathcal{O}(\mathrm{Rep}_n(A'))$ induced by an $R$-algebra homomorphism $f : A \toₐ[R] A'$,
corresponding geometrically to pullback of $n \times n$ representations along $f$. -/
noncomputable def mapAlgHom (R n : Type*) {A A' : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] [Semiring A] [Algebra R A] [Semiring A'] [Algebra R A']
    (f : A →ₐ[R] A') : RepCoordRing R n A →ₐ[R] RepCoordRing R n A' :=
  (homEquiv R n A (RepCoordRing R n A')).symm ((universalRep R n A').comp f)

section MapAlgHomLemmas

variable {R n A A' A'' B : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
  [Semiring A] [Algebra R A] [Semiring A'] [Algebra R A'] [Semiring A''] [Algebra R A'']
  [CommSemiring B] [Algebra R B]

/-- Definitional expansion of `Algebra.RepCoordRing.mapAlgHom` via `homEquiv`. -/
theorem mapAlgHom_def (f : A →ₐ[R] A') :
    mapAlgHom R n f =
      (homEquiv R n A (RepCoordRing R n A')).symm ((universalRep R n A').comp f) := by
  rfl

/-- Action of `Algebra.RepCoordRing.mapAlgHom R n f` on `coord R n a i j`. -/
@[simp, grind =]
theorem mapAlgHom_coord (f : A →ₐ[R] A') (a : A) (i j : n) :
    mapAlgHom R n f (coord R n a i j) = coord R n (f a) i j := by
  simp [mapAlgHom_def]

/-- Entrywise pushforward of `universalRep R n A a` along `mapAlgHom R n f`. -/
@[simp, grind =]
theorem map_mapAlgHom_universalRep (f : A →ₐ[R] A') (a : A) :
    (universalRep R n A a).map (mapAlgHom R n f) = universalRep R n A' (f a) := by
  ext i j
  simp

/-- `Algebra.RepCoordRing.mapAlgHom R n` preserves the identity `R`-algebra homomorphism. -/
@[simp, grind =]
theorem mapAlgHom_id :
    mapAlgHom R n (AlgHom.id R A) = AlgHom.id R (RepCoordRing R n A) := by
  ext a i j
  simp

/-- `Algebra.RepCoordRing.mapAlgHom R n` preserves composition of `R`-algebra homomorphisms. -/
@[simp, grind =]
theorem mapAlgHom_comp (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') :
    mapAlgHom R n (g.comp f) = (mapAlgHom R n g).comp (mapAlgHom R n f) := by
  ext a i j
  simp

/-- Contravariant pullback naturality of `homEquiv` in the source algebra $A$. -/
theorem homEquiv_comp_mapAlgHom (φ : RepCoordRing R n A' →ₐ[R] B) (f : A →ₐ[R] A') :
    homEquiv R n A B (φ.comp (mapAlgHom R n f)) = (homEquiv R n A' B φ).comp f := by
  ext a i j
  simp

end MapAlgHomLemmas

/-- Commutative $R$-algebra isomorphism $\mathcal{O}(\mathrm{Rep}_n(A)) \simeqₐ[R]
\mathcal{O}(\mathrm{Rep}_n(A'))$ induced by an $R$-algebra isomorphism $e : A \simeqₐ[R] A'$. -/
noncomputable def algEquivOfAlgEquiv (R n : Type*) {A A' : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] [Semiring A] [Algebra R A] [Semiring A'] [Algebra R A']
    (e : A ≃ₐ[R] A') : RepCoordRing R n A ≃ₐ[R] RepCoordRing R n A' :=
  AlgEquiv.ofAlgHom (mapAlgHom R n e.toAlgHom) (mapAlgHom R n e.symm.toAlgHom)
    (by ext a i j; simp)
    (by ext a i j; simp)

section AlgEquivLemmas

variable {R n A A' A'' : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
  [Semiring A] [Algebra R A] [Semiring A'] [Algebra R A'] [Semiring A''] [Algebra R A'']

/-- Underlying `AlgHom` of `algEquivOfAlgEquiv`. -/
theorem algEquivOfAlgEquiv_toAlgHom (e : A ≃ₐ[R] A') :
    (algEquivOfAlgEquiv R n e).toAlgHom = mapAlgHom R n e.toAlgHom := by
  rfl

/-- Action of `Algebra.RepCoordRing.algEquivOfAlgEquiv R n e` on `coord R n a i j`. -/
@[simp, grind =]
theorem algEquivOfAlgEquiv_coord (e : A ≃ₐ[R] A') (a : A) (i j : n) :
    algEquivOfAlgEquiv R n e (coord R n a i j) = coord R n (e a) i j :=
  mapAlgHom_coord e.toAlgHom a i j

/-- `Algebra.RepCoordRing.algEquivOfAlgEquiv R n` sends `AlgEquiv.refl` to `AlgEquiv.refl`. -/
@[simp, grind =]
theorem algEquivOfAlgEquiv_refl :
    algEquivOfAlgEquiv R n (AlgEquiv.refl : A ≃ₐ[R] A) = AlgEquiv.refl :=
  algEquiv_ext fun a i j ↦ by simp

/-- Inverse of `Algebra.RepCoordRing.algEquivOfAlgEquiv R n e` is
`algEquivOfAlgEquiv R n e.symm`. -/
@[simp, grind =]
theorem algEquivOfAlgEquiv_symm (e : A ≃ₐ[R] A') :
    (algEquivOfAlgEquiv R n e).symm = algEquivOfAlgEquiv R n e.symm := by
  rfl

/-- `Algebra.RepCoordRing.algEquivOfAlgEquiv R n` preserves composition of equivalences. -/
@[simp, grind =]
theorem algEquivOfAlgEquiv_trans (e₁ : A ≃ₐ[R] A') (e₂ : A' ≃ₐ[R] A'') :
    (algEquivOfAlgEquiv R n e₁).trans (algEquivOfAlgEquiv R n e₂) =
      algEquivOfAlgEquiv R n (e₁.trans e₂) :=
  algEquiv_ext fun a i j ↦ by simp

end AlgEquivLemmas

end Functoriality

end Adjunction

/-! ### Universal Character Traces and General Linear Conjugation Invariance -/

section TraceAndConjugation

/-- The universal character trace $\mathrm{tr}^{\mathrm{univ}}_{A, n} : A \toₗ[R]
\mathcal{O}(\mathrm{Rep}_n(A))$ sending $a \in A$ to the matrix trace
$\mathrm{tr}(\rho^{\mathrm{univ}}_{A, n}(a)) = \sum_{i \in n} x_{ii}(a)$. -/
noncomputable def universalTrace (R n A : Type*) [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] : A →ₗ[R] RepCoordRing R n A :=
  (Matrix.traceLinearMap n R (RepCoordRing R n A)).comp (universalRep R n A).toLinearMap

section UniversalTraceSemiring

variable {R n A : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A]

/-- Definitional expansion of `Algebra.RepCoordRing.universalTrace` as composition of
`Matrix.traceLinearMap` with `universalRep`. -/
theorem universalTrace_def :
    universalTrace R n A =
      (Matrix.traceLinearMap n R (RepCoordRing R n A)).comp (universalRep R n A).toLinearMap := by
  rfl

/-- `universalTrace R n A a` equals the matrix trace of `universalRep R n A a`. -/
theorem universalTrace_eq_trace_universalRep (a : A) :
    universalTrace R n A a = (universalRep R n A a).trace := by
  rfl

/-- Sum-of-diagonal-coordinates formula for `Algebra.RepCoordRing.universalTrace R n A a`. -/
@[simp, grind =]
theorem universalTrace_apply (a : A) :
    universalTrace R n A a = ∑ i : n, coord R n a i i := by
  rfl

/-- Cyclic symmetry $\mathrm{tr}^{\mathrm{univ}}_{A, n}(ab) =
\mathrm{tr}^{\mathrm{univ}}_{A, n}(ba)$ of the universal trace. -/
theorem universalTrace_mul_comm (a b : A) :
    universalTrace R n A (a * b) = universalTrace R n A (b * a) := by
  rw [universalTrace_eq_trace_universalRep, universalTrace_eq_trace_universalRep,
    map_mul, map_mul, Matrix.trace_mul_comm]

end UniversalTraceSemiring

private noncomputable def conjEndAlgHom (R : Type*) {n A : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] [Semiring A] [Algebra R A] (g : (Matrix n n R)ˣ) :
    RepCoordRing R n A →ₐ[R] RepCoordRing R n A :=
  let ι : Matrix n n R →ₐ[R] Matrix n n (RepCoordRing R n A) :=
    (Algebra.ofId R (RepCoordRing R n A)).mapMatrix
  let ug : (Matrix n n (RepCoordRing R n A))ˣ := Units.map ι.toMonoidHom g
  let conjMat : Matrix n n (RepCoordRing R n A) →ₐ[R] Matrix n n (RepCoordRing R n A) :=
    { toFun M := ↑ug⁻¹ * M * ↑ug
      map_one' := by rw [mul_one, Units.inv_mul]
      map_mul' M N := by
        calc
          ↑ug⁻¹ * (M * N) * ↑ug = ↑ug⁻¹ * M * (↑ug * ↑ug⁻¹) * N * ↑ug := by
            simp [Units.mul_inv, mul_assoc]
          _ = (↑ug⁻¹ * M * ↑ug) * (↑ug⁻¹ * N * ↑ug) := by
            simp [mul_assoc]
      map_zero' := by simp
      map_add' M N := by simp [mul_add, add_mul]
      commutes' r := by
        rw [← Algebra.commutes r (↑ug⁻¹ : Matrix n n (RepCoordRing R n A)), mul_assoc,
          Units.inv_mul, mul_one] }
  (homEquiv R n A (RepCoordRing R n A)).symm (conjMat.comp (universalRep R n A))

private theorem map_conjEndAlgHom_universalRep {R n A : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] [Semiring A] [Algebra R A] (g : (Matrix n n R)ˣ) (a : A) :
    (universalRep R n A a).map (conjEndAlgHom R (n := n) (A := A) g) =
      (↑g⁻¹ : Matrix n n R).map (algebraMap R (RepCoordRing R n A)) *
        universalRep R n A a *
        (↑g : Matrix n n R).map (algebraMap R (RepCoordRing R n A)) :=
  map_homEquiv_symm_universalRep _ a

private theorem map_scalar_matrix_algHom {R n B B' : Type*} [CommSemiring R]
    [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    (φ : B →ₐ[R] B') (M : Matrix n n R) :
    (M.map (algebraMap R B)).map φ = M.map (algebraMap R B') := by
  ext i j
  exact φ.commutes (M i j)

private theorem conjEndAlgHom_one {R n A : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] :
    conjEndAlgHom R (n := n) (A := A) 1 = AlgHom.id R (RepCoordRing R n A) := by
  apply (homEquiv R n A (RepCoordRing R n A)).injective
  rw [homEquiv_id]
  ext a i j
  have h1 : ((1 : Matrix n n R).map (algebraMap R (RepCoordRing R n A))) = 1 :=
    ((Algebra.ofId R (RepCoordRing R n A)).mapMatrix).map_one
  have hm := map_conjEndAlgHom_universalRep (A := A) (1 : (Matrix n n R)ˣ) a
  simp only [inv_one, Units.val_one, h1, one_mul, mul_one] at hm
  exact congr($hm i j)

private theorem conjEndAlgHom_mul {R n A : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] (g h : (Matrix n n R)ˣ) :
    conjEndAlgHom R (n := n) (A := A) (g * h) =
      (conjEndAlgHom R g).comp (conjEndAlgHom R h) := by
  apply (homEquiv R n A (RepCoordRing R n A)).injective
  ext a i j
  let ι : Matrix n n R →ₐ[R] Matrix n n (RepCoordRing R n A) :=
    (Algebra.ofId R (RepCoordRing R n A)).mapMatrix
  have lhs_eq :
      homEquiv R n A (RepCoordRing R n A) (conjEndAlgHom R (g * h)) a =
        ι ↑(g * h)⁻¹ * universalRep R n A a * ι ↑(g * h) :=
    map_conjEndAlgHom_universalRep (g * h) a
  have rhs_eq :
      homEquiv R n A (RepCoordRing R n A) ((conjEndAlgHom R g).comp (conjEndAlgHom R h)) a =
        ι ↑(g * h)⁻¹ * universalRep R n A a * ι ↑(g * h) := by
    rw [homEquiv_comp, AlgHom.comp_apply, AlgHom.mapMatrix_apply, homEquiv_apply,
      map_conjEndAlgHom_universalRep]
    change (conjEndAlgHom R g).mapMatrix (ι ↑h⁻¹ * universalRep R n A a * ι ↑h) = _
    rw [map_mul, map_mul]
    have hh₁ : (conjEndAlgHom R (A := A) g).mapMatrix (ι ↑h⁻¹) = ι ↑h⁻¹ :=
      map_scalar_matrix_algHom _ _
    have hh₂ : (conjEndAlgHom R (A := A) g).mapMatrix (ι ↑h) = ι ↑h :=
      map_scalar_matrix_algHom _ _
    have hg : (conjEndAlgHom R (A := A) g).mapMatrix (universalRep R n A a) =
        ι ↑g⁻¹ * universalRep R n A a * ι ↑g :=
      map_conjEndAlgHom_universalRep g a
    rw [hh₁, hh₂, hg, mul_inv_rev, Units.val_mul, Units.val_mul, map_mul, map_mul]
    simp only [mul_assoc]
  exact congr($(lhs_eq.trans rhs_eq.symm) i j)

/-- The commutative $R$-algebra conjugation automorphism
$\theta_g : \mathcal{O}(\mathrm{Rep}_n(A)) \simeqₐ[R] \mathcal{O}(\mathrm{Rep}_n(A))$ attached to
an invertible scalar matrix $g \in (M_n(R))^\times$, uniquely characterized by
$M_n(\theta_g)(\rho^{\mathrm{univ}}_{A, n}(a)) = g^{-1} \rho^{\mathrm{univ}}_{A, n}(a) g$. -/
noncomputable def conjAlgEquiv (R : Type*) {n A : Type*} [CommSemiring R] [Fintype n]
    [DecidableEq n] [Semiring A] [Algebra R A] (g : (Matrix n n R)ˣ) :
    RepCoordRing R n A ≃ₐ[R] RepCoordRing R n A :=
  AlgEquiv.ofAlgHom (conjEndAlgHom R g) (conjEndAlgHom R g⁻¹)
    (by rw [← conjEndAlgHom_mul, mul_inv_cancel, conjEndAlgHom_one])
    (by rw [← conjEndAlgHom_mul, inv_mul_cancel, conjEndAlgHom_one])

section ConjAlgEquivLemmas

variable {R n A : Type*} [CommSemiring R] [Fintype n] [DecidableEq n] [Semiring A] [Algebra R A]

/-- Entrywise action of `conjAlgEquiv R g` on `universalRep R n A a` is matrix conjugation by
`g`. -/
@[simp, grind =]
theorem map_conjAlgEquiv_universalRep (g : (Matrix n n R)ˣ) (a : A) :
    (universalRep R n A a).map (conjAlgEquiv R g) =
      (↑g⁻¹ : Matrix n n R).map (algebraMap R (RepCoordRing R n A)) *
        universalRep R n A a *
        (↑g : Matrix n n R).map (algebraMap R (RepCoordRing R n A)) :=
  map_conjEndAlgHom_universalRep g a

/-- Coordinate-level formula for `conjAlgEquiv R g (coord R n a i j)`. -/
theorem conjAlgEquiv_coord (g : (Matrix n n R)ˣ) (a : A) (i j : n) :
    conjAlgEquiv R g (coord R n a i j) =
      (((↑g⁻¹ : Matrix n n R).map (algebraMap R (RepCoordRing R n A)) *
        universalRep R n A a *
        (↑g : Matrix n n R).map (algebraMap R (RepCoordRing R n A))) i j) :=
  congr($(map_conjAlgEquiv_universalRep (A := A) g a) i j)

/-- Uniqueness characterization of `(conjAlgEquiv R g).toAlgHom` as the unique $R$-algebra
endomorphism conjugating `universalRep R n A` by $g$. -/
theorem eq_conjAlgEquiv_iff {φ : RepCoordRing R n A →ₐ[R] RepCoordRing R n A}
    {g : (Matrix n n R)ˣ} :
    φ = (conjAlgEquiv R g).toAlgHom ↔
      ∀ a : A, (universalRep R n A a).map φ =
        (↑g⁻¹ : Matrix n n R).map (algebraMap R (RepCoordRing R n A)) *
          universalRep R n A a *
          (↑g : Matrix n n R).map (algebraMap R (RepCoordRing R n A)) :=
  eq_homEquiv_symm_iff

/-- Conjugation by the identity matrix `1` is the identity automorphism `AlgEquiv.refl`. -/
@[simp, grind =]
theorem conjAlgEquiv_one :
    conjAlgEquiv R (1 : (Matrix n n R)ˣ) = (AlgEquiv.refl : RepCoordRing R n A ≃ₐ[R] _) :=
  AlgEquiv.coe_toAlgHom_injective conjEndAlgHom_one

/-- Group action law $\theta_{gh} = \theta_g \circ \theta_h$ in bundled `AlgEquiv.trans` form. -/
theorem conjAlgEquiv_mul (g h : (Matrix n n R)ˣ) :
    conjAlgEquiv R (A := A) (g * h) = (conjAlgEquiv R h).trans (conjAlgEquiv R g) :=
  AlgEquiv.coe_toAlgHom_injective (conjEndAlgHom_mul g h)

/-- Pointwise left action law $\theta_{gh}(x) = \theta_g(\theta_h(x))$ for
$g, h \in (M_n(R))^\times$. -/
theorem conjAlgEquiv_mul_apply (g h : (Matrix n n R)ˣ) (x : RepCoordRing R n A) :
    conjAlgEquiv R (g * h) x = conjAlgEquiv R g (conjAlgEquiv R h x) :=
  congr($(conjAlgEquiv_mul (A := A) g h) x)

/-- Inverse of `conjAlgEquiv R g` is `conjAlgEquiv R g⁻¹`. -/
@[simp, grind =]
theorem conjAlgEquiv_symm (g : (Matrix n n R)ˣ) :
    (conjAlgEquiv R (A := A) g).symm = conjAlgEquiv R g⁻¹ := by
  rfl

/-- Applying `conjAlgEquiv R g⁻¹` after `conjAlgEquiv R g` recovers `x`. -/
@[simp, grind =]
theorem conjAlgEquiv_inv_apply_self (g : (Matrix n n R)ˣ) (x : RepCoordRing R n A) :
    conjAlgEquiv R g⁻¹ (conjAlgEquiv R g x) = x := by
  simp [← conjAlgEquiv_mul_apply]

/-- Applying `conjAlgEquiv R g` after `conjAlgEquiv R g⁻¹` recovers `x`. -/
@[simp, grind =]
theorem conjAlgEquiv_apply_inv_self (g : (Matrix n n R)ˣ) (x : RepCoordRing R n A) :
    conjAlgEquiv R g (conjAlgEquiv R g⁻¹ x) = x := by
  simp [← conjAlgEquiv_mul_apply]

/-- General linear conjugation fixes every universal trace:
$\theta_g(\mathrm{tr}^{\mathrm{univ}}_{A, n}(a)) = \mathrm{tr}^{\mathrm{univ}}_{A, n}(a)$. -/
@[grind =]
theorem conjAlgEquiv_universalTrace (g : (Matrix n n R)ˣ) (a : A) :
    conjAlgEquiv R g (universalTrace R n A a) = universalTrace R n A a := by
  let ι : Matrix n n R →ₐ[R] Matrix n n (RepCoordRing R n A) :=
    (Algebra.ofId R (RepCoordRing R n A)).mapMatrix
  let ug : (Matrix n n (RepCoordRing R n A))ˣ := Units.map ι.toMonoidHom g
  rw [universalTrace_eq_trace_universalRep,
    AddMonoidHom.map_trace (conjAlgEquiv R (A := A) g) (universalRep R n A a),
    map_conjAlgEquiv_universalRep]
  exact Matrix.trace_units_conj' ug (universalRep R n A a)

end ConjAlgEquivLemmas

/-- The descended universal cyclic trace
$\overline{\mathrm{tr}}^{\mathrm{univ}}_{A, n} : A / [A, A]_R \toₗ[R]
\mathcal{O}(\mathrm{Rep}_n(A))$ on `TauCeti.cyclicQuotient R A`. -/
noncomputable def cyclicTrace (R n A : Type*) [CommRing R] [Fintype n] [DecidableEq n]
    [Ring A] [Algebra R A] : TauCeti.cyclicQuotient R A →ₗ[R] RepCoordRing R n A :=
  (TauCeti.commutatorSubmodule R A).liftQ (universalTrace R n A)
    ((TauCeti.commutatorSubmodule_le_ker_iff (universalTrace R n A)).2
      fun x y ↦ universalTrace_mul_comm x y)

section CyclicTraceLemmas

variable {R n A : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Ring A] [Algebra R A]

/-- The universal trace vanishes on the commutator submodule `TauCeti.commutatorSubmodule R A`. -/
theorem universalTrace_eq_zero_of_mem_commutatorSubmodule {a : A}
    (ha : a ∈ TauCeti.commutatorSubmodule R A) :
    universalTrace R n A a = 0 :=
  LinearMap.mem_ker.1
    (((TauCeti.commutatorSubmodule_le_ker_iff (universalTrace R n A)).2
      fun x y ↦ universalTrace_mul_comm x y) ha)

/-- Definitional expansion of `Algebra.RepCoordRing.cyclicTrace` via `Submodule.liftQ`. -/
theorem cyclicTrace_def :
    cyclicTrace R n A =
      (TauCeti.commutatorSubmodule R A).liftQ (universalTrace R n A)
        ((TauCeti.commutatorSubmodule_le_ker_iff (universalTrace R n A)).2
          fun x y ↦ universalTrace_mul_comm x y) := by
  rfl

/-- Evaluation of `Algebra.RepCoordRing.cyclicTrace R n A` on a cyclic quotient coset. -/
@[simp, grind =]
theorem cyclicTrace_mk (a : A) :
    cyclicTrace R n A (Submodule.Quotient.mk a) = universalTrace R n A a :=
  Submodule.liftQ_apply _ _ a

/-- General linear conjugation fixes every descended cyclic trace class on
`TauCeti.cyclicQuotient R A`. -/
@[simp, grind =]
theorem conjAlgEquiv_cyclicTrace (g : (Matrix n n R)ˣ) (x : TauCeti.cyclicQuotient R A) :
    conjAlgEquiv R g (cyclicTrace R n A x) = cyclicTrace R n A x := by
  induction x using Submodule.Quotient.induction_on with
  | _ a => rw [cyclicTrace_mk, conjAlgEquiv_universalTrace]

end CyclicTraceLemmas

end TraceAndConjugation

/-! ### Representation Coordinate Algebra of a Free Associative Algebra and Witnesses -/

section FreeAlgebraAndWitnesses

/-- Two $R$-algebra homomorphisms out of `RepCoordRing R n (FreeAlgebra R X)` into a commutative
$R$-algebra $B$ are equal if they agree on the coordinates `coord R n (FreeAlgebra.ι R x) i j` of
the free generators $x \in X$. -/
theorem freeAlgebra_algHom_ext {R n X B : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    [CommSemiring B] [Algebra R B]
    {φ ψ : RepCoordRing R n (FreeAlgebra R X) →ₐ[R] B}
    (h : ∀ (x : X) (i j : n),
      φ (coord R n (FreeAlgebra.ι R x) i j) = ψ (coord R n (FreeAlgebra.ι R x) i j)) :
    φ = ψ := by
  apply (homEquiv R n (FreeAlgebra R X) B).injective
  apply FreeAlgebra.hom_ext
  ext x i j
  exact h x i j

/-- Canonical commutative $R$-algebra isomorphism
$\mathcal{O}(\mathrm{Rep}_n(R\langle X\rangle)) \simeqₐ[R] R[Y_{(x, i, j)} \mid (x, i, j) \in
X \times n \times n]$ sending $x_{ij}(\iota(x)) \mapsto Y_{(x, i, j)}$. -/
noncomputable def freeAlgebraAlgEquiv (R n X : Type*) [CommSemiring R] [Fintype n]
    [DecidableEq n] :
    RepCoordRing R n (FreeAlgebra R X) ≃ₐ[R] MvPolynomial (X × n × n) R :=
  let ρY : FreeAlgebra R X →ₐ[R] Matrix n n (MvPolynomial (X × n × n) R) :=
    FreeAlgebra.lift R fun x : X ↦ Matrix.of fun i j : n ↦ MvPolynomial.X (x, i, j)
  let toPoly : RepCoordRing R n (FreeAlgebra R X) →ₐ[R] MvPolynomial (X × n × n) R :=
    (homEquiv R n (FreeAlgebra R X) (MvPolynomial (X × n × n) R)).symm ρY
  let ofPoly : MvPolynomial (X × n × n) R →ₐ[R] RepCoordRing R n (FreeAlgebra R X) :=
    MvPolynomial.aeval fun p : X × n × n ↦ coord R n (FreeAlgebra.ι R p.1) p.2.1 p.2.2
  AlgEquiv.ofAlgHom toPoly ofPoly
    (by ext ⟨x, i, j⟩; simp [toPoly, ofPoly, ρY])
    (freeAlgebra_algHom_ext fun x i j ↦ by simp [toPoly, ofPoly, ρY])

/-- `freeAlgebraAlgEquiv R n X` sends `coord R n (FreeAlgebra.ι R x) i j` to
`MvPolynomial.X (x, i, j)`. -/
@[simp, grind =]
theorem freeAlgebraAlgEquiv_coord_ι {R n X : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (x : X) (i j : n) :
    freeAlgebraAlgEquiv R n X (coord R n (FreeAlgebra.ι R x) i j) =
      MvPolynomial.X (x, i, j) := by
  change (homEquiv R n (FreeAlgebra R X) (MvPolynomial (X × n × n) R)).symm _
      (coord R n (FreeAlgebra.ι R x) i j) = _
  rw [homEquiv_symm_coord, FreeAlgebra.lift_ι_apply, Matrix.of_apply]

/-- `(freeAlgebraAlgEquiv R n X).symm` sends `MvPolynomial.X p` to
`coord R n (FreeAlgebra.ι R p.1) p.2.1 p.2.2`. -/
@[simp, grind =]
theorem freeAlgebraAlgEquiv_symm_X {R n X : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (p : X × n × n) :
    (freeAlgebraAlgEquiv R n X).symm (MvPolynomial.X p) =
      coord R n (FreeAlgebra.ι R p.1) p.2.1 p.2.2 :=
  MvPolynomial.aeval_X _ p

/-- Uniqueness of `freeAlgebraAlgEquiv` among $R$-algebra homomorphisms sending
$x_{ij}(\iota(x)) \mapsto Y_{(x, i, j)}$. -/
theorem eq_freeAlgebraAlgEquiv_iff {R n X : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    {φ : RepCoordRing R n (FreeAlgebra R X) →ₐ[R] MvPolynomial (X × n × n) R} :
    φ = (freeAlgebraAlgEquiv R n X).toAlgHom ↔
      ∀ (x : X) (i j : n),
        φ (coord R n (FreeAlgebra.ι R x) i j) = MvPolynomial.X (x, i, j) :=
  ⟨fun h x i j ↦ by rw [h]; exact freeAlgebraAlgEquiv_coord_ι x i j,
    fun h ↦ freeAlgebra_algHom_ext fun x i j ↦
      (h x i j).trans (freeAlgebraAlgEquiv_coord_ι x i j).symm⟩

/-- Any $n \times n$ matrix representation of $A$ over a nontrivial commutative $R$-algebra $B$
witnesses nontriviality of `RepCoordRing R n A`. -/
theorem nontrivial_of_algHom {R n A B : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    [Semiring A] [Algebra R A] [CommSemiring B] [Algebra R B] [Nontrivial B]
    (ρ : A →ₐ[R] Matrix n n B) : Nontrivial (RepCoordRing R n A) :=
  ((homEquiv R n A B).symm ρ).toRingHom.domain_nontrivial

/-- Over any nontrivial commutative semiring $R$, the representation coordinate algebra of any free
algebra `FreeAlgebra R X` is nontrivial. -/
instance instNontrivialFreeAlgebra (R n X : Type*) [CommSemiring R] [Nontrivial R]
    [Fintype n] [DecidableEq n] : Nontrivial (RepCoordRing R n (FreeAlgebra R X)) :=
  (freeAlgebraAlgEquiv R n X).toEquiv.nontrivial

/-- The elementary upper-triangular shear unit $1 + E_{01} \in \mathrm{GL}_2(\mathbb{Z})$ with
explicit inverse $1 - E_{01}$. -/
def shearUnitFinTwo : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := 1 + Matrix.single 0 1 1
  inv := 1 - Matrix.single 0 1 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- In `RepCoordRing ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2))`, the universal trace of the first free
generator $\iota(0)$ is nonzero. -/
theorem universalTrace_ι_int_ne_zero :
    universalTrace ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) (FreeAlgebra.ι ℤ (0 : Fin 2)) ≠ 0 := by
  let ρ₀ : FreeAlgebra ℤ (Fin 2) →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
    FreeAlgebra.lift ℤ fun _ : Fin 2 ↦ Matrix.single 0 0 1
  let φ₀ : RepCoordRing ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) →ₐ[ℤ] ℤ :=
    (homEquiv ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) ℤ).symm ρ₀
  intro hzero
  have hval : φ₀ (universalTrace ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2))
      (FreeAlgebra.ι ℤ (0 : Fin 2))) = 1 := by
    simp [φ₀, ρ₀, Fin.sum_univ_two]
  rw [hzero, map_zero] at hval
  exact zero_ne_one hval

/-- Conjugation by `shearUnitFinTwo` moves the off-diagonal coordinate generator
$x_{01}(\iota(0))$ in `RepCoordRing ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2))`. -/
theorem conjAlgEquiv_shearUnitFinTwo_coord_ne :
    conjAlgEquiv ℤ shearUnitFinTwo
        (coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (0 : Fin 2)) 0 1) ≠
      coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (0 : Fin 2)) 0 1 := by
  let ρ₀ : FreeAlgebra ℤ (Fin 2) →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
    FreeAlgebra.lift ℤ fun _ : Fin 2 ↦ Matrix.single 0 0 1
  let φ₀ : RepCoordRing ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) →ₐ[ℤ] ℤ :=
    (homEquiv ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) ℤ).symm ρ₀
  intro heq
  have hpush := congr(φ₀ $heq)
  have hrhs : φ₀ (coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (0 : Fin 2)) 0 1) = 0 := by
    simp [φ₀, ρ₀]
  have hlhs : φ₀ (conjAlgEquiv ℤ shearUnitFinTwo
      (coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (0 : Fin 2)) 0 1)) = 1 := by
    rw [conjAlgEquiv_coord]
    simp [Matrix.mul_apply, Fin.sum_univ_two, shearUnitFinTwo, φ₀, ρ₀]
  rw [hlhs, hrhs] at hpush
  exact one_ne_zero hpush

/-- Over $\mathbb{Z}$ and $n = \mathrm{Fin}\,2$, there exists an invertible matrix
$g \in (M_2(\mathbb{Z}))^\times$ whose conjugation automorphism fixes every universal trace on
$\mathrm{FreeAlgebra}\,\mathbb{Z}\,(\mathrm{Fin}\,2)$ (with $\mathrm{tr}^{\mathrm{univ}}(\iota(0))
\ne 0$) yet moves the off-diagonal coordinate $x_{01}(\iota(0))$. -/
theorem exists_conjAlgEquiv_fixes_universalTrace_and_moves_coord :
    ∃ g : (Matrix (Fin 2) (Fin 2) ℤ)ˣ,
      (∀ a : FreeAlgebra ℤ (Fin 2),
        conjAlgEquiv ℤ g (universalTrace ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) a) =
          universalTrace ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) a) ∧
      universalTrace ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) (FreeAlgebra.ι ℤ (0 : Fin 2)) ≠ 0 ∧
      conjAlgEquiv ℤ g (coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (0 : Fin 2)) 0 1) ≠
        coord ℤ (Fin 2) (FreeAlgebra.ι ℤ (0 : Fin 2)) 0 1 :=
  ⟨shearUnitFinTwo, conjAlgEquiv_universalTrace shearUnitFinTwo,
    universalTrace_ι_int_ne_zero, conjAlgEquiv_shearUnitFinTwo_coord_ne⟩

/-- Active commutator witness on $\mathrm{FreeAlgebra}\,\mathbb{Z}\,(\mathrm{Fin}\,2)$: the
commutator $[\iota(0), \iota(1)]$ belongs to `TauCeti.commutatorSubmodule`, acts nontrivially in
`universalRep ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2))`, and vanishes under `universalTrace`. -/
theorem universalRep_commutator_int_ne_zero_and_universalTrace_eq_zero :
    let c : FreeAlgebra ℤ (Fin 2) :=
      FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 1 - FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0
    c ∈ TauCeti.commutatorSubmodule ℤ (FreeAlgebra ℤ (Fin 2)) ∧
      universalRep ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) c ≠ 0 ∧
      universalTrace ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) c = 0 := by
  refine ⟨TauCeti.mul_sub_mul_mem_commutatorSubmodule ℤ _ _ _, ?_,
    universalTrace_eq_zero_of_mem_commutatorSubmodule
      (TauCeti.mul_sub_mul_mem_commutatorSubmodule ℤ _ _ _)⟩
  let ρ₁ : FreeAlgebra ℤ (Fin 2) →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
    FreeAlgebra.lift ℤ fun k : Fin 2 ↦
      if k = 0 then Matrix.single 0 1 1 else Matrix.single 1 0 1
  let φ₁ : RepCoordRing ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) →ₐ[ℤ] ℤ :=
    (homEquiv ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2)) ℤ).symm ρ₁
  intro hmat
  have h00 : φ₁ (universalRep ℤ (Fin 2) (FreeAlgebra ℤ (Fin 2))
      (FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 1 - FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0) 0 0) = 1 := by
    simp [φ₁, ρ₁, Fin.sum_univ_two]
  rw [hmat, Matrix.zero_apply, map_zero] at h00
  exact zero_ne_one h00

end FreeAlgebraAndWitnesses

end RepCoordRing

end Algebra
