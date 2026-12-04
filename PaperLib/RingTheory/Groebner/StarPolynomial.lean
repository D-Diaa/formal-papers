module

public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Free $*$-Monoids and Scalar Noncommutative $*$-Polynomials

This module formalizes the induced $*$-ring and $*$-module structures on a monoid algebra $R[M]$,
the diamond-free free $*$-monoid carrier `FreeStarMonoid α` on an arbitrary alphabet $\Sigma$
equipped with an involutive star, the generator alphabet (`FreeStarGen g`) and compatibility free
$*$-monoid $\langle x, x^* \rangle$ realized via `FreeMonoid (FreeStarGen g)`
(`FreeMonoid.instStarMulOfInvolutiveStar`, `FreeStarGen.wordX`, `FreeStarGen.wordXStar`), the
scalar noncommutative polynomial algebra $R\langle x, x^* \rangle$ (`FreeStarPoly R g`) over a
polymorphic coefficient semiring $R$ with monomial arithmetic and degree filtration
(`FreeStarPoly.degree`, `FreeStarPoly.natDegree`), and matrix-tuple evaluation into matrix
$*$-algebras (`FreeStarGen.eval`, `FreeStarGen.evalWord`, `FreeStarPoly.eval`) sending self-adjoint
polynomials (`IsSelfAdjoint`) to Hermitian (and, under `TrivialStar R`, symmetric) matrices.

## Main declarations

- `PaperLib.MonoidAlgebra.instStarRing`, `PaperLib.MonoidAlgebra.instStarModule`: $*$-ring and
  $*$-module structures
  on `MonoidAlgebra R M` induced by a $*$-semiring (respectively commutative $*$-semiring) $R$ and a
  $*$-monoid $M$.
- `PaperLib.FreeStarMonoid`, `PaperLib.FreeStarMonoid.instMonoid`,
  `PaperLib.FreeStarMonoid.instDecidableEq`,
`PaperLib.FreeStarMonoid.toFreeMonoid`, `PaperLib.FreeStarMonoid.toList`,
  `PaperLib.FreeStarMonoid.ofList`,
`PaperLib.FreeStarMonoid.of`, `PaperLib.FreeStarMonoid.instStar`,
  `PaperLib.FreeStarMonoid.instStarMul`: the diamond-free
  free $*$-monoid $F(\Sigma)$ on an arbitrary alphabet $\Sigma$ with `[InvolutiveStar Σ]` reversing
words and applying `PaperLib.star` letterwise, avoiding any collision with
  `Mathlib.Algebra.Star.Free`.
- `PaperLib.FreeStarGen`, `PaperLib.FreeStarGen.starGen`, `PaperLib.FreeStarGen.instInvolutiveStar`,
  `PaperLib.FreeStarGen.equivSum`,
  `PaperLib.FreeStarGen.instDecidableEq`, `PaperLib.FreeStarGen.instFintype`: the $2g$ generators of
  $\langle x, x^* \rangle$, their involution, and their equivalence with `Fin g ⊕ Fin g`.
- `PaperLib.FreeMonoid.instDecidableEq`, `PaperLib.FreeMonoid.instStar`,
  `PaperLib.FreeMonoid.instStarMulOfInvolutiveStar`,
`PaperLib.FreeStarGen.wordX`, `PaperLib.FreeStarGen.wordXStar`: decidable equality on `FreeMonoid
  α`, the
  order-reversing involution specialized to `FreeMonoid (FreeStarGen g)` for downstream
  compatibility, and the generator words $x_i, x_i^* \in \langle x, x^* \rangle$.
- `PaperLib.FreeStarPoly`, `PaperLib.FreeStarPoly.monomial`, `PaperLib.FreeStarPoly.x`,
  `PaperLib.FreeStarPoly.xStar`,
`PaperLib.FreeStarPoly.natDegree`, `PaperLib.FreeStarPoly.degree`: scalar noncommutative
  $*$-polynomials
  $R\langle x, x^* \rangle$ over a semiring $R$, monomials, generators, support expansion, and
  polynomial degree.
- `PaperLib.FreeStarGen.eval`, `PaperLib.FreeStarGen.evalWord`, `PaperLib.FreeStarPoly.evalAlgHom`,
  `PaperLib.FreeStarPoly.eval`,
`PaperLib.FreeStarPoly.isHermitian_eval_of_isSelfAdjoint`, `PaperLib.FreeStarPoly.isSymm_eval`:
  matrix-tuple
evaluation via `PaperLib.FreeMonoid.lift` and `PaperLib.MonoidAlgebra.lift`, together with Hermitian
  and symmetric
  preservation on self-adjoint polynomials.
-/

public section

namespace PaperLib


namespace MonoidAlgebra

open _root_.MonoidAlgebra

section StarRing

variable {R M : Type*} [Semiring R] [StarRing R] [Monoid M] [StarMul M]

/-- The $*$-ring structure on a monoid algebra $R[M]$ induced by a $*$-semiring $R$ and a
$*$-monoid $M$, mapping $\sum_m r_m m \mapsto \sum_m r_m^* m^*$. -/
noncomputable scoped instance instStarRing : StarRing (MonoidAlgebra R M) where
  star x := mapDomain star (map (starAddEquiv : R ≃+ R).toAddMonoidHom x)
  star_involutive x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      dsimp only at hx₁ hx₂
      simp only [MonoidAlgebra.map_add, mapDomain_add, hx₁, hx₂]
    | single a r => simp
  star_mul x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, MonoidAlgebra.map_add, mapDomain_add, mul_add, hx₁, hx₂]
    | single a r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [mul_add, MonoidAlgebra.map_add, mapDomain_add, add_mul, hy₁, hy₂]
      | single b s => simp [single_mul_single]
  star_add x y := by simp [MonoidAlgebra.map_add, mapDomain_add]

/-- The involution on $R[M]$ maps a monomial `single a r` to `single (star a) (star r)`. -/
@[simp, grind =]
lemma star_single (a : M) (r : R) :
    star (single a r : MonoidAlgebra R M) = single (star a) (star r) := by
  simp [Star.star]

/-- The coefficient of $m \in M$ in $x^*$ is $(x_{m^*})^*$. -/
@[simp, grind =]
lemma coeff_star (x : MonoidAlgebra R M) (m : M) :
    (star x).coeff m = star (x.coeff (star m)) := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | single a r =>
    simp only [star_single, coeff_single]
    by_cases h : a = star m
    · subst h; simp
    · have h' : star a ≠ m := fun h' ↦ h (by rw [← h', star_star])
      simp [Ne.symm h, Ne.symm h']

end StarRing

section StarModule

variable {R M : Type*} [CommSemiring R] [StarRing R] [Monoid M] [StarMul M]

/-- The $*$-module structure on $R[M]$ over a commutative $*$-semiring $R$, satisfying
$(r \cdot x)^* = r^* \cdot x^*$. -/
noncomputable scoped instance instStarModule : StarModule R (MonoidAlgebra R M) where
  star_smul r x := by ext m; simp

end StarModule

end MonoidAlgebra

namespace FreeMonoid

open _root_.FreeMonoid

/-- Computable decidable equality on `FreeMonoid α` induced by `FreeMonoid.toListEquiv`. -/
@[instance_reducible]
def instDecidableEq {α : Type*} [DecidableEq α] : DecidableEq (FreeMonoid α) :=
  toListEquiv.decidableEq

attribute [scoped instance] instDecidableEq

end FreeMonoid

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

section FreeStarMonoid

/-- Diamond-free carrier for the free $*$-monoid $F(\Sigma)$ on an arbitrary alphabet $\Sigma$
equipped with a letterwise star operation. Separating `FreeStarMonoid α` from `FreeMonoid α`
avoids colliding with Mathlib's global `FreeMonoid.instStarMul` in `Mathlib.Algebra.Star.Free`,
which fixes every letter `FreeMonoid.of a`. -/
@[expose] def FreeStarMonoid (α : Type*) : Type _ := FreeMonoid α

namespace FreeStarMonoid

variable {α : Type*}

/-- Monoid structure on `FreeStarMonoid α` inherited from `FreeMonoid α`. -/
instance instMonoid : Monoid (FreeStarMonoid α) :=
  inferInstanceAs (Monoid (FreeMonoid α))

/-- Computable decidable equality on `FreeStarMonoid α` inherited from `FreeMonoid α`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (FreeStarMonoid α) :=
  inferInstanceAs (DecidableEq (FreeMonoid α))

/-- Canonical monoid isomorphism identifying `FreeStarMonoid α` with `FreeMonoid α`. -/
@[expose] def toFreeMonoid : FreeStarMonoid α ≃* FreeMonoid α :=
  MulEquiv.refl (FreeMonoid α)

/-- Underlying word list of an element of `FreeStarMonoid α`. -/
@[expose] def toList (w : FreeStarMonoid α) : List α :=
  (toFreeMonoid w).toList

/-- Constructor from a list of letters in `α` to `FreeStarMonoid α`. -/
@[expose] def ofList (l : List α) : FreeStarMonoid α :=
  toFreeMonoid.symm (FreeMonoid.ofList l)

/-- Single-letter word in `FreeStarMonoid α`. -/
@[expose] def of (a : α) : FreeStarMonoid α :=
  toFreeMonoid.symm (FreeMonoid.of a)

/-- Extensionality for `FreeStarMonoid α` via underlying lists. -/
@[ext]
lemma ext {u v : FreeStarMonoid α} (h : u.toList = v.toList) : u = v :=
  toFreeMonoid.injective (FreeMonoid.ext_iff.mpr h)

/-- `FreeStarMonoid.toList` of `ofList l` is `l`. -/
@[simp, grind =]
lemma toList_ofList (l : List α) : (ofList l).toList = l := by rfl

/-- `FreeStarMonoid.ofList` of `w.toList` is `w`. -/
@[simp, grind =]
lemma ofList_toList (w : FreeStarMonoid α) : ofList w.toList = w := by rfl

/-- `FreeStarMonoid.toList` of `1` is the empty list `[]`. -/
@[simp, grind =]
lemma toList_one : (1 : FreeStarMonoid α).toList = [] := by rfl

/-- `FreeStarMonoid.toList` of `of a` is `[a]`. -/
@[simp, grind =]
lemma toList_of (a : α) : (of a).toList = [a] := by rfl

/-- `FreeStarMonoid.toList` sends products to list concatenation. -/
@[simp, grind =]
lemma toList_mul (u v : FreeStarMonoid α) : (u * v).toList = u.toList ++ v.toList :=
  FreeMonoid.toList_mul (toFreeMonoid u) (toFreeMonoid v)

/-- The star operation on `FreeStarMonoid α` reversing a word and applying `star` to each letter. -/
instance instStar [Star α] : Star (FreeStarMonoid α) where
  star w := ofList (w.toList.map star).reverse

/-- The underlying list of $w^* \in F(\Sigma)$ is `(w.toList.map star).reverse`. -/
@[simp, grind =]
lemma toList_star [Star α] (w : FreeStarMonoid α) :
    (star w).toList = (w.toList.map star).reverse := by rfl

/-- The order-reversing involution on `FreeStarMonoid α` induced by an involutive star on `α`,
mapping $(a_1 \cdots a_k)^* = a_k^* \cdots a_1^*$. -/
instance instStarMul [InvolutiveStar α] : StarMul (FreeStarMonoid α) where
  star_involutive w := by ext1; simp [List.map_reverse, Function.comp_def]
  star_mul u v := by ext1; simp

/-- The involution of a single-letter word `FreeStarMonoid.of a` is
`FreeStarMonoid.of (star a)`. -/
@[simp, grind =]
lemma star_of [Star α] (a : α) : star (of a) = of (star a) := by rfl

/-- The involution on `FreeStarMonoid α` preserves word length: $|w^*| = |w|$. -/
@[grind =]
lemma length_star [Star α] (w : FreeStarMonoid α) :
    (star w).toList.length = w.toList.length := by simp

end FreeStarMonoid

end FreeStarMonoid

section FreeStarGen

/-- The generators of the free $*$-monoid $\langle x, x^* \rangle$ in $g$ variables:
$x_i$ (`FreeStarGen.x i`) and $x_i^*$ (`FreeStarGen.xStar i`) for $0 \le i < g$. -/
inductive FreeStarGen (g : ℕ) : Type
  /-- The $i$-th indeterminate letter $x_i$ ($0 \le i < g$). -/
  | x (i : Fin g) : FreeStarGen g
  /-- The $i$-th formal adjoint letter $x_i^*$ ($0 \le i < g$). -/
  | xStar (i : Fin g) : FreeStarGen g

namespace FreeStarGen

variable {g : ℕ}

/-- The involution on generators of $\langle x, x^* \rangle$ swapping $x_i$ and $x_i^*$. -/
def starGen : FreeStarGen g → FreeStarGen g
  | x i => xStar i
  | xStar i => x i

/-- Definitional unfolding of `FreeStarGen.starGen`. -/
lemma starGen_def (a : FreeStarGen g) :
    starGen a = match a with | x i => xStar i | xStar i => x i := by rfl

/-- `starGen` maps the generator $x_i$ to $x_i^*$. -/
@[simp, grind =]
lemma starGen_x (i : Fin g) : starGen (x i) = xStar i := by rfl

/-- `starGen` maps the generator $x_i^*$ to $x_i$. -/
@[simp, grind =]
lemma starGen_xStar (i : Fin g) : starGen (xStar i) = x i := by rfl

/-- The `InvolutiveStar` instance on `FreeStarGen g` swapping $x_i$ and $x_i^*$. -/
instance instInvolutiveStar : InvolutiveStar (FreeStarGen g) where
  star := starGen
  star_involutive a := by cases a <;> rfl

/-- The involution of the generator $x_i$ is $x_i^*$. -/
@[simp, grind =]
lemma star_x (i : Fin g) : star (x i : FreeStarGen g) = xStar i := by rfl

/-- The involution of the generator $x_i^*$ is $x_i$. -/
@[simp, grind =]
lemma star_xStar (i : Fin g) : star (xStar i : FreeStarGen g) = x i := by rfl

/-- For every $0 \le i, j < g$, the generators $x_i$ and $x_j^*$ in `FreeStarGen g` are distinct. -/
lemma x_ne_xStar (i j : Fin g) : (x i : FreeStarGen g) ≠ xStar j := by rintro ⟨⟩

end FreeStarGen

/-! Restricted strictly to `FreeStarGen g` for reverse-cone compatibility with
`PaperLib.Algebra.Star.MatrixEvaluation` (which directly uses `MonoidAlgebra.star_single` and
`FreeMonoid.star_of_eq_of_star` on `FreeMonoid (FreeStarGen g)` without importing
`Mathlib.Algebra.Star.Free`). For arbitrary alphabets, use the diamond-free `FreeStarMonoid α`. -/
namespace FreeMonoid

open _root_.FreeMonoid

/-- The star operation on `FreeMonoid (FreeStarGen g)` reversing a word and applying `star` to each
letter. -/
instance instStar {g : ℕ} : Star (FreeMonoid (FreeStarGen g)) where
  star w := ofList (w.toList.map star).reverse

/-- The underlying list of $w^* \in F(\Sigma_g)$ is `(w.toList.map star).reverse`. -/
@[simp, grind =]
lemma toList_star_of_star {g : ℕ} (w : FreeMonoid (FreeStarGen g)) :
    (star w).toList = (w.toList.map star).reverse := by rfl

/-- The order-reversing involution on `FreeMonoid (FreeStarGen g)` mapping
$(a_1 \cdots a_k)^* = a_k^* \cdots a_1^*$. -/
instance instStarMulOfInvolutiveStar {g : ℕ} : StarMul (FreeMonoid (FreeStarGen g)) where
  star_involutive w := by ext1; simp [toList_star_of_star, List.map_reverse, Function.comp_def]
  star_mul u v := by ext1; simp

/-- The involution of a single-letter word `FreeMonoid.of a` in `FreeMonoid (FreeStarGen g)` is
`FreeMonoid.of (star a)`. -/
@[simp, grind =]
lemma star_of_eq_of_star {g : ℕ} (a : FreeStarGen g) : star (of a) = of (star a) := by rfl

/-- The involution on `FreeMonoid (FreeStarGen g)` preserves word length: $|w^*| = |w|$. -/
@[grind =]
lemma length_star {g : ℕ} (w : FreeMonoid (FreeStarGen g)) :
    (star w).toList.length = w.toList.length := by simp

end FreeMonoid

namespace FreeStarGen

variable {g : ℕ}

/-- For every $0 \le i, j < g$, the generators $x_i^*$ and $x_j$ in `FreeStarGen g` are distinct. -/
lemma xStar_ne_x (i j : Fin g) : (xStar i : FreeStarGen g) ≠ x j := by rintro ⟨⟩

/-- Equivalence between `FreeStarGen g` and `Fin g ⊕ Fin g`. -/
def equivSum : FreeStarGen g ≃ Fin g ⊕ Fin g where
  toFun
    | x i => Sum.inl i
    | xStar i => Sum.inr i
  invFun
    | Sum.inl i => x i
    | Sum.inr i => xStar i
  left_inv a := by cases a <;> rfl
  right_inv s := by cases s <;> rfl

/-- `equivSum` maps the generator $x_i$ to `Sum.inl i`. -/
@[simp, grind =]
lemma equivSum_x (i : Fin g) : equivSum (x i) = Sum.inl i := by rfl

/-- `equivSum` maps the generator $x_i^*$ to `Sum.inr i`. -/
@[simp, grind =]
lemma equivSum_xStar (i : Fin g) : equivSum (xStar i) = Sum.inr i := by rfl

/-- `FreeStarGen.equivSum.symm` maps `Sum.inl i` to the generator $x_i$. -/
@[simp, grind =]
lemma equivSum_symm_inl (i : Fin g) : equivSum.symm (Sum.inl i) = x i := by rfl

/-- `FreeStarGen.equivSum.symm` maps `Sum.inr i` to the generator $x_i^*$. -/
@[simp, grind =]
lemma equivSum_symm_inr (i : Fin g) : equivSum.symm (Sum.inr i) = xStar i := by rfl

/-- Computable decidable equality on `FreeStarGen g`. -/
@[instance_reducible]
def instDecidableEq : DecidableEq (FreeStarGen g) := equivSum.decidableEq

attribute [instance] instDecidableEq

/-- `FreeStarGen g` is a finite type with $2g$ elements. -/
instance instFintype : Fintype (FreeStarGen g) :=
  Fintype.ofEquiv (Fin g ⊕ Fin g) equivSum.symm

variable (g) in
/-- The cardinality of `FreeStarGen g` is $2g$. -/
lemma card_eq : Fintype.card (FreeStarGen g) = 2 * g := by
  rw [Fintype.card_congr equivSum, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The single-letter generator word $x_i \in \langle x, x^* \rangle$ in
`FreeMonoid (FreeStarGen g)`. -/
def wordX (i : Fin g) : FreeMonoid (FreeStarGen g) := FreeMonoid.of (x i)

/-- The single-letter generator word $x_i^* \in \langle x, x^* \rangle$ in
`FreeMonoid (FreeStarGen g)`. -/
def wordXStar (i : Fin g) : FreeMonoid (FreeStarGen g) := FreeMonoid.of (xStar i)

/-- `wordX i` equals the single-letter word `FreeMonoid.of (x i)`. -/
lemma wordX_eq_of (i : Fin g) : wordX i = FreeMonoid.of (x i) := by rfl

/-- `wordXStar i` equals the single-letter word `FreeMonoid.of (xStar i)`. -/
lemma wordXStar_eq_of (i : Fin g) : wordXStar i = FreeMonoid.of (xStar i) := by rfl

/-- The underlying list of `wordX i` is `[FreeStarGen.x i]`. -/
@[simp, grind =]
lemma toList_wordX (i : Fin g) : (wordX i).toList = [x i] := by rfl

/-- The underlying list of `wordXStar i` is `[FreeStarGen.xStar i]`. -/
@[simp, grind =]
lemma toList_wordXStar (i : Fin g) : (wordXStar i).toList = [xStar i] := by rfl

/-- The involution of the generator word $x_i$ is $x_i^*$. -/
@[simp, grind =]
lemma star_wordX (i : Fin g) : star (wordX i) = wordXStar i := by rfl

/-- The involution of the generator word $x_i^*$ is $x_i$. -/
@[simp, grind =]
lemma star_wordXStar (i : Fin g) : star (wordXStar i) = wordX i := by rfl

/-- The length of the generator word $x_i$ is $1$. -/
@[grind =]
lemma length_wordX (i : Fin g) : (wordX i).toList.length = 1 := by rfl

/-- The length of the generator word $x_i^*$ is $1$. -/
@[grind =]
lemma length_wordXStar (i : Fin g) : (wordXStar i).toList.length = 1 := by rfl

/-- Generator words `wordX i` and `wordX j` are equal if and only if $i = j$. -/
@[simp, grind =]
lemma wordX_inj {i j : Fin g} : wordX i = wordX j ↔ i = j := by
  simp [wordX, FreeMonoid.of_injective.eq_iff]

/-- Generator words `wordXStar i` and `wordXStar j` are equal if and only if $i = j$. -/
@[simp, grind =]
lemma wordXStar_inj {i j : Fin g} : wordXStar i = wordXStar j ↔ i = j := by
  simp [wordXStar, FreeMonoid.of_injective.eq_iff]

/-- Every generator word $x_i$ is distinct from the empty word $1$. -/
@[simp]
lemma wordX_ne_one (i : Fin g) : wordX i ≠ 1 := FreeMonoid.of_ne_one (x i)

/-- Every generator word $x_i^*$ is distinct from the empty word $1$. -/
@[simp]
lemma wordXStar_ne_one (i : Fin g) : wordXStar i ≠ 1 := FreeMonoid.of_ne_one (xStar i)

/-- For all $0 \le i, j < g$, the generator words $x_i$ and $x_j^*$ in
`FreeMonoid (FreeStarGen g)` are distinct. -/
lemma wordX_ne_wordXStar (i j : Fin g) : wordX i ≠ wordXStar j :=
  fun h ↦ x_ne_xStar i j (FreeMonoid.of_injective h)

/-- For all $0 \le i, j < g$, the generator words $x_i^*$ and $x_j$ in
`FreeMonoid (FreeStarGen g)` are distinct. -/
lemma wordXStar_ne_wordX (i j : Fin g) : wordXStar i ≠ wordX j :=
  fun h ↦ xStar_ne_x i j (FreeMonoid.of_injective h)

end FreeStarGen

end FreeStarGen

/-- The algebra $R\langle x, x^* \rangle$ of scalar noncommutative polynomials in $2g$ variables
$x_i$ and $x_i^*$ ($0 \le i < g$) with coefficients in a semiring $R$. -/
abbrev FreeStarPoly (R : Type*) [Semiring R] (g : ℕ) : Type _ :=
  MonoidAlgebra R (FreeMonoid (FreeStarGen g))

namespace FreeStarPoly

section NCPolyAlgebra

variable {R : Type*} [Semiring R] {g : ℕ}

/-- The monomial $r w \in R\langle x, x^* \rangle$ with coefficient $r \in R$ and word
$w \in \langle x, x^* \rangle$. -/
noncomputable def monomial (w : FreeMonoid (FreeStarGen g)) (r : R) : FreeStarPoly R g :=
  MonoidAlgebra.single w r

variable (R) in
/-- The noncommutative polynomial variable $x_i \in R\langle x, x^* \rangle$. -/
noncomputable def x (i : Fin g) : FreeStarPoly R g :=
  monomial (FreeStarGen.wordX i) 1

variable (R) in
/-- The noncommutative polynomial variable $x_i^* \in R\langle x, x^* \rangle$. -/
noncomputable def xStar (i : Fin g) : FreeStarPoly R g :=
  monomial (FreeStarGen.wordXStar i) 1

/-- `monomial w r` equals `MonoidAlgebra.single w r`. -/
lemma monomial_eq_single (w : FreeMonoid (FreeStarGen g)) (r : R) :
    monomial w r = MonoidAlgebra.single w r := by rfl

variable (R) in
/-- `x R i` equals the unit-coefficient monomial `monomial (FreeStarGen.wordX i) 1`. -/
lemma x_eq_monomial (i : Fin g) : x R i = monomial (FreeStarGen.wordX i) 1 := by rfl

variable (R) in
/-- `xStar R i` equals the unit-coefficient monomial `monomial (FreeStarGen.wordXStar i) 1`. -/
lemma xStar_eq_monomial (i : Fin g) : xStar R i = monomial (FreeStarGen.wordXStar i) 1 := by rfl

/-- Coefficient of a word $u$ in `monomial w r`. -/
lemma coeff_monomial (w u : FreeMonoid (FreeStarGen g)) (r : R) :
    (monomial w r).coeff u = if w = u then r else 0 := by
  simp [monomial, MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Over any semiring $R$, the coefficient of $w$ in `monomial w r` is $r$. -/
@[simp, grind =]
lemma coeff_monomial_self (w : FreeMonoid (FreeStarGen g)) (r : R) :
    (monomial w r).coeff w = r := by simp [coeff_monomial]

/-- For distinct words $w \neq u$, the coefficient of $u$ in `monomial w r` is $0$. -/
lemma coeff_monomial_of_ne {w u : FreeMonoid (FreeStarGen g)} (r : R) (h : w ≠ u) :
    (monomial w r).coeff u = 0 := by simp [coeff_monomial, h]

/-- A scalar monomial `monomial w r` vanishes if and only if $r = 0$. -/
@[simp, grind =]
lemma monomial_eq_zero_iff {w : FreeMonoid (FreeStarGen g)} {r : R} :
    monomial w r = 0 ↔ r = 0 := MonoidAlgebra.single_eq_zero

/-- A scalar monomial `monomial w r` with $r \neq 0$ is nonzero. -/
lemma monomial_ne_zero {w : FreeMonoid (FreeStarGen g)} {r : R} (hr : r ≠ 0) :
    monomial w r ≠ 0 := mt monomial_eq_zero_iff.mp hr

/-- The support of `monomial w r` for $r \neq 0$ is $\{w\}$. -/
lemma support_monomial_of_ne_zero {w : FreeMonoid (FreeStarGen g)} {r : R} (hr : r ≠ 0) :
    (monomial w r).coeff.support = {w} := by
  ext u
  simp [coeff_monomial, hr, eq_comm]

/-- Decomposition of any scalar polynomial $q \in R\langle x, x^* \rangle$ over a semiring $R$ as a
sum of monomials over `q.coeff.support`. -/
lemma sum_support_monomial (q : FreeStarPoly R g) :
    ∑ w ∈ q.coeff.support, monomial w (q.coeff w) = q :=
  MonoidAlgebra.sum_coeff_single q

/-- The coefficient finitely-supported function `p.coeff` is zero if and only if $p = 0$. -/
lemma coeff_eq_zero_iff {p : FreeStarPoly R g} : p.coeff = 0 ↔ p = 0 :=
  ⟨fun h ↦ by ext w; exact DFunLike.congr_fun h w, fun h ↦ by simp [h]⟩

/-- The support of `p.coeff` is nonempty if and only if $p \neq 0$. -/
lemma coeff_support_nonempty_iff {p : FreeStarPoly R g} :
    p.coeff.support.Nonempty ↔ p ≠ 0 := by
  rw [Finsupp.support_nonempty_iff, ne_eq, coeff_eq_zero_iff]

variable (R) in
/-- Coefficient of a word $w$ in the polynomial variable $x_i$. -/
lemma coeff_x (i : Fin g) (w : FreeMonoid (FreeStarGen g)) :
    (x R i).coeff w = if FreeStarGen.wordX i = w then 1 else 0 :=
  coeff_monomial (FreeStarGen.wordX i) w 1

variable (R) in
/-- Coefficient of a word $w$ in the polynomial variable $x_i^*$. -/
lemma coeff_xStar (i : Fin g) (w : FreeMonoid (FreeStarGen g)) :
    (xStar R i).coeff w = if FreeStarGen.wordXStar i = w then 1 else 0 :=
  coeff_monomial (FreeStarGen.wordXStar i) w 1

/-- A monomial with coefficient $0$ is the zero polynomial. -/
@[simp, grind =]
lemma monomial_zero (w : FreeMonoid (FreeStarGen g)) : monomial w (0 : R) = 0 := by simp [monomial]

/-- `monomial w` is additive in the scalar coefficient. -/
lemma monomial_add (w : FreeMonoid (FreeStarGen g)) (r₁ r₂ : R) :
    monomial w (r₁ + r₂) = monomial w r₁ + monomial w r₂ := by simp [monomial]

/-- Multiplication of monomials in $R\langle x, x^* \rangle$. -/
@[simp, grind =]
lemma monomial_mul_monomial (w₁ w₂ : FreeMonoid (FreeStarGen g)) (r₁ r₂ : R) :
    monomial w₁ r₁ * monomial w₂ r₂ = monomial (w₁ * w₂) (r₁ * r₂) := by
  simp [monomial, MonoidAlgebra.single_mul_single]

/-- Scalar multiplication of a monomial in $R\langle x, x^* \rangle$. -/
@[simp, grind =]
lemma smul_monomial (c : R) (w : FreeMonoid (FreeStarGen g)) (r : R) :
    c • monomial w r = monomial w (c * r) := by simp [monomial]

variable (R) in
/-- The multiplicative identity $1 \in R\langle x, x^* \rangle$ equals `monomial 1 1`. -/
lemma one_eq_monomial : (1 : FreeStarPoly R g) = monomial 1 1 := MonoidAlgebra.one_def

end NCPolyAlgebra

section NCPolyStarAlgebra

variable {R : Type*} [Semiring R] [StarRing R] {g : ℕ}

/-- The involution of `monomial w r` in $R\langle x, x^* \rangle$ is
`monomial (star w) (star r)`. -/
@[simp, grind =]
lemma star_monomial (w : FreeMonoid (FreeStarGen g)) (r : R) :
    star (monomial w r) = monomial (star w) (star r) := by simp [monomial]

/-- The involution of the variable $x_i \in R\langle x, x^* \rangle$ is $x_i^*$. -/
@[simp, grind =]
lemma star_x (i : Fin g) : star (x R i) = xStar R i := by simp [x, xStar]

/-- The involution of the variable $x_i^* \in R\langle x, x^* \rangle$ is $x_i$. -/
@[simp, grind =]
lemma star_xStar (i : Fin g) : star (xStar R i) = x R i := by simp [x, xStar]

end NCPolyStarAlgebra

section ScalarDegree

variable {R : Type*} [Semiring R] {g : ℕ}

/-- The natural degree of a scalar noncommutative polynomial $p \in R\langle x, x^* \rangle$,
defined as $\max_{w \in \mathrm{supp}(p)} |w|$ (and $0$ for $p = 0$). -/
def natDegree (p : FreeStarPoly R g) : ℕ := p.coeff.support.sup fun w ↦ w.toList.length

/-- Definitional unfolding of `FreeStarPoly.natDegree`. -/
lemma natDegree_def (p : FreeStarPoly R g) :
    p.natDegree = p.coeff.support.sup fun w ↦ w.toList.length := by rfl

/-- The degree of a scalar noncommutative polynomial $p \in R\langle x, x^* \rangle$ in
`WithBot ℕ`, equal to $\max_{w \in \mathrm{supp}(p)} |w|$ for $p \neq 0$ and $\bot$ ($-\infty$)
for $p = 0$. -/
def degree (p : FreeStarPoly R g) : WithBot ℕ :=
  p.coeff.support.sup fun w ↦ (w.toList.length : WithBot ℕ)

/-- Definitional unfolding of `FreeStarPoly.degree`. -/
lemma degree_def (p : FreeStarPoly R g) :
    p.degree = p.coeff.support.sup fun w ↦ (w.toList.length : WithBot ℕ) := by rfl

/-- The degree of the zero scalar polynomial is `⊥`. -/
@[simp, grind =]
lemma degree_zero : (0 : FreeStarPoly R g).degree = ⊥ := by simp [degree]

/-- The natural degree of the zero scalar polynomial is `0`. -/
@[simp, grind =]
lemma natDegree_zero : (0 : FreeStarPoly R g).natDegree = 0 := by simp [natDegree]

/-- A scalar noncommutative polynomial has degree `⊥` if and only if it is zero. -/
@[simp, grind =]
lemma degree_eq_bot {p : FreeStarPoly R g} : p.degree = ⊥ ↔ p = 0 := by
  rw [degree, Finset.sup_eq_bot_iff, ← MonoidAlgebra.coeff_injective.eq_iff]
  simp [Finsupp.ext_iff]

/-- For a nonzero scalar polynomial $p$, `p.degree` equals the coercion of `p.natDegree`. -/
lemma degree_eq_natDegree {p : FreeStarPoly R g} (hp : p ≠ 0) : p.degree = p.natDegree := by
  have hne : p.coeff.support.Nonempty := coeff_support_nonempty_iff.mpr hp
  rw [degree, natDegree, ← Finset.sup'_eq_sup hne fun w ↦ w.toList.length]
  exact (Finset.coe_sup' hne fun w ↦ w.toList.length).symm

/-- Every word in the support of $p$ has length at most `p.natDegree`. -/
lemma length_le_natDegree_of_mem_support {p : FreeStarPoly R g} {w : FreeMonoid (FreeStarGen g)}
    (hw : w ∈ p.coeff.support) : w.toList.length ≤ p.natDegree :=
  Finset.le_sup (f := fun u : FreeMonoid (FreeStarGen g) ↦ u.toList.length) hw

/-- Every word in the support of $p$ has coerced length at most `p.degree`. -/
lemma coe_length_le_degree_of_mem_support {p : FreeStarPoly R g} {w : FreeMonoid (FreeStarGen g)}
    (hw : w ∈ p.coeff.support) : (w.toList.length : WithBot ℕ) ≤ p.degree :=
  Finset.le_sup (f := fun u : FreeMonoid (FreeStarGen g) ↦ (u.toList.length : WithBot ℕ)) hw

/-- Characterization of $\deg(p) \le b$ for $b \in \mathbb{N} \cup \{-\infty\}$ via coerced word
lengths in `p.coeff.support`. -/
lemma degree_le_iff_forall_mem_support {p : FreeStarPoly R g} {b : WithBot ℕ} :
    p.degree ≤ b ↔ ∀ w ∈ p.coeff.support, (w.toList.length : WithBot ℕ) ≤ b :=
  Finset.sup_le_iff

/-- Characterization of $\deg(p) \le d$ via word lengths in `p.coeff.support`. -/
lemma degree_le_iff {p : FreeStarPoly R g} {d : ℕ} :
    p.degree ≤ d ↔ ∀ w ∈ p.coeff.support, w.toList.length ≤ d := by
  simp [degree_le_iff_forall_mem_support]

/-- Characterization of $\deg_{\mathbb{N}}(p) \le d$ via word lengths in `p.coeff.support`. -/
lemma natDegree_le_iff {p : FreeStarPoly R g} {d : ℕ} :
    p.natDegree ≤ d ↔ ∀ w ∈ p.coeff.support, w.toList.length ≤ d :=
  Finset.sup_le_iff

/-- For $r \neq 0$, the degree of `monomial w r` is `w.toList.length`. -/
lemma degree_monomial_of_ne_zero (w : FreeMonoid (FreeStarGen g)) {r : R} (hr : r ≠ 0) :
    (monomial w r).degree = w.toList.length := by
  simp [degree, support_monomial_of_ne_zero hr]

/-- For $r \neq 0$, the natural degree of `monomial w r` is `w.toList.length`. -/
lemma natDegree_monomial_of_ne_zero (w : FreeMonoid (FreeStarGen g)) {r : R} (hr : r ≠ 0) :
    (monomial w r).natDegree = w.toList.length := by
  simp [natDegree, support_monomial_of_ne_zero hr]

variable (R) in
/-- Over a nontrivial semiring $R$, the degree of a unit-coefficient monomial `monomial w 1` is
`w.toList.length`. -/
@[simp, grind =]
lemma degree_monomial_one [Nontrivial R] (w : FreeMonoid (FreeStarGen g)) :
    (monomial w (1 : R)).degree = w.toList.length :=
  degree_monomial_of_ne_zero w one_ne_zero

variable (R) in
/-- Over a nontrivial semiring $R$, the natural degree of a unit-coefficient monomial
`monomial w 1` is `w.toList.length`. -/
@[simp, grind =]
lemma natDegree_monomial_one [Nontrivial R] (w : FreeMonoid (FreeStarGen g)) :
    (monomial w (1 : R)).natDegree = w.toList.length :=
  natDegree_monomial_of_ne_zero w one_ne_zero

variable (R) in
/-- Over a nontrivial semiring $R$, the degree of the generator $x_i$ is $1$. -/
@[simp, grind =]
lemma degree_x [Nontrivial R] (i : Fin g) : (x R i).degree = 1 := by simp [x_eq_monomial]

variable (R) in
/-- Over a nontrivial semiring $R$, the degree of the generator $x_i^*$ is $1$. -/
@[simp, grind =]
lemma degree_xStar [Nontrivial R] (i : Fin g) : (xStar R i).degree = 1 := by
  simp [xStar_eq_monomial]

variable (R) in
/-- Over a nontrivial semiring $R$, the natural degree of the generator $x_i$ is $1$. -/
@[simp, grind =]
lemma natDegree_x [Nontrivial R] (i : Fin g) : (x R i).natDegree = 1 := by simp [x_eq_monomial]

variable (R) in
/-- Over a nontrivial semiring $R$, the natural degree of the generator $x_i^*$ is $1$. -/
@[simp, grind =]
lemma natDegree_xStar [Nontrivial R] (i : Fin g) : (xStar R i).natDegree = 1 := by
  simp [xStar_eq_monomial]

/-- The degree of a sum of scalar polynomials is at most the maximum of their degrees. -/
lemma degree_add_le (p q : FreeStarPoly R g) :
    (p + q).degree ≤ max p.degree q.degree :=
  (Finset.sup_mono Finsupp.support_add).trans Finset.sup_union.le

/-- The natural degree of a sum of scalar polynomials is at most the maximum of their natural
degrees. -/
lemma natDegree_add_le (p q : FreeStarPoly R g) :
    (p + q).natDegree ≤ max p.natDegree q.natDegree :=
  (Finset.sup_mono Finsupp.support_add).trans Finset.sup_union.le

/-- Scalar multiplication does not increase the degree of a scalar polynomial. -/
lemma degree_smul_le (c : R) (p : FreeStarPoly R g) : (c • p).degree ≤ p.degree :=
  Finset.sup_mono Finsupp.support_smul

/-- Scalar multiplication does not increase the natural degree of a scalar polynomial. -/
lemma natDegree_smul_le (c : R) (p : FreeStarPoly R g) : (c • p).natDegree ≤ p.natDegree :=
  Finset.sup_mono Finsupp.support_smul

/-- The degree of a product of scalar polynomials is at most the sum of their degrees:
$\deg(pq) \le \deg(p) + \deg(q)$. -/
lemma degree_mul_le (p q : FreeStarPoly R g) :
    (p * q).degree ≤ p.degree + q.degree := by
  rw [degree, Finset.sup_le_iff]
  intro w hw
  rw [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_finsuppSum] at hw
  rcases Finset.mem_biUnion.mp (Finsupp.support_sum hw) with ⟨u, hu, hw'⟩
  rw [MonoidAlgebra.coeff_finsuppSum] at hw'
  rcases Finset.mem_biUnion.mp (Finsupp.support_sum hw') with ⟨v, hv, hw''⟩
  rw [MonoidAlgebra.coeff_single] at hw''
  have huv : w = u * v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw'')
  subst huv
  rw [FreeMonoid.toList_mul, List.length_append, Nat.cast_add]
  exact add_le_add (coe_length_le_degree_of_mem_support hu)
    (coe_length_le_degree_of_mem_support hv)

end ScalarDegree

section ScalarDegreeRing

variable {R : Type*} [Ring R] {g : ℕ}

/-- Negation preserves the degree of a scalar polynomial over a ring $R$. -/
@[simp, grind =]
lemma degree_neg (p : FreeStarPoly R g) : (-p).degree = p.degree := by simp [degree]

/-- Negation preserves the natural degree of a scalar polynomial over a ring $R$. -/
@[simp, grind =]
lemma natDegree_neg (p : FreeStarPoly R g) : (-p).natDegree = p.natDegree := by simp [natDegree]

end ScalarDegreeRing

section ScalarDegreeStar

variable {R : Type*} [Semiring R] [StarRing R] {g : ℕ}

private lemma mem_support_coeff_star {p : FreeStarPoly R g} {w : FreeMonoid (FreeStarGen g)} :
    w ∈ (star p).coeff.support ↔ star w ∈ p.coeff.support := by
  simp [Finsupp.mem_support_iff]

/-- Involution preserves the degree of a scalar polynomial over a $*$-semiring $R$. -/
@[simp, grind =]
lemma degree_star (p : FreeStarPoly R g) : (star p).degree = p.degree := by
  have hle (q : FreeStarPoly R g) : (star q).degree ≤ q.degree :=
    degree_le_iff_forall_mem_support.mpr fun w hw ↦ by
      simpa using coe_length_le_degree_of_mem_support (mem_support_coeff_star.mp hw)
  exact le_antisymm (hle p) (by simpa using hle (star p))

/-- Involution preserves the natural degree of a scalar polynomial over a $*$-semiring $R$. -/
@[simp, grind =]
lemma natDegree_star (p : FreeStarPoly R g) : (star p).natDegree = p.natDegree := by
  have hle (q : FreeStarPoly R g) : (star q).natDegree ≤ q.natDegree :=
    natDegree_le_iff.mpr fun w hw ↦ by
      simpa using length_le_natDegree_of_mem_support (mem_support_coeff_star.mp hw)
  exact le_antisymm (hle p) (by simpa using hle (star p))

end ScalarDegreeStar

end FreeStarPoly

section Evaluation

open scoped Matrix

namespace FreeStarGen

variable {g : ℕ} {m R : Type*}

/-- Evaluate a generator of $\langle x, x^* \rangle$ at a tuple $X \in (R^{m \times m})^g$,
mapping $x_i \mapsto X_i$ and $x_i^* \mapsto X_i^*$. -/
def eval [Star R] (X : Fin g → Matrix m m R) : FreeStarGen g → Matrix m m R
  | x i => X i
  | xStar i => (X i)ᴴ

/-- Evaluating the generator $x_i$ at $X$ yields $X_i$. -/
@[simp, grind =]
lemma eval_x [Star R] (X : Fin g → Matrix m m R) (i : Fin g) : eval X (x i) = X i := by rfl

/-- Evaluating the generator $x_i^*$ at $X$ yields $X_i^*$. -/
@[simp, grind =]
lemma eval_xStar [Star R] (X : Fin g → Matrix m m R) (i : Fin g) :
    eval X (xStar i) = (X i)ᴴ := by rfl

/-- Evaluation of a generator commutes with the involution. -/
@[simp, grind =]
lemma eval_star [InvolutiveStar R] (X : Fin g → Matrix m m R) (a : FreeStarGen g) :
    eval X (star a) = (eval X a)ᴴ := by cases a <;> simp

/-- Evaluate a word $w \in \langle x, x^* \rangle$ at a tuple of matrices
$X \in (R^{m \times m})^g$ as the unique monoid homomorphism $w \mapsto w(X)$ induced by
`FreeMonoid.lift`, replacing $x_i$ with $X_i$, $x_i^*$ with $X_i^*$, and $1$ with $1_m$. -/
def evalWord [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (X : Fin g → Matrix m m R) : FreeMonoid (FreeStarGen g) →* Matrix m m R :=
  FreeMonoid.lift (eval X)

/-- Definitional unfolding of `FreeStarGen.evalWord`. -/
lemma evalWord_def [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (X : Fin g → Matrix m m R) : evalWord X = FreeMonoid.lift (eval X) := by rfl

/-- Evaluating a word $w$ at $X$ multiplies the generator evaluations along `w.toList`. -/
lemma evalWord_apply [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (X : Fin g → Matrix m m R) (w : FreeMonoid (FreeStarGen g)) :
    evalWord X w = (w.toList.map (eval X)).prod :=
  FreeMonoid.lift_apply (eval X) w

/-- Evaluating a single-letter word `FreeMonoid.of a` at $X$ yields `FreeStarGen.eval X a`. -/
@[simp, grind =]
lemma evalWord_of [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (X : Fin g → Matrix m m R) (a : FreeStarGen g) :
    evalWord X (FreeMonoid.of a) = eval X a :=
  FreeMonoid.lift_eval_of (eval X) a

/-- Evaluating the generator word $x_i$ at $X$ yields $X_i$. -/
@[simp, grind =]
lemma evalWord_wordX [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (X : Fin g → Matrix m m R) (i : Fin g) : evalWord X (wordX i) = X i := by rfl

/-- Evaluating the generator word $x_i^*$ at $X$ yields $X_i^*$. -/
@[simp, grind =]
lemma evalWord_wordXStar [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (X : Fin g → Matrix m m R) (i : Fin g) : evalWord X (wordXStar i) = (X i)ᴴ := by rfl

/-- Evaluating $w^*$ at $X$ yields $(w(X))^*$. -/
@[simp, grind =]
lemma evalWord_star [Fintype m] [DecidableEq m] [Semiring R] [StarRing R]
    (X : Fin g → Matrix m m R) (w : FreeMonoid (FreeStarGen g)) :
    evalWord X (star w) = (evalWord X w)ᴴ := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact (Matrix.conjTranspose_one (α := R) (n := m)).symm
  | of_mul a u ih =>
    rw [star_mul, map_mul, map_mul, ih, FreeMonoid.star_of_eq_of_star, evalWord_of, evalWord_of,
      eval_star, Matrix.conjTranspose_mul]

end FreeStarGen

namespace FreeStarPoly

variable {R : Type*} {g : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

/-- Evaluate a noncommutative polynomial $p \in R\langle x, x^* \rangle$ over a commutative
semiring $R$ with star at a $g$-tuple of $m \times m$ matrices $X = (X_0, \ldots, X_{g-1})$ as a
unital $R$-algebra homomorphism. -/
noncomputable def evalAlgHom [CommSemiring R] [Star R] (X : Fin g → Matrix m m R) :
    FreeStarPoly R g →ₐ[R] Matrix m m R :=
  MonoidAlgebra.lift R (Matrix m m R) (FreeMonoid (FreeStarGen g)) (FreeStarGen.evalWord X)

/-- Definitional unfolding of `FreeStarPoly.evalAlgHom`. -/
lemma evalAlgHom_def [CommSemiring R] [Star R] (X : Fin g → Matrix m m R) :
    evalAlgHom X =
      MonoidAlgebra.lift R (Matrix m m R) (FreeMonoid (FreeStarGen g))
        (FreeStarGen.evalWord X) := by
  rfl

/-- Evaluating `MonoidAlgebra.single w r` via `evalAlgHom` yields $r \cdot w(X)$. -/
@[simp, grind =]
lemma evalAlgHom_single [CommSemiring R] [Star R] (X : Fin g → Matrix m m R)
    (w : FreeMonoid (FreeStarGen g)) (r : R) :
    evalAlgHom X (MonoidAlgebra.single w r) = r • FreeStarGen.evalWord X w :=
  MonoidAlgebra.lift_single (FreeStarGen.evalWord X) w r

/-- Evaluating `monomial w r` via `evalAlgHom` yields $r \cdot w(X)$. -/
@[simp, grind =]
lemma evalAlgHom_monomial [CommSemiring R] [Star R] (X : Fin g → Matrix m m R)
    (w : FreeMonoid (FreeStarGen g)) (r : R) :
    evalAlgHom X (monomial w r) = r • FreeStarGen.evalWord X w :=
  evalAlgHom_single X w r

/-- Evaluate a noncommutative polynomial $p \in R\langle x, x^* \rangle$ over a commutative
$*$-semiring $R$ at a $g$-tuple of $m \times m$ matrices $X = (X_0, \ldots, X_{g-1})$ as a bundled
$R$-$*$-algebra homomorphism $p \mapsto p(X)$. -/
noncomputable def eval [CommSemiring R] [StarRing R] (X : Fin g → Matrix m m R) :
    FreeStarPoly R g →⋆ₐ[R] Matrix m m R :=
  { evalAlgHom X with
    map_star' p := by
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p₁ p₂ hp₁ hp₂ =>
        dsimp only [AlgHom.toFun_eq_coe] at hp₁ hp₂ ⊢
        rw [star_add, map_add, map_add, star_add, hp₁, hp₂]
      | single w r =>
        dsimp only [AlgHom.toFun_eq_coe]
        simp [Matrix.star_eq_conjTranspose] }

/-- Coercing `FreeStarPoly.eval X` to an `AlgHom` recovers `FreeStarPoly.evalAlgHom X`. -/
@[simp, grind =]
lemma eval_toAlgHom [CommSemiring R] [StarRing R] (X : Fin g → Matrix m m R) :
    (eval X : FreeStarPoly R g →ₐ[R] Matrix m m R) = evalAlgHom X := by rfl

/-- Evaluating `monomial w r` at $X$ yields $r \cdot w(X)$. -/
@[simp, grind =]
lemma eval_monomial [CommSemiring R] [StarRing R] (X : Fin g → Matrix m m R)
    (w : FreeMonoid (FreeStarGen g)) (r : R) :
    eval X (monomial w r) = r • FreeStarGen.evalWord X w :=
  evalAlgHom_single X w r

/-- Evaluating `MonoidAlgebra.single w r` at $X$ yields $r \cdot w(X)$. -/
@[simp, grind =]
lemma eval_single [CommSemiring R] [StarRing R] (X : Fin g → Matrix m m R)
    (w : FreeMonoid (FreeStarGen g)) (r : R) :
    eval X (MonoidAlgebra.single w r) = r • FreeStarGen.evalWord X w :=
  evalAlgHom_single X w r

/-- Evaluating the polynomial variable $x_i$ at $X$ yields $X_i$. -/
@[simp, grind =]
lemma eval_x [CommSemiring R] [StarRing R] (X : Fin g → Matrix m m R) (i : Fin g) :
    eval X (x R i) = X i := by simp [x]

/-- Evaluating the polynomial variable $x_i^*$ at $X$ yields $X_i^*$. -/
@[simp, grind =]
lemma eval_xStar [CommSemiring R] [StarRing R] (X : Fin g → Matrix m m R) (i : Fin g) :
    eval X (xStar R i) = (X i)ᴴ := by simp [xStar]

/-- Evaluating $p^*$ at $X$ equals $(p(X))^*$. -/
@[simp, grind =]
lemma eval_star [CommSemiring R] [StarRing R] (X : Fin g → Matrix m m R) (p : FreeStarPoly R g) :
    eval X (star p) = (eval X p)ᴴ :=
  map_star (eval X) p

/-- Evaluating a self-adjoint scalar polynomial $p \in R\langle x, x^* \rangle$ ($p^* = p$) over a
commutative $*$-semiring $R$ at any tuple $X \in (R^{m \times m})^g$ yields a Hermitian matrix. -/
lemma isHermitian_eval_of_isSelfAdjoint [CommSemiring R] [StarRing R]
    {p : FreeStarPoly R g} (hp : IsSelfAdjoint p) (X : Fin g → Matrix m m R) :
    (eval X p).IsHermitian := by
  rw [Matrix.IsHermitian, ← eval_star, hp.star_eq]

/-- Evaluating a self-adjoint scalar polynomial $p \in R\langle x, x^* \rangle$ ($p^* = p$) over a
commutative $*$-semiring $R$ with trivial involution (`TrivialStar R`) at any tuple
$X \in (R^{m \times m})^g$ yields a symmetric matrix. -/
lemma isSymm_eval [CommSemiring R] [StarRing R] [TrivialStar R]
    {p : FreeStarPoly R g} (hp : IsSelfAdjoint p) (X : Fin g → Matrix m m R) :
    (eval X p).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_eval_of_isSelfAdjoint hp X)

end FreeStarPoly

end Evaluation

namespace FreeStarPoly

section ScalarSymmetry

variable (R : Type*) [Semiring R] {g : ℕ}

/-- In $R\langle x, x^* \rangle$ over any nontrivial semiring $R$, for every $i \in \mathrm{Fin}\,g$
the sum $x_i + x_i^*$ is nonzero. -/
lemma x_add_xStar_ne_zero [Nontrivial R] (i : Fin g) :
    (x R i + xStar R i : FreeStarPoly R g) ≠ 0 := by
  intro h
  have hc : (x R i + xStar R i).coeff (FreeStarGen.wordX i) = 0 := by rw [h]; simp
  simp [coeff_x, coeff_xStar, FreeStarGen.wordXStar_ne_wordX] at hc

/-- Over any $*$-semiring $R$, for every $i \in \mathrm{Fin}\,g$ the polynomial
$x_i + x_i^* \in R\langle x, x^* \rangle$ is self-adjoint. -/
lemma isSelfAdjoint_x_add_xStar [StarRing R] (i : Fin g) :
    IsSelfAdjoint (x R i + xStar R i : FreeStarPoly R g) := by
  rw [IsSelfAdjoint, star_add, star_x, star_xStar, add_comm]

/-- Over any nontrivial $*$-semiring $R$, for every $i \in \mathrm{Fin}\,g$ the generator
$x_i \in R\langle x, x^* \rangle$ is not self-adjoint. -/
lemma not_isSelfAdjoint_x [StarRing R] [Nontrivial R] (i : Fin g) :
    ¬ IsSelfAdjoint (x R i : FreeStarPoly R g) := by
  rw [IsSelfAdjoint, star_x]
  intro h
  have hc : (xStar R i).coeff (FreeStarGen.wordX i) = (x R i).coeff (FreeStarGen.wordX i) :=
    congr_arg (fun p ↦ p.coeff (FreeStarGen.wordX i)) h
  simp [coeff_x, coeff_xStar, FreeStarGen.wordXStar_ne_wordX] at hc

/-- Over any nontrivial $*$-semiring $R$ and any $g \neq 0$, there exists a polynomial in
$R\langle x, x^* \rangle$ that is not self-adjoint. -/
lemma exists_not_isSelfAdjoint [StarRing R] [Nontrivial R] [NeZero g] :
    ∃ p : FreeStarPoly R g, ¬ IsSelfAdjoint p :=
  ⟨x R 0, not_isSelfAdjoint_x R 0⟩

end ScalarSymmetry

/-- Concrete non-vacuity witness over $\mathbb{Z}$:
$x_0 + x_0^* \in \mathbb{Z}\langle x, x^* \rangle$ ($g = 2$) is nonzero. -/
lemma int_x_add_xStar_ne_zero : (x ℤ 0 + xStar ℤ 0 : FreeStarPoly ℤ 2) ≠ 0 :=
  x_add_xStar_ne_zero ℤ 0

/-- Concrete non-vacuity witness over $\mathbb{Z}$:
$x_0 + x_0^* \in \mathbb{Z}\langle x, x^* \rangle$ ($g = 2$) is self-adjoint. -/
lemma isSelfAdjoint_int_x_add_xStar : IsSelfAdjoint (x ℤ 0 + xStar ℤ 0 : FreeStarPoly ℤ 2) :=
  isSelfAdjoint_x_add_xStar ℤ 0

/-- Concrete non-tautology witness over $\mathbb{Z}$: there exists a polynomial in
`FreeStarPoly ℤ 2` that is not self-adjoint. -/
lemma exists_int_not_isSelfAdjoint : ∃ p : FreeStarPoly ℤ 2, ¬ IsSelfAdjoint p :=
  exists_not_isSelfAdjoint ℤ

end FreeStarPoly

end PaperLib
